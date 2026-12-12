//! Protected GitHub events. Trust and the GitHub API observation are independent inputs.
#[cfg(verus_keep_ghost)]
use super::verified_bytes;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bytes;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A trust entry selects a key only for the complete registered identity and machine.
pub fn matches_binding(principal: &[u8], machine: &[u8], registered_principal: &[u8],
    registered_machine: &[u8]) -> (matched: bool)
    ensures matched == (principal@ == registered_principal@ && machine@ == registered_machine@),
{
    verified_bytes::equal(principal, registered_principal) && verified_bytes::equal(machine, registered_machine)
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use host::sign_from_file;
#[cfg(not(verus_keep_ghost))]
pub use host::{sign, verify};

#[cfg(not(verus_keep_ghost))]
mod host {
    use crate::github_event::{self, AgentEvent};
    use base64::{Engine, engine::general_purpose::STANDARD};
    use serde::Deserialize;
    use serde_json::json;
    use ssh_encoding::{Decode, Decoder, Encode};
    use ssh_key::{Algorithm, HashAlg, PrivateKey, PublicKey, SshSig};
    use std::{collections::HashSet, error::Error, fs, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const NAMESPACE: &str = "chrono-agent-v5";

    #[derive(Deserialize)]
    struct Author {
        id: u64,
    }

    #[derive(Deserialize)]
    struct Object {
        node_id: String,
        html_url: String,
        user: Author,
    }

    impl Object {
        fn message(&self, unsigned_body: &str) -> Result<String> {
            if self.user.id == 0
                || self.node_id.is_empty()
                || !self.node_id.bytes().all(|b| b.is_ascii_graphic())
                || !self.html_url.starts_with("https://github.com/")
                || !self.html_url.bytes().all(|b| b.is_ascii_graphic())
            {
                return Err("expected a github.com object URL, node_id and numeric user.id".into());
            }
            Ok(format!(
                "{}\n{}\n{}\n{}",
                self.node_id, self.html_url, self.user.id, unsigned_body
            ))
        }
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        principal: String,
        machine: String,
        body: String,
        event: AgentEvent,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Binding {
        principal: String,
        machine: String,
        public_key: String,
    }

    fn name(value: &str) -> Result<&str> {
        if value.is_empty()
            || value.len() > 100
            || !value.as_bytes()[0].is_ascii_alphanumeric()
            || !value
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"._-".contains(&b))
        {
            return Err("invalid principal or machine name".into());
        }
        Ok(value)
    }

    // v5 extends the existing three-line frame. Validate the underlying event and Markdown
    // placement with the same reader as v4. Only the fixed delimiters change.
    pub fn sign(input: &str, source: &str, key_file: &Path) -> Result<String> {
        let request: Request = serde_json::from_str(input)?;
        let object: Object = serde_json::from_str(source)?;
        let principal = name(&request.principal)?;
        let machine = &request.machine;
        github_event::public_name(machine)?;
        let v4 = github_event::format_frame(&request.event, None)?;
        let prefix = if request.body.is_empty() {
            String::new()
        } else {
            format!("{}\n\n", request.body.replace("\r\n", "\n"))
        };
        if prefix.contains('\r') {
            return Err("bare carriage return".into());
        }
        github_event::parse(&format!("{prefix}{v4}"))?;
        let mut lines = v4.lines();
        let opening = lines.next().unwrap().replacen(":v4 ", ":v5 ", 1);
        let summary = lines.next().unwrap();
        let closing = format!("<!-- /chrono-agent:v5 event={}", request.event.event);
        let unsigned = format!(
            "{prefix}{opening}\n{summary} · **principal** `{principal}` · **machine** `{machine}`\n{closing}"
        );
        let message = object.message(&unsigned)?;
        let key = PrivateKey::read_openssh_file(key_file)?;
        if key.algorithm() != Algorithm::Ed25519 || key.is_encrypted() {
            return Err("expected a dedicated unencrypted OpenSSH Ed25519 signing key".into());
        }
        let signature = key.sign(NAMESPACE, HashAlg::Sha512, message.as_bytes())?;
        let mut bytes = Vec::new();
        signature.encode(&mut bytes)?;
        Ok(format!("{unsigned} sig={} -->", STANDARD.encode(bytes)))
    }

    fn trusted_key(policy: &str, principal: &str, machine: &str) -> Result<PublicKey> {
        let bindings: Vec<Binding> = serde_json::from_str(policy)?;
        let mut names = HashSet::new();
        let mut keys = HashSet::new();
        let mut selected = None;
        for binding in &bindings {
            let key = PublicKey::from_openssh(&binding.public_key)?;
            if key.algorithm() != Algorithm::Ed25519
                || !keys.insert(key.key_data().clone())
                || !names.insert((name(&binding.principal)?, name(&binding.machine)?))
            {
                return Err("ambiguous or unsupported trust binding".into());
            }
            if super::matches_binding(
                principal.as_bytes(),
                machine.as_bytes(),
                binding.principal.as_bytes(),
                binding.machine.as_bytes(),
            ) {
                selected = Some(key);
            }
        }
        selected.ok_or_else(|| "unregistered principal and machine".into())
    }

    #[derive(Deserialize)]
    struct Observation {
        #[serde(flatten)]
        object: Object,
        body: String,
        author_association: Option<String>,
    }

    pub fn verify(observation: &str, policy: &str) -> Result<String> {
        let observed: Observation = serde_json::from_str(observation)?;
        let normalized = observed.body.replace("\r\n", "\n");
        let end = github_event::body_end(normalized.as_bytes()).ok_or("bare carriage return")?;
        let body = &normalized[..end];
        let (unsigned, encoded) = body
            .strip_suffix(" -->")
            .and_then(|s| s.rsplit_once(" sig="))
            .ok_or("protected identity requires a signed v5 event")?;
        let (before_closing, closing) = unsigned.rsplit_once('\n').ok_or("missing closing line")?;
        let closing_id = closing
            .strip_prefix("<!-- /chrono-agent:v5 event=")
            .ok_or("invalid v5 closing")?;
        let (before_summary, summary) = before_closing
            .rsplit_once('\n')
            .ok_or("missing v5 summary")?;
        let (summary, machine) = summary
            .strip_suffix('`')
            .and_then(|s| s.rsplit_once("` · **machine** `"))
            .ok_or("missing machine")?;
        let (summary, principal) = summary
            .rsplit_once(" · **principal** `")
            .ok_or("missing principal")?;
        name(principal)?;
        name(machine)?;
        let (prefix, opening) = before_summary
            .rsplit_once('\n')
            .map_or(("", before_summary), |(_, line)| {
                (&before_summary[..before_summary.len() - line.len()], line)
            });
        let fields = opening
            .strip_prefix("<!-- chrono-agent:v5 ")
            .ok_or("invalid v5 opening")?;
        let v4 = format!(
            "{prefix}<!-- chrono-agent:v4 {fields}\n{summary}\n<!-- /chrono-agent:v4 event={closing_id} -->"
        );
        let event = github_event::parse(&v4)?.fields;
        let key = trusted_key(policy, principal, machine)?;
        let bytes = STANDARD.decode(encoded)?;
        let mut decoder = Decoder::from_bytes(&bytes)?;
        let signature = SshSig::decode(&mut decoder)?;
        if !decoder.is_finished()
            || signature.version() != 1
            || !signature.reserved().is_empty()
            || signature.hash_alg() != HashAlg::Sha512
        {
            return Err("invalid v5 SSHSIG envelope".into());
        }
        let message = observed.object.message(unsigned)?;
        key.verify(NAMESPACE, message.as_bytes(), &signature)?;
        Ok(serde_json::to_string(&json!({
            "authentication": "verified", "principal": principal, "machine": machine,
            "message_sha256": crate::transaction::sha256(message.as_bytes()).iter().map(|byte| format!("{byte:02x}")).collect::<String>(),
            "event": event, "github": {"node_id": observed.object.node_id, "html_url": observed.object.html_url,
            "author_id": observed.object.user.id, "author_association": observed.author_association}
        }))?)
    }

    pub(crate) fn sign_from_file(input: &str, source: &Path, key_file: &Path) -> Result<String> {
        sign(input, &fs::read_to_string(source)?, key_file)
    }
}
