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
pub fn object_allowed(author: u64, node: &[u8], url: &[u8], github: bool) -> (ok: bool)
    ensures ok == (author != 0 && node.len() > 0 && github &&
        (forall|i:int| 0 <= i < node.len() ==> 33 <= #[trigger] node@[i] <= 126) &&
        (forall|i:int| 0 <= i < url.len() ==> 33 <= #[trigger] url@[i] <= 126)),
{
    author != 0 && node.len() > 0 && github && graphic(node) && graphic(url)
}

fn graphic(text: &[u8]) -> (ok: bool)
    ensures ok == (forall|i:int| 0 <= i < text.len() ==> 33 <= #[trigger] text@[i] <= 126),
{
    for i in 0..text.len()
        invariant forall|j:int| 0 <= j < i ==> 33 <= #[trigger] text@[j] <= 126,
    {
        if text[i] < 33 || text[i] > 126 {
            assert(!(33 <= text@[i as int] <= 126));
            return false;
        }
    }
    true
}

pub fn binding_allowed(ed25519: bool, unique_key: bool, unique_name: bool) -> (ok: bool)
    ensures ok == (ed25519 && unique_key && unique_name),
{ ed25519 && unique_key && unique_name }

pub fn envelope(finished: bool, version: u32, reserved: usize, sha512: bool) -> (ok: bool)
    ensures ok == (finished && version == 1 && reserved == 0 && sha512),
{ finished && version == 1 && reserved == 0 && sha512 }

/// A trust entry selects a key only for the complete registered identity and machine.
pub fn matches_binding(principal: &[u8], machine: &[u8], registered_principal: &[u8],
    registered_machine: &[u8]) -> (matched: bool)
    ensures matched == (principal@ == registered_principal@ && machine@ == registered_machine@),
{
    verified_bytes::equal(principal, registered_principal) && verified_bytes::equal(machine, registered_machine)
}

/// Delay the second observation until the first input has been admitted.
pub(crate) fn ordered<A,B,E,F: FnOnce() -> Result<B,E>>(
    first: Result<A,E>, next: F,
) -> (out: Result<(A,B),E>)
    requires first.is_ok() ==> next.requires(()),
    ensures match first {
        Err(e) => out == Err::<(A,B),E>(e),
        Ok(a) => match out {
            Err(e) => next.ensures((), Err::<B,E>(e)),
            Ok((x,y)) => x == a && next.ensures((), Ok::<B,E>(y)),
        }
    },
{
    let a = first?;
    let b = next()?;
    Ok((a,b))
}

pub(crate) fn signing_key_allowed(ed25519: bool, encrypted: bool) -> (ok: bool)
    ensures ok == (ed25519 && !encrypted),
{ ed25519 && !encrypted }

pub(crate) fn admit_binding<K>(key: K, supported: bool, fresh: bool, unique: bool, matched: bool)
    -> (out: Result<Option<K>, &'static str>)
    ensures out == if !supported || !fresh || !unique { Err("ambiguous or unsupported trust binding") }
        else if matched { Ok(Some(key)) } else { Ok(None) },
{
    if !binding_allowed(supported, fresh, unique) {
        return Err("ambiguous or unsupported trust binding");
    }
    if matched { Ok(Some(key)) } else { Ok(None) }
}

// Each successful row passes its two updated uniqueness sets to the next
// observation. A nonmatch preserves the selected key, never ending the scan.
#[verifier::prophetic]
pub(crate) open spec fn binding_step<S,K,E,F: Fn(S,usize) -> Result<(S,Option<K>),E>>(
    visit: &F, i: usize, before: (S,Option<K>), after: (S,Option<K>),
) -> bool {
    (visit.ensures((before.0,i), Ok((after.0,None))) && after.1 == before.1)
    || (after.1.is_some() && visit.ensures((before.0,i), Ok(after)))
}

#[verifier::prophetic]
pub(crate) open spec fn binding_prefix<S,K,E,F: Fn(S,usize) -> Result<(S,Option<K>),E>>(
    initial: S, visit: &F, trace: Seq<(S,Option<K>)>,
) -> bool {
    trace.len() > 0 && trace[0] == (initial,None) &&
        forall|i:int| 0 <= i < trace.len()-1 ==>
            #[trigger] binding_step(visit, i as usize, trace[i], trace[i+1])
}

/// Reject a missing identity only after every binding has passed.
pub(crate) fn select_binding<S,K,E,F: Fn(S,usize) -> Result<(S,Option<K>),E>, M: FnOnce() -> E>(
    count: usize, initial: S, visit: F, missing: M,
) -> (out: Result<K,E>)
    requires missing.requires(()), forall|state:S, i:usize| i < count ==> visit.requires((state,i)),
    ensures exists|trace: Seq<(S,Option<K>)>| #[trigger] binding_prefix(initial,&visit,trace) &&
        match out {
            Ok(key) => trace.len() == count+1 && trace.last().1 == Some(key),
            Err(e) => if trace.len() == count+1 {
                trace.last().1.is_none() && missing.ensures((),e)
            } else { trace.len() <= count &&
                visit.ensures((trace.last().0,(trace.len()-1) as usize), Err(e)) },
        },
{
    let mut state = initial;
    let mut selected = None;
    let ghost mut trace = seq![(initial,None::<K>)];
    let mut i = 0usize;
    while i < count
        invariant i <= count, trace.len() == i+1, trace.last() == (state,selected),
            binding_prefix(initial,&visit,trace),
            forall|s:S, j:usize| j < count ==> visit.requires((s,j)),
        decreases count-i,
    {
        let observed = visit(state,i);
        assert(visit.ensures((state,i), observed));
        let (next, hit) = match observed {
            Err(e) => {
                assert(binding_prefix(initial,&visit,trace));
                return Err(e);
            },
            Ok(row) => row,
        };
        if hit.is_some() { selected = hit; }
        proof {
            let prev = trace;
            trace = prev.push((next,selected));
            assert(binding_step(&visit,i,prev.last(),trace.last()));
            assert forall|j:int| 0 <= j < trace.len()-1 implies
                #[trigger] binding_step(&visit,j as usize,trace[j],trace[j+1]) by {
                if j < i { assert(binding_step(&visit,j as usize,prev[j],prev[j+1])); }
            }
        }
        state = next;
        i += 1;
    }
    assert(binding_prefix(initial,&visit,trace));
    match selected {
        Some(key) => Ok(key),
        None => Err(missing()),
    }
}
}

#[cfg(all(not(verus_keep_ghost), not(feature = "test-support")))]
pub(crate) use host::sign_from_file;
#[cfg(all(not(verus_keep_ghost), feature = "test-support"))]
pub use host::sign_from_file;
#[cfg(not(verus_keep_ghost))]
pub use host::{sign, verify};

#[cfg(not(verus_keep_ghost))]
mod host {
    use super::ordered;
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
        // verus-boundary 5afe64b79607f27fcdab93b5d7f45a93f2d91d9d67ca83d4ec16aebb88e784ca Format the canonical GitHub object fields after object_allowed.
        fn message(&self, unsigned_body: &str) -> Result<String> {
            if !super::object_allowed(
                self.user.id,
                self.node_id.as_bytes(),
                self.html_url.as_bytes(),
                self.html_url.starts_with("https://github.com/"),
            ) {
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

    // verus-boundary e5a53da7935ce486c547dd9a1be552642ed85b2e962270971f5eb1c170add2b9 Convert valid_name rejection to the signing interface error.
    fn name(value: &str) -> Result<&str> {
        if !crate::event_identity::valid_name(value.as_bytes(), false) {
            return Err("invalid principal or machine name".into());
        }
        Ok(value)
    }

    // v5 extends the existing three-line frame. Validate the underlying event and Markdown
    // placement with the same reader as v4. Only the fixed delimiters change.
    // verus-boundary b8a947cd5e1d6fc147a8d0d0a4058e1a7de92572a2c48f285efd90956e295c66 Decode the request and source, read the private key and invoke the SSH signature library.
    pub fn sign(input: &str, source: &str, key_file: &Path) -> Result<String> {
        let (request, object): (Request, Object) =
            ordered(serde_json::from_str(input), || serde_json::from_str(source))?;
        let machine = &request.machine;
        let (principal, ()) = ordered(name(&request.principal), || {
            github_event::public_name(machine).map_err(Into::into)
        })?;
        let (v4, prefix) = ordered(github_event::format_frame(&request.event, None), || {
            let prefix = if request.body.is_empty() {
                String::new()
            } else {
                format!("{}\n\n", request.body.replace("\r\n", "\n"))
            };
            if github_event::body_end(prefix.as_bytes()).is_none() {
                return Err("bare carriage return".into());
            }
            Ok(prefix)
        })?;
        github_event::parse(&format!("{prefix}{v4}"))?;
        let mut lines = v4.lines();
        let opening = lines.next().unwrap().replacen(":v4 ", ":v5 ", 1);
        let summary = lines.next().unwrap();
        let closing = format!("<!-- /chrono-agent:v5 event={}", request.event.event);
        let unsigned = format!(
            "{prefix}{opening}\n{summary} · **principal** `{principal}` · **machine** `{machine}`\n{closing}"
        );
        let (message, key) = ordered(object.message(&unsigned), || {
            PrivateKey::read_openssh_file(key_file).map_err(Into::into)
        })?;
        if !super::signing_key_allowed(key.algorithm() == Algorithm::Ed25519, key.is_encrypted()) {
            return Err("expected a dedicated unencrypted OpenSSH Ed25519 signing key".into());
        }
        let signed = key.sign(NAMESPACE, HashAlg::Sha512, message.as_bytes());
        github_event::render_event(signed.map_err(Into::into), |signature| {
            let mut bytes = Vec::new();
            signature.encode(&mut bytes)?;
            Ok(format!("{unsigned} sig={} -->", STANDARD.encode(bytes)))
        })
    }

    // verus-boundary 1a9b4ea4c731c137cdc07d67c8824c50344dec925feef336815c4e9e0517b10d Decode trusted public keys and observe HashSet insertions for binding_allowed and matches_binding.
    fn trusted_key(policy: &str, principal: &str, machine: &str) -> Result<PublicKey> {
        let bindings: Vec<Binding> = serde_json::from_str(policy)?;
        let empty = (HashSet::new(), HashSet::new());
        super::select_binding(
            bindings.len(),
            empty,
            |(mut keys, mut names), i| -> Result<_> {
                let binding = &bindings[i];
                let key = PublicKey::from_openssh(&binding.public_key)?;
                let supported = key.algorithm() == Algorithm::Ed25519;
                let fresh = supported && keys.insert(key.key_data().clone());
                let unique = fresh
                    && names.insert(ordered(name(&binding.principal), || {
                        name(&binding.machine)
                    })?);
                let matched = super::matches_binding(
                    principal.as_bytes(),
                    machine.as_bytes(),
                    binding.principal.as_bytes(),
                    binding.machine.as_bytes(),
                );
                let hit = super::admit_binding(key, supported, fresh, unique, matched)?;
                Ok(((keys, names), hit))
            },
            || "unregistered principal and machine".into(),
        )
    }

    #[derive(Deserialize)]
    struct Observation {
        #[serde(flatten)]
        object: Object,
        body: String,
        author_association: Option<String>,
    }

    // verus-boundary 23ff159c835509206f5ebc60725b2f8435b91f740f1604177b3376cd39cbd540 Decode the API object and SSH bytes and invoke library verification after envelope admission.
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
        ordered(name(principal), || name(machine))?;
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
        let (event, (key, bytes)) = ordered(github_event::parse(&v4).map_err(Into::into), || {
            ordered(trusted_key(policy, principal, machine), || {
                STANDARD.decode(encoded).map_err(Into::into)
            })
        })?;
        let event = event.fields;
        let mut decoder = Decoder::from_bytes(&bytes)?;
        let signature = SshSig::decode(&mut decoder)?;
        let valid = super::envelope(
            decoder.is_finished(),
            signature.version(),
            signature.reserved().len(),
            signature.hash_alg() == HashAlg::Sha512,
        );
        let admitted = valid
            .then_some(signature)
            .ok_or_else(|| "invalid v5 SSHSIG envelope".into());
        let (signature, message) = ordered(admitted, || observed.object.message(unsigned))?;
        let verified = key.verify(NAMESPACE, message.as_bytes(), &signature);
        github_event::render_event(verified.map_err(Into::into), |()| {
            Ok(serde_json::to_string(&json!({
                "authentication": "verified", "principal": principal, "machine": machine,
                "message_sha256": crate::transaction::sha256(message.as_bytes()).iter().map(|byte| format!("{byte:02x}")).collect::<String>(),
                "event": event, "github": {"node_id": observed.object.node_id, "html_url": observed.object.html_url,
                "author_id": observed.object.user.id, "author_association": observed.author_association}
            }))?)
        })
    }

    // verus-boundary bca2be7c5c726edabe0db4455fa35261728da2135b4dc97da2d40a7fe31a9774 Read the original GitHub object from the provided path.
    pub fn sign_from_file(input: &str, source: &Path, key_file: &Path) -> Result<String> {
        github_event::render_event(fs::read_to_string(source).map_err(Into::into), |text| {
            sign(input, &text, key_file)
        })
    }
}
