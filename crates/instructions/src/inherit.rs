#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn guide_state(unchanged: bool) -> (state: &'static str)
    ensures state@ == if unchanged { "current"@ } else { "stale"@ },
{ if unchanged { "current" } else { "stale" } }

pub fn feed_locale(value: Option<&str>) -> (out: Option<(&'static str, &'static str)>)
    ensures match out {
        Some((language, file)) =>
            ((value matches Some(v) && v@ == "en"@) && language@ == "en"@ && file@ == "rules.en.json"@)
            || ((value.is_none() || (value matches Some(v) && v@ == "zh-CN"@)) && language@ == "zh-CN"@ && file@ == "rules.json"@),
        None => value matches Some(v) && v@ != "en"@ && v@ != "zh-CN"@,
    },
{
    match value {
        None => Some(("zh-CN", "rules.json")),
        Some(s) => if s == "en" { Some(("en", "rules.en.json")) }
            else if s == "zh-CN" { Some(("zh-CN", "rules.json")) }
            else { None },
    }
}

pub const LF: u8 = 10;
pub const HASH: u8 = 35;
pub const SPACE: u8 = 32;

/// Append one published rule with its untouched body, writing the notice on the first row.
pub fn append_rule(result: &mut Vec<u8>, notice: &[u8], id: &[u8], text: &[u8])
    ensures final(result)@ ==
        (if old(result)@.len() == 0 { notice@ + seq![LF] } else { old(result)@ })
        + seq![LF, HASH, HASH, SPACE] + id@ + seq![LF, LF] + text@ + seq![LF],
{
    broadcast use vstd::array::group_array_axioms;
    if result.is_empty() {
        result.extend_from_slice(notice);
        result.push(LF);
    }
    result.extend_from_slice(&[LF, HASH, HASH, SPACE]);
    result.extend_from_slice(id);
    result.extend_from_slice(&[LF, LF]);
    result.extend_from_slice(text);
    result.push(LF);
}
}

#[cfg(not(verus_keep_ghost))]
use super::catalog::{self, Catalog, Manifest};
#[cfg(not(verus_keep_ghost))]
use crate::rule_selection::{self, Mode, Row};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeSet, fs, io, path::Path, process::Command};

#[cfg(not(verus_keep_ghost))]
const CHANNEL: &str =
    "https://raw.githubusercontent.com/chrono-harness/chrono-harness-instructions/published-rules";
#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "chrono-agent-rules/v1";
#[cfg(not(verus_keep_ghost))]
const CONFIG: &str = ".chrono-harness/rules.json";

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Feed {
    schema: String,
    notice: String,
    rules: Vec<Rule>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    id: String,
    text: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(tag = "mode", rename_all = "lowercase", deny_unknown_fields)]
enum Selection {
    All {
        #[serde(default)]
        exclude: BTreeSet<String>,
    },
    Only {
        include: BTreeSet<String>,
    },
    Off,
}

#[cfg(not(verus_keep_ghost))]
impl Selection {
    fn read(root: &Path) -> Result<Self, String> {
        if !root.is_dir() {
            return Err(format!("host root is not a directory: {}", root.display()));
        }
        let path = root.join(CONFIG);
        match fs::read(&path) {
            Ok(bytes) => {
                serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(Self::All {
                exclude: BTreeSet::new(),
            }),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }

    fn policy(&self) -> (Mode, Option<&BTreeSet<String>>) {
        match self {
            Self::All { exclude } => (Mode::All, Some(exclude)),
            Self::Only { include } => (Mode::Only, Some(include)),
            Self::Off => (Mode::Off, None),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn publish(locale: &str) -> Result<String, String> {
    let mut manifest: Manifest = catalog::parse(catalog::DEFAULT_MANIFEST.as_bytes())?;
    let catalog: Catalog = catalog::parse(catalog::DEFAULT_CATALOG.as_bytes())?;
    let root = manifest
        .outputs
        .iter_mut()
        .find(|output| output.format == catalog::Format::RootGuide)
        .ok_or("missing embedded root guide")?;
    root.locale = locale.to_owned();
    publish_catalog(&catalog, &manifest)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn publish_catalog(catalog: &Catalog, manifest: &Manifest) -> Result<String, String> {
    #[derive(Serialize)]
    struct Published<'a> {
        schema: &'static str,
        notice: &'a str,
        rules: Vec<catalog::Body<'a>>,
    }

    manifest.validate()?;
    catalog.validate()?;
    let files = Default::default();
    let projection = catalog.compose(manifest.root(), &files)?;
    for body in &projection.bodies {
        if matches!(
            rule_selection::row(
                &Mode::All,
                body.id.as_bytes(),
                body.text.trim().as_bytes(),
                None,
                None
            ),
            Row::Invalid
        ) {
            return Err(format!("empty or duplicate upstream rule: {}", body.id));
        }
    }
    let feed = Published {
        schema: SCHEMA,
        notice: &projection.locale.projection_notice,
        rules: projection.bodies,
    };
    serde_json::to_string_pretty(&feed)
        .map(|s| s + "\n")
        .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn read(
    root: &Path,
    fetch: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<String, String> {
    read_selected(&Selection::read(root)?, fetch, |_, _| {})
}

#[cfg(not(verus_keep_ghost))]
fn read_selected(
    selection: &Selection,
    fetch: impl FnOnce() -> Result<Vec<u8>, String>,
    mut observe: impl FnMut(&Rule, bool),
) -> Result<String, String> {
    let (mode, names) = selection.policy();
    if !rule_selection::needs_feed(&mode, names.map_or(0, BTreeSet::len)) {
        return Ok(String::new());
    }
    let feed: Feed =
        serde_json::from_slice(&fetch()?).map_err(|e| format!("invalid upstream rules: {e}"))?;
    if !rule_selection::schema(feed.schema.as_bytes(), SCHEMA.as_bytes()) {
        return Err(format!("unsupported rules schema: {}", feed.schema));
    }
    let mut ids = BTreeSet::new();
    let mut result = Vec::new();
    for rule in feed.rules {
        let previous = ids.replace(rule.id.clone());
        let listed = names.and_then(|names| names.get(&rule.id));
        match rule_selection::row(
            &mode,
            rule.id.as_bytes(),
            rule.text.trim().as_bytes(),
            listed.map(String::as_bytes),
            previous.as_ref().map(String::as_bytes),
        ) {
            Row::Invalid => return Err(format!("empty or duplicate upstream rule: {}", rule.id)),
            Row::Omit => observe(&rule, false),
            Row::Publish => {
                observe(&rule, true);
                append_rule(
                    &mut result,
                    feed.notice.as_bytes(),
                    rule.id.as_bytes(),
                    rule.text.as_bytes(),
                )
            }
        }
    }
    String::from_utf8(result).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
fn inputs(root: &Path) -> Result<(Option<super::transaction::Snapshot>, Selection), String> {
    use super::{MANIFEST, metadata, regular};
    if !root.is_dir() {
        return Err(format!("host root is not a directory: {}", root.display()));
    }
    super::parents(root, MANIFEST, &mut BTreeSet::new())?;
    if metadata(&root.join(MANIFEST))?.is_some() {
        return Err("host uses a local instruction manifest; use generate".into());
    }
    let selected = regular(&root.join(CONFIG))?;
    let selection = match &selected {
        Some(input) => {
            serde_json::from_slice(&input.bytes).map_err(|error| format!("{CONFIG}: {error}"))?
        }
        None => Selection::All {
            exclude: BTreeSet::new(),
        },
    };
    Ok((selected, selection))
}

#[cfg(not(verus_keep_ghost))]
fn managed_block(text: &str) -> Result<Vec<u8>, String> {
    if !rule_selection::safe_projection(text.as_bytes(), super::RESERVED) {
        return Err("upstream rules contain reserved guide delimiters".into());
    }
    Ok([super::BEGIN, &[LF], text.as_bytes(), super::END].concat())
}

/// Inspect the same projection as sync without creating a transaction or writing the guide.
#[cfg(not(verus_keep_ghost))]
pub(super) fn trace(
    root: &Path,
    download: impl FnOnce(&str) -> Result<Vec<u8>, String>,
) -> Result<String, String> {
    trace_from(root, |_, filename| {
        let url = format!("{CHANNEL}/{filename}");
        let bytes = download(&url)?;
        Ok((url, bytes))
    })
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn trace_embedded(root: &Path) -> Result<String, String> {
    trace_from(root, |locale, filename| {
        Ok((
            format!("embedded:{filename}"),
            publish(locale)?.into_bytes(),
        ))
    })
}

#[cfg(not(verus_keep_ghost))]
fn trace_from(
    root: &Path,
    load: impl FnOnce(&str, &str) -> Result<(String, Vec<u8>), String>,
) -> Result<String, String> {
    use serde_json::{Value, json};
    let digest = |bytes: &[u8]| {
        super::transaction::sha256(bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    };
    let (input, selection) = inputs(root)?;
    let mut source = Value::Null;
    let mut rules = Vec::new();
    let text = read_selected(
        &selection,
        || {
            let (locale, filename) = endpoint()?;
            let (url, bytes) = load(locale, filename)?;
            source = json!({"url":url,"locale":locale,"sha256":digest(&bytes)});
            Ok(bytes)
        },
        |rule, selected| {
            rules.push(
                json!({"id":rule.id,"selected":selected,"sha256":digest(rule.text.as_bytes())}),
            );
        },
    )?;
    let block = managed_block(&text)?;
    let mut changes = Vec::new();
    let alias = super::root_guides(root, &block, &mut changes)?;
    let guide = changes
        .iter()
        .find(|change| change.path == root.join("CLAUDE.md"))
        .ok_or("missing canonical guide projection")?;
    let mut ranges = Vec::new();
    let mut state = "missing";
    let sha256 = guide.before.as_ref().map(|before| {
        let bytes = &before.bytes;
        // root_guides already required unambiguous, well-ordered delimiters.
        match (
            super::positions(bytes, super::BEGIN).first(),
            super::positions(bytes, super::END).first(),
        ) {
            (Some(start), Some(end)) => {
                state = guide_state(guide.unchanged());
                ranges.extend([[0, *start], [end + super::END.len(), bytes.len()]]);
            }
            _ => ranges.push([0, bytes.len()]),
        }
        digest(bytes)
    });
    ranges.retain(|[a, b]| a < b);
    let observation = json!({
        "selection":{"path":CONFIG,"sha256":input.as_ref().map(|s| digest(&s.bytes)),"policy":selection},
        "source":source, "rules":rules,
        "guide":{"path":"CLAUDE.md","sha256":sha256,"state":state,"agents_alias":alias,
            "expected_block_sha256":digest(&block),"host_ranges":ranges},
        "use":"unknown"
    });
    Ok(format!("{observation}\n"))
}

/// Publish a materialized guide while preserving host text and the literal root alias.
#[cfg(not(verus_keep_ghost))]
pub(super) fn sync(
    host: &Path,
    fetch: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<Vec<std::path::PathBuf>, String> {
    use super::{Fault, MANIFEST, transaction};
    use std::collections::BTreeMap;

    transaction::run(host, Fault::default(), |root| {
        let (selected, selection) = inputs(root)?;
        let text = read_selected(&selection, fetch, |_, _| {})?;
        let block = managed_block(&text)?;
        let mut changes = vec![];
        let alias = super::root_guides(root, &block, &mut changes)?;
        let mut observed = BTreeMap::new();
        if let Some(snapshot) = &selected {
            observed.insert(CONFIG.to_owned(), transaction::sha256(&snapshot.bytes));
        }
        let mut bindings = transaction::bind_inputs(
            root,
            observed,
            changes.iter().filter(|change| change.unchanged()).collect(),
            alias,
        )?;
        if selected.is_none() {
            bindings.require_absent(CONFIG);
        }
        bindings.require_absent(MANIFEST);
        changes.retain(|change| !change.unchanged());
        Ok((changes, vec![], bindings))
    })
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn fetch() -> Result<Vec<u8>, String> {
    let (_, filename) = endpoint()?;
    download(&format!("{CHANNEL}/{filename}"))
}

#[cfg(not(verus_keep_ghost))]
fn endpoint() -> Result<(&'static str, &'static str), String> {
    let value = std::env::var("CHRONO_INSTRUCTIONS_LOCALE");
    match value.as_deref() {
        Ok(s) => feed_locale(Some(s)),
        Err(std::env::VarError::NotPresent) => feed_locale(None),
        Err(_) => None,
    }
    .ok_or_else(|| "CHRONO_INSTRUCTIONS_LOCALE must be en or zh-CN".into())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn download(url: &str) -> Result<Vec<u8>, String> {
    let output = Command::new("curl")
        .args([
            "-q",
            "--fail",
            "--silent",
            "--show-error",
            "--location",
            "--proto",
            "=https",
            "--proto-redir",
            "=https",
            "--max-time",
            "30",
            "--max-filesize",
            "4194304",
            url,
        ])
        .output()
        .map_err(|e| format!("fetch upstream rules: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "fetch upstream rules ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(output.stdout)
}
