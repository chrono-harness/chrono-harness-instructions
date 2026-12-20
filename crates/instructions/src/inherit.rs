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
    // verus-boundary 47c26c7f25a0ae958b0163db859dc975a08ce0a3a96428c725d96b5e8607abe6 Read the optional host selection JSON from its registered filesystem path.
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

    // verus-boundary e8fd9376ebb450d6c9eadcc9e915cdd1f7a0d1d2cd5f8f90685b0752a58c2d2c Project the Serde selection variant and borrow the name set consumed by row.
    fn policy(&self) -> (Mode, Option<&BTreeSet<String>>) {
        match self {
            Self::All { exclude } => (Mode::All, Some(exclude)),
            Self::Only { include } => (Mode::Only, Some(include)),
            Self::Off => (Mode::Off, None),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 737b1f8b896dab2f514399af067517afa0e935d03fc594abe06d6b517cf7320b Read the embedded JSON sources and apply the requested root locale.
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
// verus-boundary 786a8957c2958683156eedb098222b26b02c3de086f9f11b2c57fa6fcb797a9b Encode the validated composition through Serde after row admission.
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
// verus-boundary cf5383e287e58d53849b1fd502e948c468d775066f5d4a0131f3db86178b5850 Supply the host selection and caller's fetch adapter to read_selected.
pub(super) fn read(
    root: &Path,
    fetch: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<String, String> {
    read_selected(&Selection::read(root)?, fetch, |_, _| {})
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8130014652dd0e5f2cfcf77c04a7362e882c916456c0fdb3137a4ab542f24cc8 Decode the remote JSON and use needs_feed, schema, row and append_rule to materialize UTF-8.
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
// verus-boundary 99d76780f2263c1dd63539188f1a7f5aa21f8f65a93aa20ce6e9d510fc59bafb Observe the manifest and optional selection file before publication.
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
// verus-boundary aea5fb3041bd47b01f07d5f69b35536395b1e2d3ac59539cf20dd5f65ca2725e Assemble the managed UTF-8 block after safe_projection.
fn managed_block(text: &str) -> Result<Vec<u8>, String> {
    if !rule_selection::safe_projection(text.as_bytes(), super::RESERVED) {
        return Err("upstream rules contain reserved guide delimiters".into());
    }
    Ok([super::BEGIN, &[LF], text.as_bytes(), super::END].concat())
}

/// Inspect the same projection as sync without creating a transaction or writing the guide.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8ce025b2f510ed4eee57997f3578a9911d613d6c82f1700b25bcc29afd4425f4 Bind the registered network loader to the trace reader.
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
// verus-boundary 42c419a4bd353e20c2fbbd11b0dfcad012b4c4a93fb2c9174833bf78aec3b518 Bind the embedded JSON catalog to the trace reader.
pub(super) fn trace_embedded(root: &Path) -> Result<String, String> {
    trace_from(root, |locale, filename| {
        Ok((
            format!("embedded:{filename}"),
            publish(locale)?.into_bytes(),
        ))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6874f8d5cf6d5358f6a7fa4c9caa71b8699973992289bd6683c7fd2aedaed2a9 Read host snapshots and encode the guide_state and exact marker offsets in the trace.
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
// verus-boundary 82a28ddf7e54e680ffb5a682a1d105763fa0c980dce45442070ea8ea3ad32c3e Bind snapshots and installed aliases to the filesystem transaction using unchanged_content.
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
// verus-boundary f3383bb58e9dabfdc98bb37d3bd22d2e02eb1fd68b3f33bd0fb0f993a963b8c0 Fetch the file selected by feed_locale from the registered channel.
pub(super) fn fetch() -> Result<Vec<u8>, String> {
    let (_, filename) = endpoint()?;
    download(&format!("{CHANNEL}/{filename}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6c24cbbf83d261c0ff98bfbcdde727ccd4995a93f36f79db687969d99bc63194 Convert the OS locale environment observation to feed_locale input.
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
// verus-boundary 26de597f867820b36950c25c045dbc01143d8fcc6d3c49cd973aa91f46d7e259 Invoke curl and collect the tool's stdout or failure diagnostic.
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
