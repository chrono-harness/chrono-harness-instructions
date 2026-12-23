#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// An AGENTS-only donor can supply a span, but it isn't an installed CLAUDE.md.
pub(crate) fn guide_trace(length: Option<usize>, span: Option<(usize, usize)>, unchanged: bool)
    -> (out: (&'static str, Vec<(usize, usize)>))
    ensures match (length, span) {
        (None, _) => out.0@ == "missing"@ && out.1@.len() == 0,
        (Some(n), None) => out.0@ == "missing"@ &&
            out.1@ == if n == 0 { seq![] } else { seq![(0usize, n)] },
        (Some(n), Some((a, b))) =>
            out.0@ == (if unchanged { "current"@ } else { "stale"@ }) &&
            out.1@ == (if a > 0 { seq![(0usize, a)] } else { seq![] })
                + (if b < n { seq![(b, n)] } else { seq![] }),
    },
{
    let mut ranges = Vec::new();
    let Some(n) = length else { return ("missing", ranges); };
    let Some((start, end)) = span else {
        if n > 0 { ranges.push((0, n)); }
        return ("missing", ranges);
    };
    if start > 0 { ranges.push((0, start)); }
    if end < n { ranges.push((end, n)); }
    (if unchanged { "current" } else { "stale" }, ranges)
}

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

#[cfg(verus_keep_ghost)]
use super::Mode;
#[cfg(not(verus_keep_ghost))]
use super::catalog::{self, Catalog, Manifest};
#[cfg(not(verus_keep_ghost))]
use crate::rule_selection::{self, Mode, Row};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use std::{fs, io, path::Path, process::Command};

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

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "mode", rename_all = "lowercase", deny_unknown_fields))]
pub(crate) enum Selection {
    All {
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        exclude: BTreeSet<String>,
    },
    Only {
        include: BTreeSet<String>,
    },
    Off,
}

impl Selection {
    pub(crate) fn policy(&self) -> (out: (Mode, Option<&BTreeSet<String>>))
        ensures out == match self {
            Self::All { exclude } => (Mode::All, Some(exclude)),
            Self::Only { include } => (Mode::Only, Some(include)),
            Self::Off => (Mode::Off, None),
        },
    {
        match self {
            Self::All { exclude } => (Mode::All, Some(exclude)),
            Self::Only { include } => (Mode::Only, Some(include)),
            Self::Off => (Mode::Off, None),
        }
    }

    /// Only an absent input defaults to every rule. A present input must decode.
    pub(crate) fn decode<T, E, F: FnOnce(T) -> Result<Self, E>>(input: Option<T>, parse: F)
        -> (out: Result<Self, E>)
        requires forall|value: T| parse.requires((value,)),
        ensures match input {
            Some(value) => parse.ensures((value,), out),
            None => out matches Ok(Self::All { exclude }) && exclude@ == Set::<String>::empty(),
        },
    {
        match input {
            Some(value) => parse(value),
            None => Ok(Self::All { exclude: BTreeSet::new() }),
        }
    }
}

pub(crate) fn host_directory(directory: bool) -> (out: Result<(), &'static str>)
    ensures out == if directory { Ok(()) } else { Err("host root is not a directory") },
{
    if directory { Ok(()) } else { Err("host root is not a directory") }
}

pub(crate) fn optional<T, E, F: FnOnce(&E) -> bool>(read: Result<T, E>, missing: F)
    -> (out: Result<Option<T>, E>)
    requires forall|e: &E| missing.requires((e,)),
    ensures match read {
        Ok(value) => out == Ok::<Option<T>, E>(Some(value)),
        Err(e) => (missing.ensures((&e,), true) && out == Ok::<Option<T>, E>(None))
            || (missing.ensures((&e,), false) && out == Err::<Option<T>, E>(e)),
    },
{
    match read {
        Ok(value) => Ok(Some(value)),
        Err(e) => if missing(&e) { Ok(None) } else { Err(e) },
    }
}

/// A local publisher cannot subscribe, even when its selection would also fail.
pub(crate) fn subscriber<T, F: FnOnce() -> Result<T, String>>(local: bool, read: F)
    -> (out: Result<T, String>)
    requires !local ==> read.requires(()),
    ensures if local { out matches Err(e) && e@ == "host uses a local instruction manifest; use generate"@ }
        else { read.ensures((), out) },
{
    if local { return Err("host uses a local instruction manifest; use generate".to_string()); }
    read()
}
}

#[cfg(not(verus_keep_ghost))]
impl Selection {
    // verus-boundary 43e6e44f280b82ad81cf0080467adac018ecb3fa1e319764203b4729d30ddfeb Supply file bytes, the OS NotFound classification and the JSON decoder to optional and decode.
    fn read(root: &Path) -> Result<Self, String> {
        host_directory(root.is_dir())
            .map_err(|message| format!("{message}: {}", root.display()))?;
        let path = root.join(CONFIG);
        let input = optional(fs::read(&path), |e| e.kind() == io::ErrorKind::NotFound)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        Self::decode(input, |bytes| {
            serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
        })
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
// verus-boundary 7537e3b58b6c97bdbb407222c63cfa9efcd65ecd1f8fac46f4f75bc07adc2cae Pass manifest metadata, a regular-file snapshot and JSON decoding to subscriber and Selection::decode.
fn inputs(root: &Path) -> Result<(Option<super::transaction::Snapshot>, Selection), String> {
    use super::{MANIFEST, metadata, regular};
    host_directory(root.is_dir()).map_err(|message| format!("{message}: {}", root.display()))?;
    super::parents(root, MANIFEST, &mut BTreeSet::new())?;
    let selected = subscriber(metadata(&root.join(MANIFEST))?.is_some(), || {
        regular(&root.join(CONFIG))
    })?;
    let selection = Selection::decode(selected.as_ref(), |input| {
        serde_json::from_slice(&input.bytes).map_err(|error| format!("{CONFIG}: {error}"))
    })?;
    Ok((selected, selection))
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
// verus-boundary 13b7ad3cea68734300e999ac0de589ee5f9e7108365f7e42117509cc71ee2b6e Encode the host snapshot, guide_trace ranges and feed observations as JSON.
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
    let block = rule_selection::subscription_block(
        text.as_bytes(),
        super::RESERVED,
        super::BEGIN,
        super::END,
    )?;
    let roots = super::root_guides(root, &block)?;
    let alias = roots.new_alias.is_none();
    let before = roots.guide.before.as_ref();
    let sha256 = before.map(|s| digest(&s.bytes));
    let (state, ranges) = guide_trace(
        before.map(|s| s.bytes.len()),
        roots.old_span,
        roots.guide.unchanged(),
    );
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
// verus-boundary 6f1ed26d267926edcd13eb36e85afbda0e3a915788e47a7bd13710c103d7d76e Supply the captured selection digest to sync_inputs and bind its maps with the real guide paths and alias.
pub(super) fn sync(
    host: &Path,
    fetch: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<Vec<std::path::PathBuf>, String> {
    use super::{Fault, MANIFEST, transaction};

    transaction::run(host, Fault::default(), |root| {
        let (selected, selection) = inputs(root)?;
        let text = read_selected(&selection, fetch, |_, _| {})?;
        let block = rule_selection::subscription_block(
            text.as_bytes(),
            super::RESERVED,
            super::BEGIN,
            super::END,
        )?;
        let mut changes = vec![];
        let roots = super::root_guides(root, &block)?;
        let alias = super::stage_roots(&mut changes, roots.guide, roots.new_alias);
        let (observed, absent) = transaction::sync_inputs(
            CONFIG.to_owned(),
            MANIFEST.to_owned(),
            selected
                .as_ref()
                .map(|snapshot| transaction::sha256(&snapshot.bytes)),
        );
        let bindings = transaction::bind_inputs(
            root,
            observed,
            absent,
            changes.iter().filter(|change| change.unchanged()).collect(),
            alias,
        )?;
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
