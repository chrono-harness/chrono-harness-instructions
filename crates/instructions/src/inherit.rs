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

/// Missing defaults to Chinese. A present, non-UTF-8 OS value is invalid.
pub fn feed_locale(value: Option<Option<&str>>) -> (out: Option<(&'static str, &'static str)>)
    ensures match out {
        Some((language, file)) =>
            ((value matches Some(Some(v)) && v@ == "en"@) && language@ == "en"@ && file@ == "rules.en.json"@)
            || ((value.is_none() || (value matches Some(Some(v)) && v@ == "zh-CN"@)) && language@ == "zh-CN"@ && file@ == "rules.json"@),
        None => value == Some(None) || (value matches Some(Some(v)) && v@ != "en"@ && v@ != "zh-CN"@),
    },
{
    match value {
        None => Some(("zh-CN", "rules.json")),
        Some(None) => None,
        Some(Some(s)) => if s == "en" { Some(("en", "rules.en.json")) }
            else if s == "zh-CN" { Some(("zh-CN", "rules.json")) }
            else { None },
    }
}

pub(crate) fn response<T, E, F: FnOnce() -> E>(success: bool, stdout: T, failure: F)
    -> (out: Result<T, E>)
    requires !success ==> failure.requires(()),
    ensures if success { out == Ok::<T, E>(stdout) }
        else { out matches Err(e) && failure.ensures((), e) },
{
    if success { Ok(stdout) } else { Err(failure()) }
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
#[cfg(verus_keep_ghost)]
use super::{Mode, Row, row};
#[cfg(not(verus_keep_ghost))]
use crate::rule_selection::{self, Mode, Row, row};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::OsStr,
    fs, io,
    path::Path,
    process::{Command, Output},
};
#[cfg(verus_keep_ghost)]
use vstd::{std_specs::btree::btree_set_inv, utf8::encode_utf8};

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
/// First root to localize, or first rejected body in publication order.
pub(crate) fn first<T, F: Fn(&T) -> bool>(rows: &[T], test: F) -> (out: Option<usize>)
    requires forall|item: &T| test.requires((item,)),
    ensures match out {
        Some(n) => n < rows.len() && test.ensures((&rows@[n as int],), true)
            && forall|i:int| 0 <= i < n ==> #[trigger] test.ensures((&rows@[i],), false),
        None => forall|i:int| 0 <= i < rows.len() ==> #[trigger] test.ensures((&rows@[i],), false),
    },
{
    let mut n = 0usize;
    while n < rows.len()
        invariant n <= rows.len(), forall|item: &T| test.requires((item,)),
            forall|i:int| 0 <= i < n ==> #[trigger] test.ensures((&rows@[i],), false),
        decreases rows.len() - n,
    {
        let hit = test(&rows[n]);
        assert(test.ensures((&rows@[n as int],), hit));
        if hit { return Some(n); }
        assert forall|i:int| 0 <= i < n+1 implies #[trigger] test.ensures((&rows@[i],), false) by {
            if i < n { assert(test.ensures((&rows@[i],), false)); }
        }
        n += 1;
    }
    None
}

/// Borrow the decoder's ID, Unicode trim result and host lookup without cloning the feed.
pub(crate) struct Input<'a> {
    pub id: &'a String,
    pub trimmed: &'a [u8],
    pub listed: Option<&'a [u8]>,
}

pub(crate) open spec fn invalid(rows: Seq<Input>, i: int) -> bool {
    encode_utf8(rows[i].id@).len() == 0 || rows[i].trimmed@.len() == 0
        || rows.take(i).map(|_, r: Input| r.id@).to_set().contains(rows[i].id@)
}

pub(crate) open spec fn selected(mode: &Mode, r: Input) -> bool {
    let listed = r.listed matches Some(value) && value@ == encode_utf8(r.id@);
    match mode { Mode::All => !listed, Mode::Only => listed, Mode::Off => false }
}

/// Validate every row, including omissions. Report the first bad index or
/// one trace/render decision per input in the original order.
pub(crate) fn admit(mode: &Mode, rows: &[Input]) -> (out: Result<Vec<bool>, usize>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(),
    ensures match out {
        Err(n) => n < rows.len() && invalid(rows@, n as int)
            && forall|i:int| 0 <= i < n ==> !#[trigger] invalid(rows@, i),
        Ok(flags) => flags.len() == rows.len() && forall|i:int| 0 <= i < rows.len() ==>
            !invalid(rows@, i) && #[trigger] flags@[i] == selected(mode, rows@[i]),
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    proof { super::catalog::string_key_equality(); }
    let mut seen: BTreeSet<&String> = BTreeSet::new();
    let mut flags = Vec::new();
    let mut i = 0usize;
    while i < rows.len()
        invariant
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            btree_set_inv(&seen), i <= rows.len(), flags.len() == i,
            seen.deep_view() == rows@.take(i as int).map(|_, r: Input| r.id@).to_set(),
            forall|j:int| 0 <= j < i ==> !#[trigger] invalid(rows@, j),
            forall|j:int| 0 <= j < i ==> #[trigger] flags@[j] == selected(mode, rows@[j]),
        decreases rows.len() - i,
    {
        let r = &rows[i];
        let id = r.id.as_str().as_bytes();
        let duplicate = seen.contains(&r.id);
        assert(duplicate == seen.deep_view().contains(r.id@));
        let previous = if duplicate { Some(id) } else { None };
        let action = row(mode, id, r.trimmed, r.listed, previous);
        assert((action is Invalid) == invalid(rows@, i as int));
        let keep = match action {
            Row::Invalid => return Err(i),
            Row::Publish => true,
            Row::Omit => false,
        };
        assert(keep == selected(mode, *r));
        flags.push(keep);
        seen.insert(r.id);
        proof {
            let prefix = rows@.take(i as int).map(|_, r: Input| r.id@);
            let next = rows@.take(i + 1).map(|_, r: Input| r.id@);
            assert(next =~= prefix.push(r.id@));
            prefix.lemma_push_to_set_commute(r.id@);
        }
        i += 1;
    }
    Ok(flags)
}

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
// verus-boundary e0a95b9f2477194115c5ebe3228fa51b2a7f6b48a3e2a56ff7e328324d286eb6 Decode embedded JSON and apply the locale at the index returned by first.
pub(super) fn publish(locale: &str) -> Result<String, String> {
    let mut manifest: Manifest = catalog::parse(catalog::DEFAULT_MANIFEST.as_bytes())?;
    let catalog: Catalog = catalog::parse(catalog::DEFAULT_CATALOG.as_bytes())?;
    let root = first(&manifest.outputs, |output| {
        output.format == catalog::Format::RootGuide
    })
    .ok_or("missing embedded root guide")?;
    manifest.outputs[root].locale = locale.to_owned();
    publish_catalog(&catalog, &manifest)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5741315259b4bfd3d7b58ee128e370a31c0c9facb923b79947528a37620f0ec8 Supply trimmed bodies to row and first, then serialize the validated projection.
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
    if let Some(i) = first(&projection.bodies, |body| {
        matches!(
            row(
                &Mode::All,
                body.id.as_bytes(),
                body.text.trim().as_bytes(),
                None,
                None
            ),
            Row::Invalid
        )
    }) {
        return Err(format!(
            "empty or duplicate upstream rule: {}",
            projection.bodies[i].id
        ));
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
// verus-boundary a34bab178f7f66ba8ed793623e882188ce3993f1efc4a90a29444dc5bb3a71d4 Supply decoded IDs, Unicode trims and host lookups to admit, then trace and render its flags.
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
    let rows = feed
        .rules
        .iter()
        .map(|rule| Input {
            id: &rule.id,
            trimmed: rule.text.trim().as_bytes(),
            listed: names
                .and_then(|names| names.get(&rule.id))
                .map(String::as_bytes),
        })
        .collect::<Vec<_>>();
    let flags = admit(&mode, &rows)
        .map_err(|i| format!("empty or duplicate upstream rule: {}", feed.rules[i].id))?;
    let mut result = Vec::new();
    for (rule, keep) in feed.rules.iter().zip(flags) {
        observe(rule, keep);
        if keep {
            append_rule(
                &mut result,
                feed.notice.as_bytes(),
                rule.id.as_bytes(),
                rule.text.as_bytes(),
            )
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
// verus-boundary eacd421df7e74b101f091b1ddba9e7a1733daf30f22b13e98cd917268443faba Bind the registered network loader to the trace reader.
pub(super) fn trace(
    root: &Path,
    locale: Option<&OsStr>,
    download: impl FnOnce(&str) -> Result<Vec<u8>, String>,
) -> Result<String, String> {
    trace_from(root, locale, |_, filename| fetch(filename, download))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 23df872ceeac774706b9d9b609b4c771491df948f4ba866d3d8aebdf6a04c977 Bind the embedded JSON catalog to the trace reader.
pub(super) fn trace_embedded(root: &Path, locale: Option<&OsStr>) -> Result<String, String> {
    trace_from(root, locale, |locale, filename| {
        Ok((
            format!("embedded:{filename}"),
            publish(locale)?.into_bytes(),
        ))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fa6a09587527b5a4badfb5c656659d633dd127b34158582d8f1ffb02717c151b Encode the host snapshot, guide_trace ranges and feed observations as JSON.
fn trace_from(
    root: &Path,
    locale: Option<&OsStr>,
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
            let (locale, filename) = endpoint(locale)?;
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
// verus-boundary 6ebd469a7072f91dddcf500f165ca82fd596d7448a555440d676014c7609d431 Fetch the file selected by feed_locale from the registered channel.
pub(super) fn fetch(
    filename: &str,
    download: impl FnOnce(&str) -> Result<Vec<u8>, String>,
) -> Result<(String, Vec<u8>), String> {
    let url = format!("{CHANNEL}/{filename}");
    let bytes = download(&url)?;
    Ok((url, bytes))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ca944cfc6860165c60e8e85cea4a556947e0cfa1d35ae409b058b3255130caac Convert the OS locale environment observation to feed_locale input.
pub(super) fn endpoint(locale: Option<&OsStr>) -> Result<(&'static str, &'static str), String> {
    feed_locale(locale.map(OsStr::to_str))
        .ok_or_else(|| "CHRONO_INSTRUCTIONS_LOCALE must be en or zh-CN".into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d79ffc2165c8f6e9fe07b4edb9f6d6eea9a95f676f06ebe6a3169c5c1c7750dd Pass the command status and stdout to response and format OS diagnostics.
pub(super) fn download(
    url: &str,
    run: impl FnOnce(&mut Command) -> io::Result<Output>,
) -> Result<Vec<u8>, String> {
    let output = run(Command::new("curl").args([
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
    ]))
    .map_err(|e| format!("fetch upstream rules: {e}"))?;
    response(output.status.success(), output.stdout, || {
        format!(
            "fetch upstream rules ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        )
    })
}
