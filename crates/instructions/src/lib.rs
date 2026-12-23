//! Explicit host instruction generation. No judge execution or host discovery.

#[cfg(verus_keep_ghost)]
use super::verified_bytes;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
pub(crate) fn positions(bytes: &[u8], needle: &[u8]) -> (offsets: Vec<usize>)
    ensures
        forall|i:usize| offsets@.contains(i) <==>
            (needle.len() > 0 && i + needle.len() <= bytes.len()
             && bytes@.subrange(i as int, i + needle.len()) == needle@),
        forall|i:int,j:int| 0 <= i < j < offsets.len() ==> offsets@[i] < offsets@[j],
{
    let mut offsets = Vec::<usize>::new();
    if needle.len() == 0 || needle.len() > bytes.len() { return offsets; }
    let stop = bytes.len() - needle.len() + 1;
    for index in 0..stop
        invariant
            0 < needle.len() <= bytes.len(), stop + needle.len() == bytes.len() + 1,
            forall|i:usize| offsets@.contains(i) <==> i < index &&
                bytes@.subrange(i as int, i + needle.len()) == needle@,
            forall|i:int| 0 <= i < offsets.len() ==> offsets@[i] < index,
            forall|i:int,j:int| 0 <= i < j < offsets.len() ==> offsets@[i] < offsets@[j],
    {
        let ghost old_offsets = offsets@;
        let found = verified_bytes::equal(&bytes[index..index + needle.len()], needle);
        if found { offsets.push(index); }
        assert forall|i:usize| offsets@.contains(i) <==> i < index + 1 &&
            bytes@.subrange(i as int, i + needle.len()) == needle@ by {
            assert(old_offsets.contains(i) <==> i < index &&
                bytes@.subrange(i as int, i + needle.len()) == needle@);
            if found {
                if offsets@.contains(i) {
                    let j = choose|j:int| 0 <= j < offsets.len() && offsets@[j] == i;
                    if j < old_offsets.len() { assert(old_offsets[j] == i); }
                    else { assert(i == index); }
                }
                if old_offsets.contains(i) {
                    let j = choose|j:int| 0 <= j < old_offsets.len() && old_offsets[j] == i;
                    assert(offsets@[j] == i);
                }
                if i == index { assert(offsets@[old_offsets.len() as int] == i); }
            }
        }
    }
    offsets
}

pub(crate) enum CommandRoute {
    Event, Verify, Sign, Sync, Publish, Localized, Trace, Embedded, Rules, Help, Version, Init, Generate, Usage,
}

/// Only option names affect routing. Path arguments can contain non-UTF8 bytes.
pub(crate) fn route(n: usize, op: &str, flag: &str, third: &str, last: &str) -> (out: CommandRoute)
    ensures out == (
        if n == 1 && (op@ == "machine"@ || op@ == "event-regex"@ || op@ == "event-read"@ || op@ == "event-format"@) { CommandRoute::Event }
        else if n == 3 && op@ == "event-read"@ && flag@ == "--trust"@ { CommandRoute::Verify }
        else if n == 5 && op@ == "event-format"@ && flag@ == "--sign-key"@ && third@ == "--source"@ { CommandRoute::Sign }
        else if n == 3 && op@ == "sync-rules"@ && flag@ == "--host-root"@ { CommandRoute::Sync }
        else if n == 1 && op@ == "publish-rules"@ { CommandRoute::Publish }
        else if n == 3 && op@ == "publish-rules"@ && flag@ == "--locale"@ { CommandRoute::Localized }
        else if n == 4 && op@ == "rules"@ && flag@ == "--host-root"@ && third@ == "--trace"@ { CommandRoute::Trace }
        else if n == 5 && op@ == "rules"@ && flag@ == "--host-root"@ && third@ == "--trace"@ && last@ == "--embedded"@ { CommandRoute::Embedded }
        else if n == 3 && op@ == "rules"@ && flag@ == "--host-root"@ { CommandRoute::Rules }
        else if n == 0 || n == 1 && (op@ == "help"@ || op@ == "--help"@ || op@ == "-h"@) { CommandRoute::Help }
        else if n == 1 && op@ == "--version"@ { CommandRoute::Version }
        else if op@ == "init"@ { CommandRoute::Init }
        else if op@ == "generate"@ { CommandRoute::Generate }
        else { CommandRoute::Usage }
    ),
{
    if n == 1 && (op == "machine" || op == "event-regex" || op == "event-read" || op == "event-format") { CommandRoute::Event }
    else if n == 3 && op == "event-read" && flag == "--trust" { CommandRoute::Verify }
    else if n == 5 && op == "event-format" && flag == "--sign-key" && third == "--source" { CommandRoute::Sign }
    else if n == 3 && op == "sync-rules" && flag == "--host-root" { CommandRoute::Sync }
    else if n == 1 && op == "publish-rules" { CommandRoute::Publish }
    else if n == 3 && op == "publish-rules" && flag == "--locale" { CommandRoute::Localized }
    else if n == 4 && op == "rules" && flag == "--host-root" && third == "--trace" { CommandRoute::Trace }
    else if n == 5 && op == "rules" && flag == "--host-root" && third == "--trace" && last == "--embedded" { CommandRoute::Embedded }
    else if n == 3 && op == "rules" && flag == "--host-root" { CommandRoute::Rules }
    else if n == 0 || n == 1 && (op == "help" || op == "--help" || op == "-h") { CommandRoute::Help }
    else if n == 1 && op == "--version" { CommandRoute::Version }
    else if op == "init" { CommandRoute::Init }
    else if op == "generate" { CommandRoute::Generate }
    else { CommandRoute::Usage }
}

pub(crate) enum InitOption { Host, Method, Context, Locale, Invalid }

pub(crate) fn option_kind(init: bool, key: &str) -> (out: InitOption)
    ensures
        (out is Host) == (key@ == "--host-root"@),
        (out is Method) == (init && key@ == "--methodology"@),
        (out is Context) == (init && key@ == "--host-context"@),
        (out is Locale) == (init && key@ == "--locale"@),
{
    proof {
        reveal_strlit("--host-root");
        reveal_strlit("--methodology");
        reveal_strlit("--host-context");
        reveal_strlit("--locale");
    }
    if key == "--host-root" { InitOption::Host }
    else if init && key == "--methodology" { InitOption::Method }
    else if init && key == "--host-context" { InitOption::Context }
    else if init && key == "--locale" { InitOption::Locale }
    else { InitOption::Invalid }
}

pub(crate) fn accept_value(occupied: bool, empty: bool) -> (ok: bool)
    ensures ok == (!occupied && !empty),
{ !occupied && !empty }

/// Fold each complete OS pair once. Keep values opaque, including non-UTF-8 paths.
pub(crate) struct Options<T> {
    pub host: Option<T>, pub method: Option<T>, pub context: Option<T>, pub locale: Option<T>,
}

impl<T> Options<T> {
    pub(crate) fn empty() -> (o: Self)
        ensures o.host.is_none() && o.method.is_none() && o.context.is_none() && o.locale.is_none(),
    { Self { host: None, method: None, context: None, locale: None } }

    pub(crate) fn insert(self, key: InitOption, value: T, empty: bool) -> (out: Option<Self>)
        ensures out == if empty { None } else {
            match key {
                InitOption::Host if self.host.is_none() => Some(Self { host: Some(value), ..self }),
                InitOption::Method if self.method.is_none() => Some(Self { method: Some(value), ..self }),
                InitOption::Context if self.context.is_none() => Some(Self { context: Some(value), ..self }),
                InitOption::Locale if self.locale.is_none() => Some(Self { locale: Some(value), ..self }),
                _ => None,
            }
        },
    {
        match key {
            InitOption::Host if accept_value(self.host.is_some(), empty) =>
                Some(Self { host: Some(value), ..self }),
            InitOption::Method if accept_value(self.method.is_some(), empty) =>
                Some(Self { method: Some(value), ..self }),
            InitOption::Context if accept_value(self.context.is_some(), empty) =>
                Some(Self { context: Some(value), ..self }),
            InitOption::Locale if accept_value(self.locale.is_some(), empty) =>
                Some(Self { locale: Some(value), ..self }),
            _ => None,
        }
    }
}

pub(crate) enum Generation<T> {
    Init(T, Option<T>, Option<T>, Option<T>),
    Generate(T),
    Usage,
}

/// Only a complete, valid set containing a host may reach a writing operation.
pub(crate) fn generation<T>(cmd: CommandRoute, pairs: Option<Options<T>>, trailing: bool)
    -> (out: Generation<T>)
    ensures out == match (cmd, pairs) {
        (CommandRoute::Init, Some(o)) if !trailing && o.host.is_some() =>
            Generation::Init(o.host.unwrap(), o.method, o.context, o.locale),
        (CommandRoute::Generate, Some(o)) if !trailing && o.host.is_some() &&
            o.method.is_none() && o.context.is_none() && o.locale.is_none() =>
            Generation::Generate(o.host.unwrap()),
        _ => Generation::Usage,
    },
{
    if trailing { return Generation::Usage; }
    let Some(Options { host: Some(host), method, context, locale }) = pairs else {
        return Generation::Usage;
    };
    match cmd {
        CommandRoute::Init => Generation::Init(host, method, context, locale),
        CommandRoute::Generate if method.is_none() && context.is_none() && locale.is_none() =>
            Generation::Generate(host),
        _ => Generation::Usage,
    }
}

pub(crate) fn distinct_sources(catalog: &[u8], context: &[u8], manifest: &[u8]) -> (ok: bool)
    ensures ok == (catalog@ != context@ && catalog@ != manifest@ && context@ != manifest@),
{
    !verified_bytes::equal(catalog, context) && !verified_bytes::equal(catalog, manifest)
        && !verified_bytes::equal(context, manifest)
}

pub(crate) fn valid_alias(literal: bool, regular: bool) -> (ok: bool)
    ensures ok == (literal && regular),
{ literal && regular }

/// Prefer CLAUDE for text and permissions. A second regular root must agree
/// after rendering, even when the old managed blocks differed.
pub(crate) fn guide_sources<'a, T>(primary: Option<&'a T>, alternate: Option<&'a T>)
    -> (out: (Option<&'a T>, Option<&'a T>, bool))
    ensures out.0 == if primary.is_some() { primary } else { alternate },
        out.1 == if primary.is_some() { alternate } else { None },
        out.2 == (primary.is_none() && alternate.is_some()),
{
    match primary {
        Some(_) => (primary, alternate, false),
        None => (alternate, None, alternate.is_some()),
    }
}

/// The installed alias stays bound when there is no alias change to stage.
pub(crate) fn stage_roots<T>(changes: &mut Vec<T>, guide: T, new_alias: Option<T>) -> (bound: bool)
    ensures bound == new_alias.is_none(),
        final(changes)@ == match new_alias {
            Some(link) => old(changes)@.push(guide).push(link),
            None => old(changes)@.push(guide),
        },
{
    changes.push(guide);
    if let Some(link) = new_alias {
        changes.push(link);
        return false;
    }
    true
}

pub(crate) enum PathUse { Allowed, NonCanonical, Reserved, ExternalSource }

/// A registered relative path has only nonempty, named components.
pub(crate) fn canonical_component(part: &[u8]) -> (valid: bool)
    ensures valid == named(part@),
{
    match part.len() {
        0 => false,
        1 => part[0] != 46u8,
        2 => part[0] != 46u8 || part[1] != 46u8,
        _ => true,
    }
}

pub(crate) open spec fn named(part: Seq<u8>) -> bool {
    part.len() > 0 && !(part.len() == 1 && part[0] == 46u8)
        && !(part.len() == 2 && part[0] == 46u8 && part[1] == 46u8)
}

/// The OS and Unicode library supply observations; every component must qualify.
pub(crate) fn canonical_path(absolute: bool, backslash: bool, control: bool, parts: &[&[u8]])
    -> (valid: bool)
    ensures valid == (!absolute && !backslash && !control && parts.len() > 0
        && forall|i:int| 0 <= i < parts.len() ==> named(#[trigger] parts@[i]@)),
{
    if absolute || backslash || control || parts.is_empty() { return false; }
    for i in 0..parts.len()
        invariant forall|j:int| 0 <= j < i ==> named(#[trigger] parts@[j]@),
    {
        if !canonical_component(parts[i]) { return false; }
    }
    true
}

pub(crate) fn parent_parts<T>(parts: &[T]) -> (dirs: &[T])
    ensures dirs@ == if parts.len() == 0 { Seq::empty() } else { parts@.drop_last() },
{
    if parts.is_empty() { parts } else { &parts[..parts.len()-1] }
}

/// Only an absent directory needs creation. Do not follow a link or other file.
pub(crate) fn plan_parent<K, F: FnOnce() -> K>(directory: Option<bool>, path: F)
    -> (out: Result<Option<K>, &'static str>)
    requires path.requires(()),
    ensures match directory {
        Some(false) => out == Err("expected a directory, not a symlink or other type"),
        Some(true) => out == Ok(None),
        None => out matches Ok(Some(key)) && path.ensures((), key),
    },
{
    match directory {
        Some(false) => Err("expected a directory, not a symlink or other type"),
        Some(true) => Ok(None),
        None => Ok(Some(path())),
    }
}

pub open spec fn under(path: Seq<u8>, directory: Seq<u8>) -> bool {
    path.len() > directory.len()
        && path.subrange(0, directory.len() as int) == directory
        && path[directory.len() as int] == 47u8
}

/// Distinguish a registered directory, its descendants and unrelated prefix matches.
pub(crate) fn directory_relation(path: &[u8], directory: &[u8]) -> (relation: (bool, bool))
    ensures relation.0 == (path@ == directory@), relation.1 == under(path@, directory@),
{
    if path.len() < directory.len() { return (false,false); }
    let same = verified_bytes::equal(&path[0..directory.len()], directory);
    if path.len() == directory.len() {
        assert(path@.subrange(0, directory.len() as int) =~= path@);
        (same, false)
    } else {
        (false, same && path[directory.len()] == 47u8)
    }
}

pub(crate) fn registered_path(path: &[u8], canonical: bool, source: bool) -> (result: PathUse)
    ensures ({
        let state = ".chrono-harness/state".spec_bytes();
        let retention = ".chrono-harness/retention.json".spec_bytes();
        let reserved = path@ == state || under(path@, state)
            || path@ == retention || under(path@, retention);
        let external = source && !under(path@, ".chrono-harness".spec_bytes());
        &&& (result is NonCanonical) == !canonical
        &&& (result is Reserved) == (canonical && reserved)
        &&& (result is ExternalSource) == (canonical && !reserved && external)
        &&& (result is Allowed) == (canonical && !reserved && !external)
    }),
{
    if !canonical { return PathUse::NonCanonical; }
    let state = directory_relation(path, ".chrono-harness/state".as_bytes());
    let retention = directory_relation(path, ".chrono-harness/retention.json".as_bytes());
    if state.0 || state.1 || retention.0 || retention.1 { return PathUse::Reserved; }
    if source && !directory_relation(path, ".chrono-harness".as_bytes()).1 {
        return PathUse::ExternalSource;
    }
    PathUse::Allowed
}
}

#[cfg(not(verus_keep_ghost))]
mod catalog;
#[cfg(not(verus_keep_ghost))]
pub mod event_identity;
#[cfg(not(verus_keep_ghost))]
pub mod github_event;
#[cfg(not(verus_keep_ghost))]
mod inherit;
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub mod publication_decision;
#[cfg(not(verus_keep_ghost))]
pub mod rule_selection;
#[cfg(not(verus_keep_ghost))]
pub mod signed_event;
#[cfg(not(verus_keep_ghost))]
mod transaction;
#[cfg(not(verus_keep_ghost))]
mod verified_bytes;

#[cfg(not(verus_keep_ghost))]
use catalog::{Catalog, Format, Manifest};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
use std::ffi::{OsStr, OsString};
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
use transaction::{Change, Fault, Snapshot};

#[cfg(not(verus_keep_ghost))]
const MANIFEST: &str = ".chrono-harness/instructions/manifest.json";
#[cfg(not(verus_keep_ghost))]
const METHOD: &str = ".chrono-harness/instructions/methodology.md";
#[cfg(not(verus_keep_ghost))]
const CONTEXT: &str = ".chrono-harness/instructions/host-context.md";
#[cfg(not(verus_keep_ghost))]
const BEGIN: &[u8] = b"<!-- chrono-instructions:begin -->";
#[cfg(not(verus_keep_ghost))]
const END: &[u8] = b"<!-- chrono-instructions:end -->";
#[cfg(not(verus_keep_ghost))]
const RESERVED: &[u8] = b"<!-- chrono-instructions";
#[cfg(not(verus_keep_ghost))]
const CATALOG: &str = ".chrono-harness/instructions/catalog.json";

#[cfg(not(verus_keep_ghost))]
struct InitSources {
    methodology: Option<Vec<u8>>,
    context: Option<Vec<u8>>,
    locale: Option<String>,
    external: Vec<transaction::ExternalInput>,
}

#[cfg(not(verus_keep_ghost))]
impl InitSources {
    // verus-boundary d4d43545f7598d526a12e95832335f4a720aa309ec5ff16903a8d43bde0597d5 Read optional external source paths, validate UTF-8 and retain their filesystem observations.
    fn read(methodology: Option<&Path>, context: Option<&Path>) -> Result<Self, String> {
        let mut external = Vec::new();
        let mut read = |path: &Path| {
            let (bytes, binding) = transaction::external_input(path)?;
            utf8(path, &bytes)?;
            external.push(binding);
            Ok::<_, String>(bytes)
        };
        let methodology = methodology.map(&mut read).transpose()?;
        let context = context.map(&mut read).transpose()?;
        Ok(Self {
            methodology,
            context,
            locale: None,
            external,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b357bfbb456c89a5176d4e825add896986040f18aba1b1b6bf1438f1e9dab458 Supply registered source paths and envelope markers to guide_block.
fn managed_block(manifest: &Manifest, frame: &str, body: &str) -> Vec<u8> {
    manifest.root().guide_block(
        frame,
        body,
        MANIFEST,
        &manifest.catalog,
        &manifest.host_context,
        BEGIN,
        END,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e66538046971c908599e7f869fa8dddd93109b39179eed0ba439360d7bc9a58f Format a native filesystem diagnostic.
fn error(path: &Path, message: impl std::fmt::Display) -> String {
    format!("{}: {message}", path.display())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ca533229259896a373be36a824076c45b27d41ecb4aa146a1732065725ff4df1 Observe symlink metadata without following the final component.
fn metadata(path: &Path) -> Result<Option<fs::Metadata>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => Ok(Some(meta)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(error(path, e)),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0364a984c19b3e8ee6225107b12bdda99a68812ed5a515be0d6f33da46191454 Supply filesystem metadata, identity and bytes to regular_input and stable_read.
fn regular(path: &Path) -> Result<Option<Snapshot>, String> {
    let Some(meta) = metadata(path)? else {
        return Ok(None);
    };
    use std::os::unix::fs::MetadataExt;
    transaction::regular_input(meta.is_file(), meta.nlink()).map_err(|e| error(path, e))?;
    let identity = transaction::identity(path)?;
    let bytes = fs::read(path).map_err(|e| error(path, e))?;
    let after = fs::symlink_metadata(path).map_err(|e| error(path, e))?;
    if !transaction::stable_read(
        &identity,
        &transaction::identity(path)?,
        transaction::stamp(&meta),
        false,
        || Ok::<_, String>(transaction::stamp(&after)),
    )? {
        return Err(error(
            path,
            "regular file identity/content changed during read",
        ));
    }
    Ok(Some(Snapshot {
        bytes,
        mode: transaction::retained_mode(meta.mode()),
        identity,
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8680ef75216a4c16f0b156dc19d433d6d3dc7d8b4c2c24fe32342629f9291f05 Map the standard UTF-8 decoder error to a path diagnostic.
fn utf8(path: &Path, bytes: &[u8]) -> Result<(), String> {
    std::str::from_utf8(bytes)
        .map(|_| ())
        .map_err(|e| error(path, format!("expected UTF-8: {e}")))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7e87926d2fce1baebe48c7be701ae2e041a8a3031ff640ca1f8619a8d7d04cb6 Bind literal marker offsets to guide_edit and splice, and attach the native source path on failure.
fn render(path: &Path, bytes: &[u8], block: &[u8]) -> Result<rule_selection::Projection, String> {
    let reserved = positions(bytes, RESERVED);
    let (starts, ends) = if reserved.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        (positions(bytes, BEGIN), positions(bytes, END))
    };
    let edit = rule_selection::guide_edit(
        bytes,
        reserved.len(),
        &starts,
        &ends,
        BEGIN.len(),
        END.len(),
    );
    rule_selection::splice(bytes, block, edit).map_err(|e| error(path, e))
}

// Canonical lexical paths keep the registry unambiguous; existing ancestors are
// checked separately before reading or writing any registered file.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2bb813ef533070aa8b89605b490620a29fd6aa4b3b28f2569ec74eb683bb2705 Supply OS and Unicode facts and slash-separated bytes to canonical_path and registered_path.
fn relative(path: &str, source: bool) -> Result<(), String> {
    catalog::content_valid(path)?;
    let parts: Vec<_> = path.as_bytes().split(|b| *b == b'/').collect();
    let canonical = canonical_path(
        Path::new(path).is_absolute(),
        path.contains('\\'),
        path.chars().any(char::is_control),
        &parts,
    );
    match registered_path(path.as_bytes(), canonical, source) {
        PathUse::Allowed => Ok(()),
        PathUse::NonCanonical => Err(format!("{path:?}: expected canonical relative path")),
        PathUse::Reserved => Err(format!("{path}: reserved instruction state or policy path")),
        PathUse::ExternalSource => Err(format!(
            "{path}: registered inputs must be under .chrono-harness/"
        )),
    }
}

// Use Unicode case folding, then the platform's filesystem representation for
// prospective macOS paths. Lowercasing misses aliases such as straße / STRASSE.
// This conservatively rejects ambiguous spellings even on case-sensitive volumes;
// it does not change registered paths or probe the filesystem with writes.
#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
// verus-boundary fa695059d2b08e0cdc66103fd5abb14b776e9f6ddc63e8ae121340c38df71694 Derive prospective filesystem keys with macOS CoreFoundation.
fn mac_path_key(path: &str) -> Result<Vec<u8>, String> {
    use std::ffi::{c_char, c_void};
    #[link(name = "CoreFoundation", kind = "framework")]
    unsafe extern "C" {
        fn CFStringCreateWithBytes(
            allocator: *const c_void,
            bytes: *const u8,
            count: isize,
            encoding: u32,
            external: u8,
        ) -> *const c_void;
        fn CFStringCreateMutableCopy(
            allocator: *const c_void,
            capacity: isize,
            string: *const c_void,
        ) -> *mut c_void;
        fn CFStringFold(string: *mut c_void, flags: usize, locale: *const c_void);
        fn CFStringGetMaximumSizeOfFileSystemRepresentation(string: *const c_void) -> isize;
        fn CFStringGetFileSystemRepresentation(
            string: *const c_void,
            buffer: *mut c_char,
            size: isize,
        ) -> u8;
        fn CFRelease(value: *const c_void);
    }
    let count = isize::try_from(path.len()).map_err(|_| format!("{path}: path too long"))?;
    // SAFETY: create from a live UTF-8 slice using the SDK's UTF-8 encoding
    // constant. Fold only a mutable copy, using kCFCompareCaseInsensitive (1)
    // and the canonical system locale (NULL), not the user's locale. Check the
    // allocations and buffer bound; release both owned CF strings on every
    // return path. CF never retains the supplied byte buffer.
    unsafe {
        let original =
            CFStringCreateWithBytes(std::ptr::null(), path.as_ptr(), count, 0x08000100, 0);
        if original.is_null() {
            return Err(format!(
                "{path}: cannot create macOS path comparison string"
            ));
        }
        let string = CFStringCreateMutableCopy(std::ptr::null(), 0, original);
        CFRelease(original);
        if string.is_null() {
            return Err(format!("{path}: cannot copy macOS path comparison string"));
        }
        CFStringFold(string, 1, std::ptr::null());
        let size = CFStringGetMaximumSizeOfFileSystemRepresentation(string);
        if size <= 0 {
            CFRelease(string);
            return Err(format!("{path}: cannot size macOS path comparison string"));
        }
        let mut bytes = vec![0u8; size as usize];
        let converted =
            CFStringGetFileSystemRepresentation(string, bytes.as_mut_ptr().cast(), size);
        CFRelease(string);
        if converted == 0 {
            return Err(format!("{path}: cannot encode macOS filesystem path"));
        }
        let end = bytes
            .iter()
            .position(|b| *b == 0)
            .ok_or_else(|| format!("{path}: missing filesystem string terminator"))?;
        bytes.truncate(end);
        Ok(bytes)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 29d53d368628eb27121aa6f15ec9999c34bcdfb73005c580ba69056bdbdd2f12 Supply ordered path components and directory observations to parent_parts, in_order and plan_parent.
fn parents(root: &Path, relative: &str, directories: &mut BTreeSet<PathBuf>) -> Result<(), String> {
    let parts: Vec<_> = relative.split('/').collect();
    catalog::in_order(
        parent_parts(&parts),
        (root.to_path_buf(), directories),
        |(mut path, dirs), _, part| {
            path.push(part);
            let directory = metadata(&path)?.map(|meta| meta.file_type().is_dir());
            dirs.extend(plan_parent(directory, || path.clone()).map_err(|e| error(&path, e))?);
            Ok::<_, String>((path, dirs))
        },
    )?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c67ca6b5752b831c5717e8d2ec59ed623c6fc6356596605d4bf72e7cf9ab7ab3 Read required source bytes through the regular file adapter.
fn required(root: &Path, path: &str) -> Result<Vec<u8>, String> {
    let full = root.join(path);
    let snapshot = regular(&full)?.ok_or_else(|| error(&full, "registered source is missing"))?;
    utf8(&full, &snapshot.bytes)?;
    Ok(snapshot.bytes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 674a8bf42fd459b0383c2774ad5cd54a1fa3117817b30b454615b93b00c75533 Decode the embedded catalog and supply the reserved path to for_method.
fn raw_catalog(locale: &str) -> Result<Catalog, String> {
    let cat: Catalog = catalog::parse(catalog::DEFAULT_CATALOG.as_bytes())?;
    cat.for_method(locale, METHOD)
        .ok_or_else(|| format!("unregistered locale {locale}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 32c6b99b9875db2ce0abec594d3dc1326d78aa64425c7bd4f777fa5760e83444 Decode the embedded manifest and apply bind_locale to its single root.
fn raw_manifest(locale: &str) -> Result<Manifest, String> {
    let mut manifest: Manifest = catalog::parse(catalog::DEFAULT_MANIFEST.as_bytes())?;
    manifest.outputs[0].bind_locale(locale, true);
    Ok(manifest)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 896be5c7f3d9e7f3b25172f1e9db5cbe79a8c61945843cd68fa915f1633937dc Supply filesystem and Serde snapshots to path, registration, override, collect_rendered, map_rows, finish_changes and bind_inputs.
fn prepare(
    host: &Path,
    mut selected: Option<InitSources>,
) -> Result<(Vec<Change>, Vec<PathBuf>, transaction::Bindings), String> {
    if !cfg!(unix) {
        return Err(
            "root guide publication requires Unix symlinks; this platform is unsupported".into(),
        );
    }
    let root = host.to_path_buf();
    if !root.is_dir() {
        return Err(error(&root, "host root must be an existing directory"));
    }
    let mut directories = BTreeSet::new();
    parents(&root, MANIFEST, &mut directories)?;
    let manifest_path = root.join(MANIFEST);
    let manifest_before = regular(&manifest_path)?;
    let mut changes = Vec::new();
    let mut pending = BTreeMap::<String, Vec<u8>>::new();
    let mut observed_inputs = BTreeMap::new();
    let mut bind = |path: &str, bytes: &[u8]| {
        observed_inputs.insert(path.into(), transaction::sha256(bytes));
    };
    use rule_selection::catalog_admission::{
        PathRole, Registration, accepts_override, alias_conflict, claim_path, descendant_path,
        registration,
    };
    let (manifest, new_manifest) = match registration(manifest_before.as_ref(), selected.as_ref()) {
        Registration::Retained(existing) => {
            bind(MANIFEST, &existing.bytes);
            let manifest: Manifest = catalog::parse(&existing.bytes)
                .map_err(|e| error(&manifest_path, format!("invalid registration: {e}")))?;
            (manifest, false)
        }
        Registration::Missing => {
            return Err(error(
                &manifest_path,
                "missing registration; run explicit init first",
            ));
        }
        Registration::Initialize(sources) => {
            for path in [METHOD, CONTEXT, CATALOG] {
                if regular(&root.join(path))?.is_some() {
                    return Err(error(
                        &root.join(path),
                        "reserved source collision without registration",
                    ));
                }
            }
            let (catalog_bytes, initial) = if let Some(method) = &sources.methodology {
                let locale = sources.locale.as_deref().unwrap_or("und");
                pending.insert(METHOD.into(), method.clone());
                (
                    catalog::bytes(&raw_catalog(locale)?)?,
                    raw_manifest(locale)?,
                )
            } else {
                let mut initial: Manifest = catalog::parse(catalog::DEFAULT_MANIFEST.as_bytes())?;
                if let Some(locale) = &sources.locale {
                    initial.outputs[0].bind_locale(locale, false);
                }
                (catalog::DEFAULT_CATALOG.as_bytes().to_vec(), initial)
            };
            pending.insert(CATALOG.into(), catalog_bytes);
            pending.insert(CONTEXT.into(), sources.context.clone().unwrap_or_default());
            (initial, true)
        }
    };
    manifest.validate().map_err(|e| error(&manifest_path, e))?;
    for path in [&manifest.catalog, &manifest.host_context] {
        relative(path, true)?;
        parents(&root, path, &mut directories)?;
    }
    if !distinct_sources(
        manifest.catalog.as_bytes(),
        manifest.host_context.as_bytes(),
        MANIFEST.as_bytes(),
    ) {
        return Err("source/control overlap in registration".into());
    }
    let catalog_bytes = match pending.get(&manifest.catalog) {
        Some(bytes) => bytes.clone(),
        None => {
            let bytes = required(&root, &manifest.catalog)?;
            bind(&manifest.catalog, &bytes);
            bytes
        }
    };
    let cat: Catalog = catalog::parse(&catalog_bytes).map_err(|e| {
        error(
            &root.join(&manifest.catalog),
            format!("invalid catalog: {e}"),
        )
    })?;
    cat.validate()
        .map_err(|e| error(&root.join(&manifest.catalog), e))?;
    // Distinct control files and every output own one path. File variants may
    // explicitly share an input, but cannot alias a control file or output.
    let mut paths = BTreeSet::new();
    for path in [
        MANIFEST,
        &manifest.catalog,
        &manifest.host_context,
        "AGENTS.md",
    ] {
        claim_path(&mut paths, path.to_owned(), PathRole::Control)
            .map_err(|reason| format!("{path}: {reason}"))?;
    }
    let file_inputs = cat.file_inputs();
    for path in &file_inputs {
        relative(path, true)?;
        claim_path(&mut paths, (*path).to_owned(), PathRole::Source)
            .map_err(|reason| format!("{path}: {reason}"))?;
    }
    for output in &manifest.outputs {
        relative(&output.path, false)?;
        claim_path(&mut paths, output.path.clone(), PathRole::Output)
            .map_err(|reason| format!("{}: {reason}", output.path))?;
    }
    // macOS commonly uses case-insensitive volumes. Refuse inconsistent case
    // or normalization spellings, including prospective directories, even on a case-sensitive
    // macOS volume rather than publishing two ordinary aliases as two owners.
    #[cfg(target_os = "macos")]
    {
        let mut spellings = BTreeMap::new();
        for path in &paths {
            let mut prefix = String::new();
            for component in path.split('/') {
                if !prefix.is_empty() {
                    prefix.push('/');
                }
                prefix.push_str(component);
                let old = spellings.insert(mac_path_key(&prefix)?, prefix.clone());
                if let Some(previous) = alias_conflict(old.as_ref(), &prefix, true) {
                    return Err(format!(
                        "case alias or normalization alias in registered paths: {previous} and {prefix}"
                    ));
                }
            }
        }
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let mut identities = BTreeMap::new();
        for path in &paths {
            if let Some(meta) = metadata(&root.join(path))? {
                if meta.file_type().is_file() {
                    let old = identities.insert((meta.dev(), meta.ino()), path);
                    if let Some(previous) = alias_conflict(old, path, false) {
                        return Err(format!("actual file alias: {previous} and {path}"));
                    }
                }
            }
        }
    }
    for path in &paths {
        // Descendants form one ordered interval beginning at "path/".
        if let Some(other) = paths
            .range(format!("{path}/")..)
            .next()
            .filter(|other| descendant_path(path.as_bytes(), other.as_bytes()))
        {
            return Err(format!("file/ancestor conflict: {path} and {other}"));
        }
        parents(&root, path, &mut directories)?;
    }
    let mut files = BTreeMap::new();
    for path in file_inputs
        .into_iter()
        .chain(std::iter::once(&manifest.host_context))
    {
        let bytes = match pending.get(path) {
            Some(bytes) => bytes.clone(),
            None => {
                let bytes = required(&root, path)?;
                bind(path, &bytes);
                bytes
            }
        };
        files.insert(path.to_owned(), bytes);
    }
    let external = selected
        .as_mut()
        .map(|s| std::mem::take(&mut s.external))
        .unwrap_or_default();
    if let Some(sources) = selected {
        let conflict = || {
            error(
                &manifest_path,
                "init inputs differ from retained canonical sources or root binding; edit retained sources deliberately and use generate (edit the output plan for locale changes)",
            )
        };
        if !accepts_override(
            sources.context.as_deref(),
            Some(&files[&manifest.host_context]),
        ) || !accepts_override(
            sources.locale.as_deref().map(str::as_bytes),
            Some(manifest.root().locale.as_bytes()),
        ) {
            return Err(conflict());
        }
        if let Some(bytes) = sources.methodology {
            let output = manifest.root();
            let raw = cat.method_path(output).and_then(|path| files.get(path));
            if !accepts_override(Some(&bytes), raw.map(Vec::as_slice)) {
                return Err(conflict());
            }
        }
    }
    for (path, bytes) in pending {
        changes.push(Change::new(root.join(path), None, bytes));
    }
    let (block, extras) = catalog::in_order(
        &manifest.outputs,
        (None, Vec::new()),
        |(mut block, mut extras), _, output| {
            let catalog::Composition {
                markdown: body,
                locale,
                ..
            } = cat.compose(output, &files)?;
            let bytes = if output.format == Format::RootGuide {
                managed_block(&manifest, &locale.root_frame, &body)
            } else {
                output.projection(&locale.projection_notice, &body)
            };
            output.collect_rendered(bytes, &mut block, &mut extras);
            Ok::<_, String>((block, extras))
        },
    )?;
    let roots = root_guides(&root, &block.unwrap())?;
    let alias = stage_roots(&mut changes, roots.guide, roots.new_alias);
    let outputs = transaction::map_rows(extras, |_, (output, after)| {
        let path = root.join(&output.path);
        let before = regular(&path)?;
        if let Some(existing) = &before {
            output.check_owned(&existing.bytes)?;
        }
        Ok::<_, String>(Change::new(path, before, after))
    })?;
    let changes = transaction::finish_changes(changes, outputs, new_manifest, || {
        Ok::<_, String>(Change::new(
            manifest_path,
            manifest_before,
            catalog::bytes(&manifest)?,
        ))
    })?;
    let (changes, mut bindings) =
        transaction::bind_inputs(&root, observed_inputs, BTreeMap::new(), changes, alias)?;
    bindings.external = external;
    let mut directories: Vec<_> = directories.into_iter().collect();
    directories.sort_by_key(|p| p.components().count());
    Ok((changes, directories, bindings))
}

#[cfg(not(verus_keep_ghost))]
struct RootGuides {
    guide: Change,
    new_alias: Option<Change>,
    old_span: Option<(usize, usize)>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fec6b773d3a98d2c3c15479c241788409abc08becd558338179b9f192b87cf0e Inspect the host files and literal symlink for valid_alias, guide_sources and consolidate_guides.
fn root_guides(root: &Path, block: &[u8]) -> Result<RootGuides, String> {
    let agents = root.join("AGENTS.md");
    let claude = root.join("CLAUDE.md");
    let alias = metadata(&agents)?.is_some_and(|m| m.file_type().is_symlink());
    let claude_before = regular(&claude)?;
    let agents_before = if alias {
        if !valid_alias(
            fs::read_link(&agents)
                .map_err(|e| error(&agents, e))?
                .as_os_str()
                == OsStr::new("CLAUDE.md"),
            claude_before.is_some(),
        ) {
            return Err(error(
                &agents,
                "only the relative alias AGENTS.md -> CLAUDE.md with a regular existing target is supported",
            ));
        }
        None
    } else {
        regular(&agents)?
    };
    let (donor, compare, from_agents) =
        guide_sources(claude_before.as_ref(), agents_before.as_ref());
    let donor_path = if from_agents { &agents } else { &claude };
    let projected = render(donor_path, donor.map_or(&[], |s| s.bytes.as_slice()), block)?;
    let other = compare
        .map(|s| render(&agents, &s.bytes, block))
        .transpose()?;
    let after = rule_selection::consolidate_guides(projected.bytes, other.as_ref().map(|p| p.bytes.as_slice())).map_err(|()| {
        format!(
            "{} and {}: conflicting host-owned content; deliberately consolidate preserved text in CLAUDE.md, then align AGENTS.md or remove the redundant regular AGENTS.md before retrying",
            agents.display(),
            claude.display()
        )
    })?;
    let mode = donor.map(|s| s.mode);
    Ok(RootGuides {
        guide: Change::regular(claude, claude_before, after, mode),
        new_alias: Change::alias(agents, agents_before, alias),
        old_span: projected.old_span,
    })
}

/// Retain exact selected UTF-8 bytes and publish the literal root guide and relative alias.
/// Repeated init refuses differing retained sources. The host must already exist.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c58b74e6a54aac04806df2b1aaef9b6f33b61954e41dc762e6cb8ca8d8efed5f Supply explicit methodology and context filesystem paths to initialization.
pub fn init(host: &Path, methodology: &Path, context: &Path) -> Result<Vec<PathBuf>, String> {
    init_with_defaults(host, Some(methodology), Some(context))
}

/// Initialize with independently optional source files. For a new host, omissions
/// select the embedded general core and empty context. For a registered host,
/// omissions retain validated canonical bytes; explicit conflicts still fail.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 432060312ca255e6d379fc6a23b159259ddfa100c22caa325f7d314f902c5c47 Forward optional external file paths through initialization.
pub fn init_with_defaults(
    host: &Path,
    methodology: Option<&Path>,
    context: Option<&Path>,
) -> Result<Vec<PathBuf>, String> {
    run_init(host, methodology, context, None, Fault::default())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 21e3d26acf75c91fe8f1b5b4d331c889f52815c01c5fb059df69b52e21ce2541 Read initial OS sources and start the locked filesystem transaction.
fn run_init(
    host: &Path,
    methodology: Option<&Path>,
    context: Option<&Path>,
    locale: Option<&OsStr>,
    fault: Fault,
) -> Result<Vec<PathBuf>, String> {
    transaction::run(host, fault, |root| {
        let mut selected = InitSources::read(methodology, context)?;
        selected.locale = locale
            .map(|l| l.to_str().ok_or("locale must be UTF-8").map(str::to_owned))
            .transpose()?;
        prepare(root, Some(selected))
    })
}

/// Validate registered sources and refresh the guide and alias while preserving host-owned bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary cac064bce65058fa65d0dc8574e88657cb4cec684285d3911024cc5346c09c40 Start generation for the supplied host path.
pub fn generate(host: &Path) -> Result<Vec<PathBuf>, String> {
    run_generate(host, Fault::default())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2618f4285e8a150b517b27d9644d18b494c750ecd593bf64be11f97b9bba85df Bind the filesystem transaction to prepare with no external overrides.
fn run_generate(host: &Path, fault: Fault) -> Result<Vec<PathBuf>, String> {
    transaction::run(host, fault, |root| prepare(root, None))
}

/// Bounded IO-failure injection available only in the dedicated test build.
#[cfg(feature = "test-support")]
#[cfg(not(verus_keep_ghost))]
pub mod test_support {
    /// Observe one isolated consumer operation on this thread.
    // verus-boundary d2839b25e9b28b5c1241d94c0a2078b234d8d5b6c61d7722dca0ed89977b9013 Expose the test-only thread-local repair observation to the independent tests.
    pub fn with_repair_observation<T>(operation: impl FnOnce() -> T) -> (T, bool) {
        super::publication_decision::observation::observe(operation)
    }

    // verus-boundary babf72e9c1a244c869e2460b163dc2a4478fcd0e71eeaca5785261ca49e230e1 Supply the fixture locale and command runner to the native CLI adapter.
    pub fn dispatch_in(
        args: &[std::ffi::OsString],
        locale: Option<&std::ffi::OsStr>,
        run: impl FnOnce(&mut std::process::Command) -> std::io::Result<std::process::Output>,
    ) -> super::CliOutput {
        super::dispatch_localized(args, locale, run)
    }

    // verus-boundary 0a74a6616839d33657813628d4a7e165cd81afdb164e5cdf8953edd529c794ad Deserialize embedded catalog fixtures for the publication tests.
    pub fn publish_catalog(catalog: &[u8], manifest: &[u8]) -> Result<String, String> {
        let catalog = super::catalog::parse(catalog)?;
        let manifest = super::catalog::parse(manifest)?;
        super::inherit::publish_catalog(&catalog, &manifest)
    }

    // verus-boundary 286b475f4c48147eab0ad71b6154fe1be07afcb291782b747f4b6896b6b55b10 Supply a test-only network reader for the selected rules.
    pub fn read_rules(
        root: &std::path::Path,
        fetch: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<String, String> {
        super::inherit::read(root, fetch)
    }

    // verus-boundary 82f10611294f4d8dc86ecac9ca5d64b97485caa59a5f54159642825087d99d7b Inject test-only feed bytes into the trace adapter.
    pub fn trace_rules(
        root: &std::path::Path,
        fetch: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<String, String> {
        super::inherit::trace(root, None, |_| fetch())
    }

    // verus-boundary 6c48dfd59232d9ca4fa0482d671c55509101ead62827a31a4a05231d98ea24ae Run the filesystem sync operation with a supplied test reader.
    pub fn sync_rules(
        root: &std::path::Path,
        fetch: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<Vec<std::path::PathBuf>, String> {
        super::inherit::sync(root, fetch)
    }

    use super::*;

    // verus-boundary 8611e76dff1a755a504bb9e9f495e2db73742785a0ec52dfcdd75616a2869f6c Pass injected publication failure points to native generation.
    pub fn generate_with_failure(
        host: &Path,
        after: usize,
        rollback: Option<usize>,
    ) -> Result<Vec<PathBuf>, String> {
        run_generate(
            host,
            Fault {
                after: Some(after),
                rollback,
                ..Fault::default()
            },
        )
    }

    // verus-boundary 3fced8ac9d7443f5f2930eeb9eab485852b863476d6a0e1dd6cc827ec742a2ba Pass injected failures and source paths to filesystem initialization.
    pub fn init_with_failure(
        host: &Path,
        method: &Path,
        context: &Path,
        after: usize,
        rollback: Option<usize>,
    ) -> Result<Vec<PathBuf>, String> {
        run_init(
            host,
            Some(method),
            Some(context),
            None,
            Fault {
                after: Some(after),
                rollback,
                ..Fault::default()
            },
        )
    }

    // verus-boundary 706f6b27712826b5c8499c03d018a7e1fbb18828a2ae3589ae4fa50e4198415d Bind a test callback at the requested filesystem checkpoint.
    pub fn init_with_checkpoint(
        host: &Path,
        method: &Path,
        context: &Path,
        hook: fn(&str),
    ) -> Result<Vec<PathBuf>, String> {
        run_init(
            host,
            Some(method),
            Some(context),
            None,
            Fault {
                checkpoint: Some(hook),
                ..Fault::default()
            },
        )
    }
}

verus! {
/// Only a successful command can publish data on stdout.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct CliOutput {
    pub exit_code: u8,
    pub stdout: String,
    pub stderr: String,
}

impl CliOutput {
    pub(crate) fn command(result: Result<String, String>) -> (out: Self)
        ensures match result {
            Ok(text) => out.exit_code == 0 && out.stdout == text && out.stderr@.len() == 0,
            Err(cause) => out.exit_code == 1 && out.stdout@.len() == 0 && out.stderr == cause,
        },
    {
        match result {
            Ok(text) => Self { exit_code: 0, stdout: text, stderr: String::new() },
            Err(cause) => Self { exit_code: 1, stdout: String::new(), stderr: cause },
        }
    }

    pub(crate) fn usage(message: String) -> (out: Self)
        ensures out.exit_code == 2 && out.stdout@.len() == 0 && out.stderr == message,
    { Self { exit_code: 2, stdout: String::new(), stderr: message } }
}
}

/// Accept OS paths without shell interpolation or UTF-8 conversion of arguments.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f2d2c302512c5e9a7578a27a858ea6c0ab34f3e174b4712f2af4b931fa5d5138 Read the OS locale and pass it to the command adapter.
pub fn dispatch(args: &[OsString]) -> CliOutput {
    dispatch_localized(
        args,
        std::env::var_os("CHRONO_INSTRUCTIONS_LOCALE").as_deref(),
        std::process::Command::output,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7edb23abd151154e8273633a41fbafb967f78d63f910ef9909b352bd04312691 Feed OS pairs to option_kind and Options, invoke the selected route or generation and render CliOutput messages.
fn dispatch_localized(
    args: &[OsString],
    locale: Option<&OsStr>,
    run: impl FnOnce(&mut std::process::Command) -> std::io::Result<std::process::Output>,
) -> CliOutput {
    let chinese = locale == Some(OsStr::new("zh-CN"));
    let failure = |code: &str, cause: String, guidance: &str| {
        if chinese {
            format!("{code}: {guidance}\n{cause}\n")
        } else {
            format!("{code}: {cause}\n")
        }
    };
    use CommandRoute as Cmd;
    let text = |i: usize| args.get(i).and_then(|v| v.to_str()).unwrap_or_default();
    let op = text(0);
    let command = route(args.len(), op, text(1), text(3), text(4));
    if let Cmd::Event = command {
        return CliOutput::command(github_event::command(op, std::io::stdin().lock()).map_err(
            |error| {
                failure(
                    "E_GITHUB_EVENT",
                    error,
                    match op {
                        "machine" => {
                            "无法取得公开机器名。请核对 ~/.chrono-harness/machine 的单行别名。"
                        }
                        "event-read" => {
                            "无法读取事件。请提供原始正文，签名事件请使用 --trust 和完整原对象。"
                        }
                        _ => "无法生成事件。请核对 JSON 字段、各项标识和公开机器名。",
                    },
                )
            },
        ));
    }
    let signed = match command {
        Cmd::Verify => Some(
            std::io::read_to_string(std::io::stdin())
                .map_err(|e| e.to_string())
                .and_then(|raw| {
                    let policy = fs::read_to_string(&args[2]).map_err(|e| e.to_string())?;
                    signed_event::verify(&raw, &policy).map_err(|e| e.to_string())
                }),
        ),
        Cmd::Sign => Some(
            std::io::read_to_string(std::io::stdin())
                .map_err(|e| e.to_string())
                .and_then(|raw| {
                    signed_event::sign_from_file(&raw, Path::new(&args[4]), Path::new(&args[2]))
                        .map_err(|e| e.to_string())
                }),
        ),
        _ => None,
    };
    if let Some(result) = signed {
        return CliOutput::command(result.map(|output| format!("{output}\n")).map_err(|error| failure(
                "E_GITHUB_EVENT",
                error,
                "签名或验签失败。请核对 GitHub 原对象、专用密钥和独立登记的公钥绑定。身份仍为未知。",
        )));
    }
    let download = |url: &str| inherit::download(url, run);
    let fetch = |reader| {
        let (_, filename) = inherit::endpoint(locale)?;
        inherit::fetch(filename, reader).map(|(_, bytes)| bytes)
    };
    let rule_result = match command {
        Cmd::Sync => {
            Some(inherit::sync(Path::new(&args[2]), || fetch(download)).map(|_| String::new()))
        }
        Cmd::Rules => Some(inherit::read(Path::new(&args[2]), || fetch(download))),
        Cmd::Publish => Some(inherit::publish("zh-CN")),
        Cmd::Localized => Some(
            args[2]
                .to_str()
                .ok_or_else(|| "invalid locale".to_owned())
                .and_then(inherit::publish),
        ),
        Cmd::Trace => Some(inherit::trace(Path::new(&args[2]), locale, download)),
        Cmd::Embedded => Some(inherit::trace_embedded(Path::new(&args[2]), locale)),
        _ => None,
    };
    if let Some(result) = rule_result {
        return CliOutput::command(result.map_err(|error| {
            failure(
                "E_RULES",
                error,
                match args[0].to_str() {
                    Some("publish-rules") => "导出失败。请核对内置目录和所选语言 en 或 zh-CN。",
                    Some("sync-rules") => {
                        "同步失败。请核对宿主、规则来源和受管块。有本地清单时请用 generate。"
                    }
                    _ => "读取失败。请核对宿主的规则选择、来源和语言 en 或 zh-CN。",
                },
            )
        }));
    }
    if let Cmd::Help = command {
        let help = if chinese {
            include_str!("../help.zh-CN.txt")
        } else {
            include_str!("../help.txt")
        };
        return CliOutput::command(Ok(help.into()));
    }
    if let Cmd::Version = command {
        return CliOutput::command(Ok(concat!(
            "chrono-instructions ",
            env!("CARGO_PKG_VERSION"),
            "\n"
        )
        .into()));
    }
    let usage = || {
        CliOutput::usage(
            if chinese {
                "E_USAGE: 请用 --help 核对命令和参数顺序。每个选项只能出现一次并须提供值。\n"
            } else {
                "E_USAGE: Check the command and option order with --help. Supply each option once with a value.\n"
            }
            .into(),
        )
    };
    let mut parts = args[1..].chunks_exact(2);
    let options = parts.try_fold(Options::empty(), |options, pair| {
        let key = option_kind(
            matches!(command, Cmd::Init),
            pair[0].to_str().unwrap_or_default(),
        );
        options.insert(key, pair[1].as_os_str(), pair[1].is_empty())
    });
    let result = match generation(command, options, !parts.remainder().is_empty()) {
        Generation::Init(host, method, context, locale) => run_init(
            Path::new(host),
            method.map(Path::new),
            context.map(Path::new),
            locale,
            Fault::default(),
        ),
        Generation::Generate(host) => generate(Path::new(host)),
        Generation::Usage => return usage(),
    };
    CliOutput::command(
        result
            .map(|paths| {
                if chinese {
                    format!("已完成。已更改 {} 个文件，未运行判官。\n", paths.len())
                } else {
                    format!(
                        "complete: {} file(s) changed; no judges executed\n",
                        paths.len()
                    )
                }
            })
            .map_err(|e| {
                failure(
                    "E_GENERATION",
                    e,
                    "生成失败。请核对输入、清单和下列路径。如有回滚冲突，先保全原件再重试。",
                )
            }),
    )
}
