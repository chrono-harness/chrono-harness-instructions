//! Final event layout in the raw Markdown offsets reported by the top-level block parser.
#[cfg(verus_keep_ghost)]
use super::verified_bytes;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bytes;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

// Serde distinguishes an omitted field from a supplied (even invalid) alias.
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize, Default))]
#[cfg_attr(not(verus_keep_ghost), serde(untagged))]
pub(crate) enum Machine {
    Alias(String),
    #[cfg_attr(not(verus_keep_ghost), default)]
    #[cfg_attr(not(verus_keep_ghost), serde(skip))]
    Local,
}

verus! {

pub(crate) fn reported_machine<F: FnOnce() -> Result<String, String>>(
    input: Machine, local: F,
) -> (out: Result<String, String>)
    requires input is Local ==> local.requires(()),
    ensures match input {
        Machine::Alias(alias) => out == Ok::<String, String>(alias),
        Machine::Local => local.ensures((), out),
    },
{
    match input {
        Machine::Alias(alias) => Ok(alias),
        Machine::Local => local(),
    }
}

pub(crate) fn absolute_home<T>(home: Option<T>, absolute: bool) -> (out: Option<T>)
    ensures out == if absolute { home } else { None },
{
    if absolute { home } else { None }
}

/// The missing flag describes open only. A read or validation error is final.
pub(crate) fn configured_machine<A,T,E,R: FnOnce(A) -> Result<T,E>, H: FnOnce() -> Result<T,E>>(
    opened: Result<A,(bool,E)>, read: R, host: H,
) -> (out: Result<T,E>)
    requires
        forall|a:A| opened == Ok::<A,(bool,E)>(a) ==> read.requires((a,)),
        forall|e:E| opened == Err::<A,(bool,E)>((true,e)) ==> host.requires(()),
    ensures match opened {
        Ok(a) => read.ensures((a,), out),
        Err((missing,e)) => if missing { host.ensures((), out) } else { out == Err::<T,E>(e) },
    },
{
    match opened {
        Ok(file) => read(file),
        Err((true,_)) => host(),
        Err((false,error)) => Err(error),
    }
}

/// Remove at most one LF or CRLF. Further line breaks must reach valid_name.
pub(crate) fn alias_end(bytes: &[u8]) -> (end: usize)
    ensures end <= bytes.len(),
        end == if bytes.len() >= 2 && bytes@[bytes.len()-2] == 13 && bytes@[bytes.len()-1] == 10 {
            bytes.len()-2
        } else if bytes.len() > 0 && bytes@[bytes.len()-1] == 10 { bytes.len()-1 }
        else { bytes.len() as int },
{
    let n = bytes.len();
    if n == 0 || bytes[n-1] != 10 { return n; }
    if n >= 2 && bytes[n-2] == 13 { n-2 } else { n-1 }
}

pub(crate) enum HostRead { Failed, Truncated, Complete(usize) }

/// A failed call has no usable bytes. A successful call still needs a terminator.
pub(crate) fn host_read(status: i32, bytes: &[u8]) -> (out: HostRead)
    ensures match out {
        HostRead::Failed => status != 0,
        HostRead::Truncated => status == 0 &&
            forall|j:int| 0 <= j < bytes.len() ==> #[trigger] bytes@[j] != 0,
        HostRead::Complete(n) => status == 0 && n < bytes.len() && bytes@[n as int] == 0 &&
            forall|j:int| 0 <= j < n ==> #[trigger] bytes@[j] != 0,
    },
{
    if status != 0 { return HostRead::Failed; }
    for i in 0..bytes.len()
        invariant status == 0, forall|j:int| 0 <= j < i ==> #[trigger] bytes@[j] != 0,
    {
        if bytes[i] == 0 { return HostRead::Complete(i); }
    }
    HostRead::Truncated
}

/// Drop a single DNS root dot and reject an empty result before normalization.
pub(crate) fn host_end(bytes: &[u8]) -> (end: Option<usize>)
    ensures end == if bytes.len() == 0 || (bytes.len() == 1 && bytes@[0] == 46) {
        None
    } else if bytes@[bytes.len()-1] == 46 { Some((bytes.len()-1) as usize) }
    else { Some(bytes.len()) },
{
    let n = bytes.len();
    if n == 0 { return None; }
    if bytes[n-1] != 46 { return Some(n); }
    if n == 1 { None } else { Some(n-1) }
}
}

verus! {

pub(crate) fn round_trip(machine: &str, expected: Option<&str>, fields: bool) -> (ok: bool)
    ensures ok == (fields && machine@ == match expected { Some(s) => s@, None => "unknown"@ }),
{
    fields && machine == match expected { Some(s) => s, None => "unknown" }
}

pub enum FramedRead { Protected, Third, Fourth, Sixth }

pub fn frame_reader(protected: bool, third: bool, sixth: bool) -> (read: FramedRead)
    ensures
        (read is Protected) == protected,
        (read is Third) == (!protected && third),
        (read is Sixth) == (!protected && !third && sixth),
        (read is Fourth) == (!protected && !third && !sixth),
{
    if protected { FramedRead::Protected }
    else if third { FramedRead::Third }
    else if sixth { FramedRead::Sixth }
    else { FramedRead::Fourth }
}

/// The event may occupy the whole body or follow a blank line.
pub fn separated(prefix: &[u8]) -> (valid: bool)
    ensures valid == (prefix.len() == 0 || (prefix.len() >= 2
        && prefix@[prefix.len() - 2] == 10 && prefix@[prefix.len() - 1] == 10)),
{
    prefix.is_empty() || (prefix.len() >= 2
        && prefix[prefix.len() - 2] == 10u8 && prefix[prefix.len() - 1] == 10u8)
}

/// The final paragraph must have the expected starting byte and the complete visible text.
pub fn paragraph_matches(paragraph: Option<(usize, &[u8])>, start: usize, text: &[u8]) -> (valid: bool)
    ensures valid == match paragraph {
        Some((offset, bytes)) => offset == start && bytes@ == text@,
        None => false,
    },
{
    match paragraph {
        Some((offset, bytes)) => offset == start && verified_bytes::equal(bytes, text),
        None => false,
    }
}

/// A framed event has exactly one LF between the opening, the visible summary, and the closing.
pub fn visible_summary(paragraph: Option<(usize, &[u8])>, opening: usize, opening_len: usize,
    summary: &[u8], closing: usize) -> (valid: bool)
    ensures valid == match paragraph {
        Some((offset, bytes)) => offset == opening as int + opening_len as int + 1
            && bytes@ == summary@ && closing == offset as int + summary.len() as int + 1,
        None => false,
    },
{
    match paragraph {
        Some((offset, bytes)) => offset > opening && offset - opening - 1 == opening_len
            && verified_bytes::equal(bytes, summary) && closing > offset
            && closing - offset - 1 == summary.len(),
        None => false,
    }
}


#[derive(Clone, Copy)]
pub enum Marker {
    Opening(usize),
    Closing(usize),
    Legacy(usize),
}

pub(crate) const LEGACY_BEGIN: &'static str = "CHRONO_AGENT_BEGIN_082981f29eb429599bac65802d2f5465";
pub(crate) const LEGACY_END: &'static str = "CHRONO_AGENT_END_94f7082e08249c1b16af162e9625946a";

fn prefix(text: &[u8], marker: &[u8]) -> (found: bool)
    ensures found == (text.len() >= marker.len() &&
        text@.subrange(0, marker.len() as int) == marker@),
{
    text.len() >= marker.len() && verified_bytes::equal(&text[0..marker.len()], marker)
}

fn suffix(text: &[u8], marker: &[u8]) -> (found: bool)
    ensures found == (text.len() >= marker.len() &&
        text@.subrange(text.len() - marker.len(), text.len() as int) == marker@),
{
    text.len() >= marker.len() && verified_bytes::equal(&text[text.len() - marker.len()..text.len()], marker)
}

/// Only tokens at the document root can contribute evidence.
pub fn is_top_level(depth: usize) -> (top: bool)
    ensures top == (depth == 0),
{
    depth == 0
}

/// The tokenizer classifies the block. These byte prefixes identify candidate delimiters.
pub fn html_marker(start: usize, text: &[u8]) -> (marker: Option<Marker>)
    ensures ({
        let open = "<!-- chrono-agent:".spec_bytes();
        let close = "<!-- /chrono-agent:".spec_bytes();
        marker == if text.len() >= open.len() && text@.subrange(0, open.len() as int) == open {
            Some(Marker::Opening(start))
        } else if text.len() >= close.len() && text@.subrange(0, close.len() as int) == close {
            Some(Marker::Closing(start))
        } else { None }
    }),
{
    if prefix(text, "<!-- chrono-agent:".as_bytes()) {
        Some(Marker::Opening(start))
    } else if prefix(text, "<!-- /chrono-agent:".as_bytes()) {
        Some(Marker::Closing(start))
    } else {
        None
    }
}

pub(crate) fn legacy_marker(start: usize, row: &[u8]) -> (marker: Option<Marker>)
    ensures ({
        let open = LEGACY_BEGIN.spec_bytes();
        let close = LEGACY_END.spec_bytes();
        marker == if (row.len() >= open.len() && row@.subrange(0, open.len() as int) == open)
            || (row.len() >= close.len() &&
                row@.subrange(row.len() - close.len(), row.len() as int) == close)
        { Some(Marker::Legacy(start)) } else { None }
    }),
{
    if prefix(row, LEGACY_BEGIN.as_bytes()) || suffix(row, LEGACY_END.as_bytes()) {
        Some(Marker::Legacy(start))
    } else {
        None
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Block { Html, Paragraph, Other, End }

/// Classify a start at the depth before entering it. Nested blocks and ends
/// cannot replace the visible paragraph or contribute a marker.
pub(crate) fn observe<'a>(
    depth: &mut usize, paragraph: &mut Option<(usize, &'a [u8])>,
    block: Block, start: usize, text: &'a [u8],
) -> (action: Option<Block>)
    ensures
        match block {
            Block::End => if *old(depth) == 0 { action.is_none() && *final(depth) == 0 }
                else { action == Some(Block::Other) && *final(depth) == *old(depth) - 1 },
            _ => if *old(depth) == usize::MAX { action.is_none() && *final(depth) == usize::MAX }
                else { action == Some(if *old(depth) == 0 { block } else { Block::Other })
                    && *final(depth) == *old(depth) + 1 },
        },
        *final(paragraph) == if *old(depth) == 0 && block is Paragraph {
            Some((start, text))
        } else { *old(paragraph) },
{
    if let Block::End = block {
        if *depth == 0 { return None; }
        *depth -= 1;
        return Some(Block::Other);
    }
    if *depth == usize::MAX { return None; }
    let top = is_top_level(*depth);
    *depth += 1;
    if !top { return Some(Block::Other); }
    if let Block::Paragraph = block {
        *paragraph = Some((start, text));
    }
    Some(block)
}

pub(crate) fn record(markers: &mut Vec<Marker>, candidate: Option<Marker>)
    ensures final(markers)@ == match candidate {
        Some(marker) => old(markers)@.push(marker),
        None => old(markers)@,
    },
{
    if let Some(marker) = candidate { markers.push(marker); }
}

/// Frame errors take precedence over a missing separator.
pub(crate) fn finish_frame<T>(event: Result<T, String>, prefix: &[u8]) -> (out: Result<T, String>)
    ensures if event.is_err() || prefix.len() == 0 || (prefix.len() >= 2
        && prefix@[prefix.len()-2] == 10 && prefix@[prefix.len()-1] == 10) {
        out == event
    } else { out matches Err(e) && e@ == "unknown: missing blank separator"@ },
{
    if event.is_ok() && !separated(prefix) {
        Err("unknown: missing blank separator".to_string())
    } else { event }
}

/// Accept at most one terminator after CRLF normalization.
pub fn body_end(body: &[u8]) -> (end: Option<usize>)
    ensures end == if exists|i: int| 0 <= i < body.len() && body@[i] == 13 {
        None
    } else if body.len() > 0 && body@[body.len() - 1] == 10 {
        Some((body.len() - 1) as usize)
    } else {
        Some(body.len())
    },
{
    let mut i = 0;
    while i < body.len()
        invariant i <= body.len(), forall|j: int| 0 <= j < i ==> body@[j] != 13,
        decreases body.len() - i,
    {
        if body[i] == 13u8 {
            return None;
        }
        i += 1;
    }
    if i > 0 && body[i - 1] == 10u8 { Some(i - 1) } else { Some(i) }
}

pub enum Frame {
    Legacy(usize),
    Framed(usize, usize),
    MissingOrAmbiguous,
}

#[cfg(verus_keep_ghost)]
pub open spec fn final_frame(markers: Seq<Marker>) -> Frame {
    if markers.len() == 1 {
        match markers[0] {
            Marker::Legacy(start) => Frame::Legacy(start),
            _ => Frame::MissingOrAmbiguous,
        }
    } else if markers.len() == 2 {
        match (markers[0], markers[1]) {
            (Marker::Opening(start), Marker::Closing(end)) => Frame::Framed(start, end),
            _ => Frame::MissingOrAmbiguous,
        }
    } else {
        Frame::MissingOrAmbiguous
    }
}

/// Reduce the complete list of top-level event markers in Markdown order.
pub fn select_frame(markers: &[Marker]) -> (frame: Frame)
    ensures frame == final_frame(markers@),
{
    if markers.len() == 1 {
        if let Marker::Legacy(start) = markers[0] {
            return Frame::Legacy(start);
        }
    } else if markers.len() == 2 {
        if let (Marker::Opening(start), Marker::Closing(end)) = (markers[0], markers[1]) {
            return Frame::Framed(start, end);
        }
    }
    Frame::MissingOrAmbiguous
}

pub enum FrameLayout {
    Visible,
    MissingSummary,
    MissingClosing,
    HiddenOrMisplaced,
}

/// Preserve the first layout failure recorded from the raw line boundaries.
pub fn framed_layout(paragraph: Option<(usize, &[u8])>, opening: usize, closing: usize,
    lines: Option<(usize, Option<&[u8]>)>) -> (layout: FrameLayout)
    ensures layout == match lines {
        None => FrameLayout::MissingSummary,
        Some((_, None)) => FrameLayout::MissingClosing,
        Some((opening_len, Some(summary))) => match paragraph {
            Some((offset, bytes)) => if offset == opening as int + opening_len as int + 1
                && bytes@ == summary@ && closing == offset as int + summary.len() as int + 1
            { FrameLayout::Visible } else { FrameLayout::HiddenOrMisplaced },
            None => FrameLayout::HiddenOrMisplaced,
        },
    },
{
    match lines {
        None => FrameLayout::MissingSummary,
        Some((_, None)) => FrameLayout::MissingClosing,
        Some((opening_len, Some(summary))) => {
            if visible_summary(paragraph, opening, opening_len, summary, closing) {
                FrameLayout::Visible
            } else {
                FrameLayout::HiddenOrMisplaced
            }
        },
    }
}

/// Compare every field after parsing the bytes returned to the caller.
pub fn same_fields(left: &[&[u8]; 9], right: &[&[u8]; 9]) -> (same: bool)
    ensures same == (forall|i: int| 0 <= i < 9 ==> (#[trigger] left@[i])@ == right@[i]@),
{
    let mut i = 0;
    while i < 9
        invariant
            i <= 9,
            forall|j: int| 0 <= j < i ==> (#[trigger] left@[j])@ == right@[j]@,
        decreases 9 - i,
    {
        if !verified_bytes::equal(left[i], right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

}

#[cfg(not(verus_keep_ghost))]
use pulldown_cmark::{Event, Options, Parser, Tag};
#[cfg(not(verus_keep_ghost))]
use regex::Regex;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{io::Read, sync::LazyLock};

#[cfg(not(verus_keep_ghost))]
pub const PATTERN: &str = include_str!("../../../assets/instructions/github-event-v6.regex");
#[cfg(not(verus_keep_ghost))]
const V4_PATTERN: &str = include_str!("../../../assets/instructions/github-event-v4.regex");
#[cfg(not(verus_keep_ghost))]
const V3_PATTERN: &str = include_str!("../../../assets/instructions/github-event-v3.regex");
#[cfg(not(verus_keep_ghost))]
pub(crate) const LEGACY_PATTERN: &str =
    include_str!("../../../assets/instructions/github-event-v2.regex");
#[cfg(not(verus_keep_ghost))]
static LEGACY_LINE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(LEGACY_PATTERN.trim_end()).unwrap());
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8bfcaf67b24ad5ae5eff157241800f0fe84b26f7670ac3f691b6b15d7521a9a5 Compile the registered regular expression using regex.
fn frame_expression(pattern: &str) -> Regex {
    // Rust regex has no backreferences. Compare the captured closing ID in identity().
    Regex::new(&pattern.trim_end().replace(r"\1", "([0-9a-f-]+)")).unwrap()
}
#[cfg(not(verus_keep_ghost))]
static FRAME: LazyLock<Regex> = LazyLock::new(|| frame_expression(PATTERN));
#[cfg(not(verus_keep_ghost))]
static V4_FRAME: LazyLock<Regex> = LazyLock::new(|| frame_expression(V4_PATTERN));
#[cfg(not(verus_keep_ghost))]
static V3_FRAME: LazyLock<Regex> = LazyLock::new(|| frame_expression(V3_PATTERN));

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7a6cdb97d4615da7f7700f56a705a5029c8a8b54672dcbc98a0f5b3828e9bf70 Supply Serde's owned default for an absent model.
fn unknown_model() -> String {
    "unknown".into()
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct AgentEvent {
    pub agent: String,
    pub session: String,
    #[serde(default = "unknown_model")]
    pub model: String,
    pub parent: String,
    pub task: String,
    pub event: String,
    pub action: String,
    pub state: String,
    pub target: String,
}

#[cfg(not(verus_keep_ghost))]
impl AgentEvent {
    // verus-boundary 998b93c01d9d73255b9663be08465f664afd16f9fcd01202beba39299188c913 Expose the nine borrowed UTF-8 fields in capture order.
    fn field_bytes(&self) -> [&[u8]; 9] {
        [
            &self.agent,
            &self.session,
            &self.parent,
            &self.task,
            &self.event,
            &self.action,
            &self.state,
            &self.target,
            &self.model,
        ]
        .map(|field| field.as_bytes())
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize, Serialize, PartialEq)]
#[serde(try_from = "origin_machine::Input")]
pub struct ReportedEvent {
    #[serde(flatten)]
    pub fields: AgentEvent,
    pub machine: String,
}

#[cfg(not(verus_keep_ghost))]
mod origin_machine {
    use super::{AgentEvent, Machine, ReportedEvent};
    use serde::Deserialize;
    use sha2::{Digest, Sha256};

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(super) struct Input {
        #[serde(flatten)]
        fields: AgentEvent,
        #[serde(default)]
        machine: Machine,
    }

    impl Input {
        // verus-boundary b793f9370d62a00d65bc5dca69e613314a2d347cceb3402bfc0841ffd1c02279 Pass the deserialized source to reported_machine and keep the event fields.
        fn resolve(
            self,
            local: impl FnOnce() -> Result<String, String>,
        ) -> Result<ReportedEvent, String> {
            let machine = super::reported_machine(self.machine, local)?;
            Ok(ReportedEvent {
                fields: self.fields,
                machine,
            })
        }
    }

    impl TryFrom<Input> for ReportedEvent {
        type Error = String;

        // verus-boundary 72353df6f0cccce7c8ecd8ee0764ce68096f613292f0c576db52126766c534e9 Bind Serde TryFrom to the local machine reader.
        fn try_from(input: Input) -> Result<Self, String> {
            input.resolve(local)
        }
    }

    // The order is part of the hostname/v1 mapping. Four independent 9-bit indices.
    pub const WORDS: [&str; 512] = [
        "acorn", "air", "alder", "almond", "alpine", "amber", "anchor", "angle", "apex", "apple",
        "april", "apron", "aqua", "arch", "arctic", "arena", "armor", "arrow", "art", "ash",
        "atlas", "atom", "attic", "auburn", "aura", "autumn", "avenue", "axis", "azure", "badge",
        "baker", "balance", "ballet", "balm", "bamboo", "band", "bank", "bark", "barley", "barn",
        "base", "basil", "basin", "basket", "bay", "beach", "beam", "bean", "beech", "bell",
        "bench", "berry", "birch", "blade", "blank", "blaze", "block", "bloom", "blue", "board",
        "boat", "bold", "bolt", "bone", "book", "boot", "bowl", "braid", "branch", "brass",
        "brave", "bread", "breeze", "brick", "bridge", "bright", "bronze", "brook", "brown",
        "brush", "bubble", "bud", "cabin", "cable", "cactus", "cafe", "cake", "calm", "candle",
        "candy", "canoe", "canvas", "canyon", "cape", "car", "card", "cargo", "carpet", "cart",
        "cash", "cave", "cedar", "cellar", "cello", "chai", "chalk", "charm", "cherry", "chest",
        "chill", "chip", "cider", "circle", "citrus", "clay", "clear", "cliff", "clock", "cloud",
        "clover", "coast", "coat", "cobalt", "cocoa", "code", "coffee", "coin", "cold", "comet",
        "compass", "copper", "coral", "corn", "cotton", "cove", "cozy", "craft", "crane", "cream",
        "creek", "crest", "crisp", "crown", "crystal", "cube", "cup", "curve", "cyan", "cycle",
        "daisy", "dance", "dark", "dawn", "day", "deck", "deep", "delta", "desert", "dew",
        "diamond", "disk", "dock", "door", "dot", "dragon", "dream", "drift", "drop", "drum",
        "dune", "dusk", "dust", "earth", "east", "easy", "echo", "edge", "elder", "elm", "ember",
        "emerald", "energy", "engine", "evening", "fabric", "fair", "fall", "farm", "feather",
        "fence", "fern", "ferry", "field", "fig", "fire", "firefly", "flag", "flame", "flash",
        "flint", "float", "floor", "flower", "flute", "flux", "focus", "fog", "forest", "fork",
        "fountain", "frame", "fresh", "frost", "fruit", "fuel", "gallery", "garden", "gate",
        "gear", "gem", "giant", "gift", "glass", "globe", "glow", "gold", "grace", "grain",
        "grand", "grape", "grass", "gravel", "gray", "green", "grove", "gust", "halo", "hammer",
        "harbor", "harvest", "haven", "hazel", "heart", "heath", "hedge", "herb", "high", "hill",
        "hollow", "home", "honey", "hope", "horizon", "hour", "house", "ice", "image", "indigo",
        "ink", "inlet", "iris", "iron", "island", "ivory", "jade", "jar", "jasmine", "jazz", "jet",
        "jewel", "juice", "july", "june", "jungle", "kettle", "key", "kiln", "kite", "kiwi",
        "lace", "lagoon", "lake", "lamp", "land", "lane", "larch", "laser", "lava", "leaf",
        "lemon", "lens", "level", "light", "lilac", "lily", "lime", "linen", "link", "lock",
        "loft", "log", "lotus", "luck", "lunar", "lyric", "magic", "mango", "maple", "marble",
        "march", "mast", "maze", "meadow", "melody", "melon", "mesa", "metal", "mint", "mirror",
        "mist", "moon", "morning", "moss", "mount", "mural", "music", "name", "navy", "needle",
        "neon", "nest", "night", "noble", "north", "note", "nut", "oak", "oasis", "oat", "ocean",
        "office", "olive", "onion", "onyx", "opal", "open", "orange", "orbit", "orchard", "orchid",
        "oval", "palm", "paper", "park", "pastel", "path", "peach", "peak", "pearl", "pebble",
        "petal", "piano", "pine", "pink", "pipe", "pixel", "pizza", "plain", "plane", "plate",
        "plum", "polar", "pond", "pool", "popcorn", "poppy", "port", "prism", "pulse", "purple",
        "puzzle", "quartz", "queen", "quiet", "quilt", "radar", "radio", "rail", "rain", "rainbow",
        "raven", "red", "reed", "reef", "rice", "ridge", "ring", "ripple", "river", "road",
        "robin", "rock", "root", "rope", "rose", "round", "royal", "ruby", "sail", "salt", "sand",
        "satin", "scene", "score", "sea", "seal", "seed", "shade", "shadow", "shell", "shore",
        "silver", "simple", "sky", "slate", "slope", "small", "smile", "smoke", "smooth", "snow",
        "soft", "solar", "solid", "song", "sound", "south", "space", "spark", "spice", "spring",
        "square", "star", "steam", "steel", "stone", "storm", "straw", "stream", "sugar", "summer",
        "summit", "sun", "sunny", "surf", "sweet", "swift", "swing", "table", "tall", "tango",
        "tea", "teal", "terra", "thorn", "thunder", "tide", "tiger", "tile", "timber", "tiny",
        "toast", "top", "tower", "town", "trail", "train", "travel", "tree", "tulip", "tune",
        "twin", "union", "urban", "valley", "velvet", "view", "violet", "vista", "warm", "water",
        "wave", "west", "wheat", "wheel", "white", "wide", "wild", "wind", "window", "wine",
        "wing", "winter", "wood", "yard", "yarn", "yellow", "young", "zero", "zinc", "zone",
        "zoom",
    ];

    const CONFIG: &str = ".chrono-harness/machine";
    const HINT: &str = "set a public alias in ~/.chrono-harness/machine";

    // verus-boundary 8493cd62f1262182faf4e0fb6dfd96b8b7e4a183b0f46298aa5146abc565b4e0 Use regex for address detection and valid_name for hostname-independent syntax.
    pub(crate) fn public_name(name: &str) -> Result<(), String> {
        use std::sync::LazyLock;
        static ADDRESS: LazyLock<regex::Regex> =
            LazyLock::new(|| regex::Regex::new(r"[0-9]+(?:[._-][0-9]+){3}").unwrap());
        if !crate::event_identity::valid_name(name.as_bytes(), ADDRESS.is_match(name)) {
            return Err(format!("invalid machine name or network address; {HINT}"));
        }
        Ok(())
    }

    // verus-boundary 2ae4043dc05cf8bd5846509d8bfc035ffe0ec51b233e7630377c029e92f94d44 Feed the observed status and bounded buffer to host_read and copy its accepted prefix.
    pub fn hostname(read: impl FnOnce(&mut [u8]) -> i32) -> Result<Vec<u8>, String> {
        use super::HostRead;
        let mut bytes = [0u8; 256];
        match super::host_read(read(&mut bytes), &bytes) {
            HostRead::Failed => Err(format!("cannot read hostname; {HINT}")),
            HostRead::Truncated => Err(format!("hostname too long; {HINT}")),
            HostRead::Complete(n) => Ok(bytes[..n].to_vec()),
        }
    }

    // verus-boundary 942890f3cb7ab0a6c151e742f693d65c27154b1778b16125b6725e7de426be86 Supply OS path and open observations, bounded text and hostname bytes to the machine decisions and render the public words.
    pub fn resolve(
        home: Option<&std::path::Path>,
        open: impl FnOnce(&std::path::Path) -> std::io::Result<std::fs::File>,
        read_host: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<String, String> {
        use std::io::Read;
        let home = super::absolute_home(home, home.is_some_and(|dir| dir.is_absolute()))
            .ok_or_else(|| format!("cannot locate home directory; {HINT}"))?;
        let opened = open(&home.join(CONFIG)).map_err(|e| {
            (
                e.kind() == std::io::ErrorKind::NotFound,
                format!("cannot open machine configuration: {}; {HINT}", e.kind()),
            )
        });
        super::configured_machine(
            opened,
            |file| {
                let mut text = String::new();
                // Read one byte past the maximum length including CRLF.
                file.take(103)
                    .read_to_string(&mut text)
                    .map_err(|_| format!("cannot read machine configuration; {HINT}"))?;
                text.truncate(super::alias_end(text.as_bytes()));
                public_name(&text)?;
                Ok(text)
            },
            || {
                let mut host = read_host()?;
                let end =
                    super::host_end(&host).ok_or_else(|| format!("empty hostname; {HINT}"))?;
                host.truncate(end);
                host.make_ascii_lowercase();
                let digest = Sha256::new()
                    .chain_update(b"chrono-instructions/github-event/hostname/v1\0")
                    .chain_update(host)
                    .finalize();
                let bits = u64::from_be_bytes(digest[..8].try_into().unwrap());
                Ok([55, 46, 37, 28]
                    .map(|shift| WORDS[((bits >> shift) & 511u64) as usize])
                    .join("-"))
            },
        )
    }

    // verus-boundary 39b55f612d82b96320ea6831a19102cfb47218472e2146b9d4b355910ac99b3a Bind the system home, configuration opener and bounded libc reader to resolve.
    pub(super) fn local() -> Result<String, String> {
        resolve(
            std::env::home_dir().as_deref(),
            |path| std::fs::File::open(path),
            || {
                // SAFETY: gethostname can fill at most the supplied writable slice.
                hostname(|bytes| unsafe {
                    libc::gethostname(bytes.as_mut_ptr().cast(), bytes.len())
                })
            },
        )
    }

    #[cfg(feature = "test-support")]
    // verus-boundary e5f186630dbc83bd029f288731c8373a5c6168cd2a2a37360634151a4c480ec0 Inject a test-only host reader into the ordinary JSON formatting path.
    pub fn format_with_machine_source(
        input: &str,
        home: &std::path::Path,
        read_host: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<String, String> {
        let input: Input = serde_json::from_str(input).map_err(|e| e.to_string())?;
        super::format(
            &input.resolve(|| resolve(Some(home), |path| std::fs::File::open(path), read_host))?,
        )
    }
}

#[cfg(all(not(verus_keep_ghost), feature = "test-support"))]
pub use origin_machine::{WORDS, format_with_machine_source, hostname, resolve as resolve_machine};

#[cfg(not(verus_keep_ghost))]
pub(crate) use origin_machine::public_name;

#[cfg(not(verus_keep_ghost))]
impl ReportedEvent {
    // verus-boundary 4207f15c182119d775aa4978e467d1edeb9f3b2f794367ab0e592b9f24c7fb7b Allocate owned fields from the result of read_fields.
    fn from_capture(version: Version, capture: Option<CapturedFields<'_>>) -> Result<Self, String> {
        let CapturedFields {
            fields: [agent, session, parent, task, event, action, state, target],
            model,
            machine,
            ..
        } = read_fields(version, capture)?;
        Ok(Self {
            machine: machine.into(),
            fields: AgentEvent {
                agent: agent.into(),
                session: session.into(),
                model: model.into(),
                parent: parent.into(),
                task: task.into(),
                event: event.into(),
                action: action.into(),
                state: state.into(),
                target: target.into(),
            },
        })
    }

    // verus-boundary 5b345ba56c080a3eaa534ab44e22c613c00ad3ac1067424b885d9118d1004be4 Extract version-specific regex groups for frame_reader and read_fields.
    fn framed(frame: &str) -> Result<Self, String> {
        let reader = frame_reader(
            frame.starts_with("<!-- chrono-agent:v5 "),
            crate::event_identity::uses_v3_frame(frame.as_bytes()),
            frame.starts_with("<!-- chrono-agent:v6 "),
        );
        if let FramedRead::Protected = reader {
            return Err("signed v5: pass the original GitHub API object to event-read --trust BINDINGS.json".into());
        }
        if let FramedRead::Third = reader {
            Self::from_capture(
                Version::V3,
                V3_FRAME.captures(frame).map(|captures| {
                    let [
                        event,
                        session,
                        parent,
                        task,
                        agent,
                        action,
                        state,
                        target,
                        closing,
                    ] = captures.extract().1;
                    CapturedFields {
                        fields: [agent, session, parent, task, event, action, state, target],
                        model: "unknown",
                        machine: "unknown",
                        closing: Some(closing),
                    }
                }),
            )
        } else {
            let (version, pattern) = if let FramedRead::Sixth = reader {
                (Version::V6, &*FRAME)
            } else {
                (Version::V4, &*V4_FRAME)
            };
            Self::from_capture(
                version,
                pattern.captures(frame).map(|captures| {
                    // v6 appends machine after the nine shared capture groups.
                    let [
                        event,
                        parent,
                        task,
                        agent,
                        session,
                        model,
                        action,
                        state,
                        target,
                    ] = std::array::from_fn(|i| captures.get(i + 1).unwrap().as_str());
                    let machine = match version {
                        Version::V6 => captures.get(10).unwrap().as_str(),
                        _ => "unknown",
                    };
                    CapturedFields {
                        fields: [agent, session, parent, task, event, action, state, target],
                        model,
                        machine,
                        closing: Some(captures.get(captures.len() - 1).unwrap().as_str()),
                    }
                }),
            )
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use crate::event_identity::{CapturedFields, Version, read_fields};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4ca08df4ae68593fc6743849fa3a091186c0f6c13f085a17d129f00b5f65159c Feed Markdown offsets and rows to observe, record, select_frame, framed_layout and finish_frame.
pub fn parse(body: &str) -> Result<ReportedEvent, String> {
    let normalized = body.replace("\r\n", "\n");
    let end = body_end(normalized.as_bytes()).ok_or("unknown: bare carriage return")?;
    let body = &normalized[..end];
    let opts = Options::ENABLE_TABLES
        | Options::ENABLE_STRIKETHROUGH
        | Options::ENABLE_TASKLISTS
        | Options::ENABLE_GFM
        | Options::ENABLE_FOOTNOTES;
    let mut depth = 0;
    let mut markers = Vec::new();
    let mut last_paragraph = None;
    for (token, range) in Parser::new_ext(body, opts).into_offset_iter() {
        let block = match token {
            Event::Start(Tag::HtmlBlock) => Block::Html,
            Event::Start(Tag::Paragraph) => Block::Paragraph,
            Event::Start(_) => Block::Other,
            Event::End(_) => Block::End,
            _ => continue,
        };
        let start = range.start;
        let text = match block {
            Block::Html | Block::Paragraph => body[range].trim_end_matches('\n'),
            _ => "",
        };
        match observe(
            &mut depth,
            &mut last_paragraph,
            block,
            start,
            text.as_bytes(),
        ) {
            Some(Block::Html) => record(&mut markers, html_marker(start, text.as_bytes())),
            Some(Block::Paragraph) => {
                for row in text.lines() {
                    record(&mut markers, legacy_marker(start, row.as_bytes()));
                }
            }
            Some(_) => (),
            None => return Err("unknown: expected one final top-level event".into()),
        }
    }
    let (offset, event) = match select_frame(&markers) {
        Frame::Legacy(start)
            if paragraph_matches(last_paragraph, start, body[start..].as_bytes()) =>
        {
            let capture = LEGACY_LINE
                .captures(&body[start..])
                .map(|captures| CapturedFields {
                    fields: captures.extract().1,
                    model: "unknown",
                    machine: "unknown",
                    closing: None,
                });
            (start, ReportedEvent::from_capture(Version::V2, capture))
        }
        Frame::Framed(start, end) => {
            let frame = &body[start..];
            let lines = frame.split_once('\n').map(|(opening, rest)| {
                (
                    opening.len(),
                    rest.split_once('\n').map(|(summary, _)| summary.as_bytes()),
                )
            });
            match framed_layout(last_paragraph, start, end, lines) {
                FrameLayout::Visible => (),
                FrameLayout::MissingSummary => return Err("unknown: missing event summary".into()),
                FrameLayout::MissingClosing => return Err("unknown: missing closing marker".into()),
                FrameLayout::HiddenOrMisplaced => {
                    return Err("unknown: expected a top-level visible event summary".into());
                }
            }
            (start, ReportedEvent::framed(frame))
        }
        _ => return Err("unknown: expected one final top-level event".into()),
    };
    finish_frame(event, &body.as_bytes()[..offset])
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6d5e7cd83ba897836865b04537df1703000b4ffb9fc1b85ac606b4d500db1a5d Validate the OS alias through public_name and serialize the v6 frame.
pub fn format(event: &ReportedEvent) -> Result<String, String> {
    public_name(&event.machine)?;
    format_frame(&event.fields, Some(&event.machine))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c7a040a5958cfc7dd0d14c8b26a4e4bb669687a8e3d037df0fe16195b9145324 Interpolate Markdown and apply round_trip to the parsed machine and fields.
pub(crate) fn format_frame(event: &AgentEvent, machine: Option<&str>) -> Result<String, String> {
    let (version, suffix) = match machine {
        Some(name) => ("v6", format!(" · **machine** `{name}`")),
        None => ("v4", String::new()),
    };
    let frame = format!(
        "<!-- chrono-agent:{version} event={id} parent={} task={} -->\n**Agent** `{}` · **session** `{}` · **model** `{}` · **action** `{}` · **state** `{}` · **target** `{}`{suffix}\n<!-- /chrono-agent:{version} event={id} -->",
        event.parent,
        event.task,
        event.agent,
        event.session,
        event.model,
        event.action,
        event.state,
        event.target,
        id = event.event
    );
    let parsed = parse(&frame)?;
    if !round_trip(
        &parsed.machine,
        machine,
        same_fields(&parsed.fields.field_bytes(), &event.field_bytes()),
    ) {
        return Err("invalid event fields".into());
    }
    Ok(frame)
}

verus! {

/// Do not render a partial event. Preserve either the decoder's first error
/// or the exact result of rendering its value.
pub(crate) fn render_event<T, E, F: FnOnce(T) -> Result<String,E>>(
    decoded: Result<T,E>, render: F,
) -> (out: Result<String,E>)
    requires forall|v:T| decoded == Ok::<T,E>(v) ==> render.requires((v,)),
    ensures match decoded {
        Err(e) => out == Err::<String,E>(e),
        Ok(v) => render.ensures((v,), out),
    },
{
    match decoded {
        Err(e) => Err(e),
        Ok(value) => render(value),
    }
}

/// The CLI admits four ordinary operations. Only conversions read stdin.
pub(crate) fn ordinary<M: FnOnce() -> Result<String,String>, I: FnOnce() -> Result<String,String>,
    R: FnOnce(String) -> Result<String,String>, F: FnOnce(String) -> Result<String,String>>(
    op: &str, pattern: &str, machine: M, input: I, read: R, write: F,
) -> (out: Result<String,String>)
    requires
        op@ == "machine"@ ==> machine.requires(()),
        op@ != "machine"@ && op@ != "event-regex"@ ==> input.requires(()),
        forall|s:String| op@ == "event-read"@ ==> read.requires((s,)),
        forall|s:String| op@ != "machine"@ && op@ != "event-regex"@
            && op@ != "event-read"@ ==> write.requires((s,)),
    ensures if op@ == "machine"@ { machine.ensures((), out) }
        else if op@ == "event-regex"@ { out matches Ok(p) && p@ == pattern@ }
        else { exists|result: Result<String,String>| #[trigger] input.ensures((), result)
            && match result {
                Err(e) => out == Err::<String,String>(e),
                Ok(text) => if op@ == "event-read"@ { read.ensures((text,), out) }
                    else { write.ensures((text,), out) },
            }
        },
{
    proof { reveal_strlit("machine"); reveal_strlit("event-regex"); reveal_strlit("event-read"); }
    if op == "machine" { return machine(); }
    if op == "event-regex" { return Ok(pattern.to_string()); }
    let result = input();
    assert(input.ensures((), result));
    match result {
        Err(e) => Err(e),
        Ok(text) => if op == "event-read" { read(text) } else { write(text) },
    }
}

}

#[cfg(not(verus_keep_ghost))]
mod ordinary_io {
    use super::*;

    // verus-boundary 3bb2afedff0b60b19a4efcf49dc417e4f2a6d2449e38f56f5c6256c842f2ba4f Supply UTF-8 input, Markdown and JSON codecs to ordinary and render_event.
    pub fn run(
        op: &str,
        mut input: impl Read,
        machine: impl FnOnce() -> Result<String, String>,
        encode: impl FnOnce(&ReportedEvent) -> Result<String, String>,
    ) -> Result<String, String> {
        let line = |text: String| format!("{text}\n");
        ordinary(
            op,
            PATTERN,
            || machine().map(line),
            || {
                let mut text = String::new();
                input.read_to_string(&mut text).map_err(|e| e.to_string())?;
                Ok(text)
            },
            |text| render_event(parse(&text), |event| encode(&event)).map(line),
            |text| {
                let decoded = serde_json::from_str(&text).map_err(|e| e.to_string());
                render_event(decoded, |event| format(&event)).map(line)
            },
        )
    }
}

#[cfg(all(not(verus_keep_ghost), feature = "test-support"))]
pub use ordinary_io::run as command_with;

#[cfg(not(verus_keep_ghost))]
// verus-boundary bf1240169b83b12c63ef4ad46c328a033b387d5268e5d550db633d5ccdcdab21 Bind the local machine and JSON encoder to the ordinary command.
pub(crate) fn command(op: &str, input: impl Read) -> Result<String, String> {
    ordinary_io::run(op, input, origin_machine::local, |event| {
        serde_json::to_string(event).map_err(|e| e.to_string())
    })
}
