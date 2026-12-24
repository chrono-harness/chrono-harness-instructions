//! Check the results emitted by the unfiltered libtest run.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{string::StringSliceAdditionalSpecFns, utf8::encode_utf8};
#[path = "../src/verified_bytes.rs"]
mod verified_bytes;

verus! {
pub fn has_line(lines: &[&[u8]], expected: &[u8]) -> (found: bool)
    ensures found == exists|j: int| 0 <= j < lines.len() && lines@[j]@ == expected@,
{
    let mut i = 0;
    while i < lines.len()
        invariant i <= lines.len(), forall|j: int| 0 <= j < i ==> lines@[j]@ != expected@,
        decreases lines.len() - i,
    {
        if verified_bytes::equal(lines[i], expected) { return true; }
        i += 1;
    }
    false
}

pub enum Coverage<'a> { Complete, Empty, InvalidName, Missing(&'a String) }

#[cfg(verus_keep_ghost)]
pub open spec fn passed(lines: &[&[u8]], name: String) -> bool {
    exists|j:int| 0 <= j < lines.len() && lines@[j]@ ==
        "test ".spec_bytes() + encode_utf8(name@) + " ... ok".spec_bytes()
}

#[cfg(verus_keep_ghost)]
pub open spec fn covered(lines: &[&[u8]], names: &[Option<String>], n: int) -> bool {
    0 <= n <= names.len() && forall|i:int| 0 <= i < n ==>
        (#[trigger] names@[i] matches Some(name) && passed(lines, name))
}

/// Required names are ordered, but the libtest transcript need not be.
/// Defer an invalid name until its turn so it cannot hide an earlier miss.
pub fn coverage<'a>(lines: &[&[u8]], names: &'a [Option<String>]) -> (out: Coverage<'a>)
    ensures match out {
        Coverage::Empty => names.len() == 0,
        Coverage::Complete => names.len() > 0 && covered(lines, names, names.len() as int),
        Coverage::InvalidName => exists|i:int| 0 <= i < names.len()
            && #[trigger] covered(lines, names, i) && names@[i] == None,
        Coverage::Missing(name) => exists|i:int| 0 <= i < names.len()
            && #[trigger] covered(lines, names, i) && names@[i] == Some(*name) && !passed(lines, *name),
    },
{
    if names.is_empty() { return Coverage::Empty; }
    let mut i = 0;
    while i < names.len()
        invariant names.len() > 0, covered(lines, names, i as int),
        decreases names.len() - i,
    {
        let Some(name) = &names[i] else { return Coverage::InvalidName; };
        let mut expected = Vec::new();
        expected.extend_from_slice("test ".as_bytes());
        expected.extend_from_slice(name.as_str().as_bytes());
        expected.extend_from_slice(" ... ok".as_bytes());
        assert(expected@ =~= "test ".spec_bytes() + encode_utf8(name@) + " ... ok".spec_bytes());
        if !has_line(lines, &expected) { return Coverage::Missing(name); }
        assert(passed(lines, *name));
        assert(covered(lines, names, i + 1));
        i += 1;
    }
    Coverage::Complete
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b6d0649360596040aaaf014ffb217ad02cacc74dce38c1eb9028e0429f18ad7d Read the transcript, split LF lines, decode OS arguments and report the first coverage error.
fn main() -> std::io::Result<()> {
    use std::io;
    let mut args = std::env::args_os().skip(1);
    let path = args
        .next()
        .ok_or_else(|| io::Error::other("expected libtest output path"))?;
    let bytes = std::fs::read(path)?;
    let lines: Vec<_> = bytes.split(|&b| b == b'\n').collect();
    let names: Vec<_> = args.map(|name| name.into_string().ok()).collect();
    match coverage(&lines, &names) {
        Coverage::Complete => Ok(()),
        Coverage::Empty => Err(io::Error::other("expected named consumers")),
        Coverage::InvalidName => Err(io::Error::other("non-UTF-8 test name")),
        Coverage::Missing(name) => Err(io::Error::other(format!(
            "E_VERUS_COVERAGE: missing passed test {name}"
        ))),
    }
}
