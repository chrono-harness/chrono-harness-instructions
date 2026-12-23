//! Digest comparison is shared by input admission and publication recovery.
#[cfg(not(verus_keep_ghost))]
use crate::verified_bytes;
#[cfg(verus_keep_ghost)]
#[path = "verified_bytes.rs"]
mod verified_bytes;
#[cfg(verus_keep_ghost)]
use super::{Repair, repair};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

verus! {
pub(crate) enum ReadObject { File, Link, Directory, Reject }

pub(crate) fn read_object(file: bool, links: u64, symlink: bool, directory: bool) -> (op: ReadObject)
    ensures
        (op is File) == (file && links == 1),
        (op is Link) == (!(file && links == 1) && symlink),
        (op is Directory) == (!(file && links == 1) && !symlink && directory),
        (op is Reject) == (!(file && links == 1) && !symlink && !directory),
{
    if file && links == 1 { ReadObject::File }
    else if symlink { ReadObject::Link }
    else if directory { ReadObject::Directory }
    else { ReadObject::Reject }
}

pub(crate) type Stamp = (u64, i64, i64, i64, i64, u32, u64);

/// Directory timestamps can change when we install a child. Their identity
/// must still match. A changed identity takes precedence over a later stat.
pub(crate) fn stable_read<E, F: FnOnce() -> Result<Stamp, E>>(
    before: &str, after: &str, initial: Stamp, directory: bool, restat: F,
) -> (out: Result<bool, E>)
    requires restat.requires(()),
    ensures if encode_utf8(before@) != encode_utf8(after@) { out == Ok(false) }
        else if directory { out == Ok(true) }
        else { exists|result: Result<Stamp, E>| #[trigger] restat.ensures((), result)
            && out == match result {
                Err(e) => Err(e),
                Ok(last) => Ok(initial == last),
            } },
{
    if !verified_bytes::equal(before.as_bytes(), after.as_bytes()) { return Ok(false); }
    if directory { return Ok(true); }
    let result = restat();
    assert(restat.ensures((), result));
    let last = result?;
    Ok(initial.0 == last.0 && initial.1 == last.1 && initial.2 == last.2
        && initial.3 == last.3 && initial.4 == last.4 && initial.5 == last.5
        && initial.6 == last.6)
}

pub(crate) fn retained_mode(raw: u32) -> (bits: u32)
    ensures bits == raw & 0o777u32,
{ raw & 0o777 }

pub(crate) fn regular_input(file: bool, links: u64) -> (out: Result<(), &'static str>)
    ensures out == if !file { Err("expected a regular file (aliases are not supported here)") }
        else if links != 1 { Err("hard-linked retained files/outputs are unsupported") }
        else { Ok(()) },
{
    if !file { return Err("expected a regular file (aliases are not supported here)"); }
    if links != 1 { return Err("hard-linked retained files/outputs are unsupported"); }
    Ok(())
}

pub(crate) fn unchanged_content(before: Option<&[u8]>, after: Option<&[u8]>) -> (same: bool)
    ensures same == match (before, after) {
        (Some(a), Some(b)) => a@ == b@,
        _ => false,
    },
{
    match (before, after) {
        (Some(a), Some(b)) => verified_bytes::equal(a, b),
        _ => false,
    }
}

pub(crate) fn reserve(left: u64, old: u64, new: u64) -> (out: Option<u64>)
    ensures match out {
        Some(rest) => rest + old + new == left,
        None => old + new > left,
    },
{
    if old > left || new > left - old { None } else { Some(left - old - new) }
}

pub(crate) fn install_mode(original: bool, unchanged: bool, staged: bool) -> (replace: Option<bool>)
    ensures replace == if unchanged && staged { Some(original) } else { None },
{
    if !unchanged || !staged { None } else { Some(original) }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Eq))]
pub(crate) struct Object {
    pub identity: String,
    pub bytes: Option<[u8; 32]>,
    pub mode: u32,
}

pub(crate) open spec fn object_matches(a: Option<&Object>, b: Option<&Object>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => encode_utf8(x.identity@) == encode_utf8(y.identity@)
            && x.mode == y.mode && match (x.bytes, y.bytes) {
                (Some(left), Some(right)) => left@ == right@,
                (None, None) => true,
                _ => false,
            },
        (None, None) => true,
        _ => false,
    }
}

pub(crate) open spec fn observed(o: &Option<Object>) -> Option<&Object> {
    match o { Some(x) => Some(x), None => None }
}

pub(crate) fn matches_object(current: Option<&Object>, expected: Option<&Object>) -> (same: bool)
    ensures same == object_matches(current, expected),
{
    match (current, expected) {
        (Some(a), Some(b)) => same_observation(
            (a.identity.as_str().as_bytes(), a.mode, a.bytes.as_ref()),
            (b.identity.as_str().as_bytes(), b.mode, b.bytes.as_ref()),
        ),
        (None, None) => true,
        _ => false,
    }
}

/// Check the destination before asking for a staged object. Preserve read
/// errors and never select replacement for a previously absent destination.
pub(crate) fn installation<E, F: FnOnce() -> Result<Option<Object>, E>>(
    current: Result<Option<Object>, E>, before: Option<&Object>, next: &Object, staged: F,
) -> (out: Result<Option<bool>, E>)
    requires staged.requires(()),
    ensures match current {
        Err(e) => out == Err::<Option<bool>, E>(e),
        Ok(actual) => if !object_matches(observed(&actual), before) { out == Ok(None) }
        else { exists|read: Result<Option<Object>, E>| #[trigger] staged.ensures((), read) &&
            out == match read {
                Err(e) => Err(e),
                Ok(found) => if object_matches(observed(&found), Some(next)) {
                    Ok(Some(before.is_some()))
                } else { Ok(None) },
            } },
    },
{
    let actual = current?;
    let unchanged = matches_object(actual.as_ref(), before);
    if !unchanged { return Ok(None); }
    let read = staged();
    assert(staged.ensures((), read));
    let found = read?;
    Ok(install_mode(before.is_some(), unchanged, matches_object(found.as_ref(), Some(next))))
}

/// Backups are separate files. Their bytes and permissions must match the
/// destination, and a fresh read must still identify the prepared backup.
pub(crate) fn backed_installation<E, F: FnOnce() -> Result<Option<Object>, E>>(
    decision: Result<Option<bool>, E>, before: Option<&Object>, backup: Option<&Object>, read: F,
) -> (out: Result<Option<bool>, E>)
    requires read.requires(()),
    ensures match decision {
        Ok(Some(true)) => match (before, backup) {
            (Some(old), Some(copy)) => if old.bytes.is_some() &&
                old.mode == copy.mode && (copy.bytes matches Some(hash) && hash@ == old.bytes.unwrap()@) {
                exists|current: Result<Option<Object>, E>| #[trigger] read.ensures((), current)
                    && out == match current {
                        Err(e) => Err(e),
                        Ok(actual) => if object_matches(observed(&actual), Some(copy)) {
                            Ok(Some(true))
                        } else { Ok(None) },
                    }
            } else { out == Ok(None) },
            _ => out == Ok(None),
        },
        _ => out == decision,
    },
{
    let Ok(Some(true)) = decision else { return decision; };
    let (Some(old), Some(copy)) = (before, backup) else { return Ok(None); };
    if old.bytes.is_none() || old.mode != copy.mode
        || !same_digest(old.bytes.as_ref(), copy.bytes.as_ref()) {
        return Ok(None);
    }
    let current = read();
    assert(read.ensures((), current));
    if check_object(current, Some(copy))? { Ok(Some(true)) } else { Ok(None) }
}

pub(crate) fn created_parent(current: Option<&String>, expected: &String) -> (safe: bool)
    ensures safe == match current {
        None => true,
        Some(id) => encode_utf8(id@) == encode_utf8(expected@),
    },
{
    match current {
        None => true,
        Some(id) => verified_bytes::equal(id.as_str().as_bytes(), expected.as_str().as_bytes()),
    }
}

pub(crate) fn original_parent<E, F: FnOnce() -> Result<Option<Object>, E>>(
    directory: bool, expected: &Object, read: F,
) -> (out: Result<bool, E>)
    requires read.requires(()),
    ensures if !directory { out == Ok(false) } else {
        exists|value: Result<Option<Object>, E>| #[trigger] read.ensures((), value) &&
            out == match value {
                Err(e) => Err(e),
                Ok(actual) => Ok(object_matches(observed(&actual), Some(expected))),
            }
    },
{
    if !directory { return Ok(false); }
    let value = read();
    assert(read.ensures((), value));
    Ok(matches_object(value?.as_ref(), Some(expected)))
}

#[verifier::prophetic]
pub(crate) open spec fn installed_prefix<T, E, F: Fn(bool, usize, &T) -> Result<(), E>>(
    rows: &[T], file: bool, visit: &F, count: int,
) -> bool {
    0 <= count <= rows.len() && forall|i: int| 0 <= i < count ==>
        #[trigger] visit.ensures((file, i as usize, &rows@[i]), Ok::<(), E>(()))
}

#[verifier::prophetic]
pub(crate) open spec fn installed_group<T, E, F: Fn(bool, usize, &T) -> Result<(), E>>(
    rows: &[T], file: bool, visit: &F, result: Result<(), E>,
) -> bool {
    match result {
        Ok(()) => installed_prefix(rows, file, visit, rows.len() as int),
        Err(e) => exists|i: int| 0 <= i < rows.len()
            && #[trigger] installed_prefix(rows, file, visit, i)
            && visit.ensures((file, i as usize, &rows@[i]), Err::<(), E>(e)),
    }
}

fn install_group<T, E, F: Fn(bool, usize, &T) -> Result<(), E>>(
    rows: &[T], file: bool, visit: &F,
) -> (out: Result<(), E>)
    requires forall|f: bool, i: usize, row: &T| visit.requires((f, i, row)),
    ensures installed_group(rows, file, visit, out),
{
    let mut n = 0usize;
    while n < rows.len()
        invariant installed_prefix(rows, file, visit, n as int),
            forall|f: bool, i: usize, row: &T| visit.requires((f, i, row)),
        decreases rows.len() - n,
    {
        let result = visit(file, n, &rows[n]);
        assert(visit.ensures((file, n, &rows@[n as int]), result));
        match result {
            Err(error) => {
                assert(installed_prefix(rows, file, visit, n as int));
                return Err(error);
            }
            Ok(_unit) => { assert(_unit == ()); assert(result == Ok::<(), E>(_unit)); }
        }
        assert(visit.ensures((file, n, &rows@[n as int]), Ok::<(), E>(())));
        assert forall|i: int| 0 <= i < n+1 implies
            #[trigger] visit.ensures((file, i as usize, &rows@[i]), Ok::<(), E>(())) by {
            if i < n { assert(visit.ensures((file, i as usize, &rows@[i]), Ok::<(), E>(()))); }
            else { assert(i == n); }
        }
        n += 1;
    }
    Ok(())
}

/// Bindings bracket installation. A directory error stops file publication,
/// and a file error must not be overwritten by a final binding check.
pub(crate) fn install_plan<T, E, C: FnOnce() -> Result<(), E>, F: Fn(bool, usize, &T) -> Result<(), E>>(
    directories: &[T], files: &[T], initial: Result<(), E>, check_final: C, visit: F,
) -> (out: Result<(), E>)
    requires check_final.requires(()), forall|f: bool, i: usize, row: &T| visit.requires((f, i, row)),
    ensures match initial {
        Err(e) => out == Err::<(), E>(e),
        Ok(()) => (out.is_err() && installed_group(directories, false, &visit, out)) ||
            (installed_group(directories, false, &visit, Ok::<(), E>(())) &&
                ((out.is_err() && installed_group(files, true, &visit, out)) ||
                (installed_group(files, true, &visit, Ok::<(), E>(())) && check_final.ensures((), out)))),
    },
{
    initial?;
    install_group(directories, false, &visit)?;
    install_group(files, true, &visit)?;
    check_final()
}
/// Registered inputs precede unchanged destinations (including the literal alias).
/// External observations are made only after both local groups succeed.
pub(crate) fn recheck<T, X, E, F: Fn(bool, usize, &T) -> Result<(), E>,
    G: Fn(bool, usize, &X) -> Result<(), E>>(
    inputs: &[T], retained: &[T], external: &[X], local: F, outside: G,
) -> (out: Result<(), E>)
    requires forall|f:bool, i:usize, t:&T| local.requires((f,i,t)),
        forall|f:bool, i:usize, x:&X| outside.requires((f,i,x)),
    ensures (out.is_err() && installed_group(inputs, false, &local, out)) ||
        (installed_group(inputs, false, &local, Ok::<(),E>(())) &&
            ((out.is_err() && installed_group(retained, true, &local, out)) ||
            (installed_group(retained, true, &local, Ok::<(),E>(())) &&
                installed_group(external, false, &outside, out)))),
{
    install_group(inputs, false, &local)?;
    install_group(retained, true, &local)?;
    install_group(external, false, &outside)
}


pub(crate) struct ExternalInput {
    pub requested: Vec<u8>,
    pub resolved: Vec<u8>,
    pub identity: String,
    pub sha256: [u8; 32],
    pub mode: u32,
}

/// The canonical path is part of the binding. Two names for a hard-linked
/// file can have identical metadata and contents.
pub(crate) fn external_matches(current: &ExternalInput, expected: &ExternalInput) -> (same: bool)
    ensures same == (current.resolved@ == expected.resolved@
        && encode_utf8(current.identity@) == encode_utf8(expected.identity@)
        && current.mode == expected.mode && current.sha256@ == expected.sha256@),
{
    verified_bytes::equal(&current.resolved, &expected.resolved)
        && same_observation(
            (current.identity.as_str().as_bytes(), current.mode, Some(&current.sha256)),
            (expected.identity.as_str().as_bytes(), expected.mode, Some(&expected.sha256)),
        )
}

pub(crate) fn registered_object(actual: Option<Object>, digest: &[u8; 32])
    -> (out: Result<Object, &'static str>)
    ensures out == match actual {
        None => Err("registered input disappeared"),
        Some(o) => if o.bytes matches Some(hash) && hash@ == digest@ {
            Ok(o)
        } else { Err("registered input changed during preparation") },
    },
{
    let Some(o) = actual else { return Err("registered input disappeared"); };
    if !same_digest(o.bytes.as_ref(), Some(digest)) {
        return Err("registered input changed during preparation");
    }
    Ok(o)
}

pub(crate) fn literal_alias(link: bool, actual: &Object, digest: &[u8; 32]) -> (valid: bool)
    ensures valid == (link && (actual.bytes matches Some(hash) && hash@ == digest@)),
{
    link && same_digest(actual.bytes.as_ref(), Some(digest))
}

/// Missing entries are valid only for paths explicitly bound to absence.
pub(crate) fn check_object<E>(read: Result<Option<Object>, E>, expected: Option<&Object>)
    -> (out: Result<bool, E>)
    ensures out == match read {
        Err(e) => Err(e),
        Ok(actual) => Ok(object_matches(observed(&actual), expected)),
    },
{
    Ok(matches_object(read?.as_ref(), expected))
}

pub(crate) enum Undo { RetainParent, RenameBackup, RemoveFile, RemoveDirectory }

pub(crate) fn undo(file: bool, backup: bool, pending_child: bool) -> (act: Undo)
    ensures
        (act is RetainParent) == (!file && pending_child),
        (act is RenameBackup) == (backup && (file || !pending_child)),
        (act is RemoveFile) == (file && !backup),
        (act is RemoveDirectory) == (!file && !backup && !pending_child),
{
    if !file && pending_child { Undo::RetainParent }
    else if backup { Undo::RenameBackup }
    else if file { Undo::RemoveFile }
    else { Undo::RemoveDirectory }
}

pub(crate) enum Outcome<P, E> { Published, RolledBack(E, P), Preserve(Option<E>, E) }

pub(crate) fn outcome<P, E>(publication: Result<(), E>, settlement: Result<P, E>)
    -> (out: Outcome<P, E>)
    ensures out == match (publication, settlement) {
        (Ok(()), Ok(_)) => Outcome::Published,
        (Err(first), Ok(paths)) => Outcome::RolledBack(first, paths),
        (Ok(()), Err(reason)) => Outcome::Preserve(None, reason),
        (Err(first), Err(reason)) => Outcome::Preserve(Some(first), reason),
    },
{
    match settlement {
        Err(reason) => Outcome::Preserve(publication.err(), reason),
        Ok(paths) => match publication {
            Err(first) => Outcome::RolledBack(first, paths),
            Ok(()) => Outcome::Published,
        },
    }
}

/// Even with no writes, the observed inputs and unchanged targets still bind.
pub(crate) fn transact<C, D, B, P, E, R: FnOnce(B) -> Result<(), E>,
    W: FnOnce(Vec<C>, Vec<D>, B) -> Result<Vec<P>, E>>(
    files: Vec<C>, dirs: Vec<D>, bindings: B, recheck: R, stage: W,
) -> (out: Result<Vec<P>, E>)
    requires recheck.requires((bindings,)), stage.requires((files, dirs, bindings)),
    ensures if files.len() == 0 && dirs.len() == 0 {
        match out {
            Ok(paths) => paths.len() == 0 && recheck.ensures((bindings,), Ok(())),
            Err(e) => recheck.ensures((bindings,), Err(e)),
        }
    } else { stage.ensures((files, dirs, bindings), out) },
{
    if files.is_empty() && dirs.is_empty() {
        recheck(bindings)?;
        return Ok(Vec::new());
    }
    stage(files, dirs, bindings)
}

/// A failed installation still needs settlement, with rollback enabled.
pub(crate) fn settle_install<P, E, F: FnOnce(bool) -> Result<P, E>>(
    publication: Result<(), E>, settle: F,
) -> (out: Outcome<P, E>)
    requires settle.requires((publication.is_ok(),)),
    ensures match publication {
        Ok(()) => match out {
            Outcome::Published => exists|p: P| settle.ensures((true,), Ok(p)),
            Outcome::Preserve(None, e) => settle.ensures((true,), Err(e)),
            _ => false,
        },
        Err(first) => match out {
            Outcome::RolledBack(e, p) => e == first && settle.ensures((false,), Ok(p)),
            Outcome::Preserve(Some(e), reason) => e == first && settle.ensures((false,), Err(reason)),
            _ => false,
        },
    },
{
    let result = settle(publication.is_ok());
    assert(settle.ensures((publication.is_ok(),), result));
    outcome(publication, result)
}

/// The open directory pins this device/inode pair until cleanup returns.
pub(crate) fn bound_stage<E, F: FnOnce() -> E>(
    pinned: (u64, u64), named: Result<(bool, u64, u64), E>, changed: F,
) -> (out: Result<(), E>)
    requires changed.requires(()),
    ensures match named {
        Err(e) => out == Err::<(), E>(e),
        Ok((dir, dev, ino)) => if dir && pinned == (dev, ino) { out == Ok(()) }
            else { out matches Err(e) && changed.ensures((), e) },
    },
{
    let (dir, dev, ino) = named?;
    if !dir || dev != pinned.0 || ino != pinned.1 { return Err(changed()); }
    Ok(())
}

pub(crate) enum StageError<P, E> {
    Preparation(E, Option<E>),
    Published(E),
    RolledBack(E, P, Option<E>),
    Preserve(Option<E>, E, Option<E>),
}

pub(crate) open spec fn failure_of<E>(value: Result<(), E>) -> Option<E> {
    match value { Ok(()) => None, Err(e) => Some(e) }
}

/// A lost binding forbids removal and invalidates the reported recovery path.
/// Otherwise retain unsettled work and report cleanup separately from the first error.
pub(crate) fn finish_stage<P, E, C: FnOnce() -> Result<(), E>>(
    status: Result<Outcome<P, E>, E>, binding: Result<(), E>, remove: C,
) -> (out: Result<(), StageError<P, E>>)
    requires binding.is_ok() && !(status matches Ok(Outcome::Preserve(_, _))) ==> remove.requires(()),
    ensures match status {
        Ok(Outcome::Preserve(first, reason)) =>
            out == Err::<(), StageError<P,E>>(StageError::Preserve(first, reason, failure_of(binding))),
        Err(e) => out matches Err(StageError::Preparation(pre, extra)) && pre == e &&
            match binding {
                Err(b) => extra == Some(b),
                Ok(()) => remove.ensures((), match extra { None => Ok(()), Some(c) => Err(c) }),
            },
        Ok(Outcome::RolledBack(e, paths)) => out matches Err(StageError::RolledBack(pre, p, extra))
            && pre == e && paths == p &&
            match binding {
                Err(b) => extra == Some(b),
                Ok(()) => remove.ensures((), match extra { None => Ok(()), Some(c) => Err(c) }),
            },
        Ok(Outcome::Published) => match out {
            Ok(()) => binding.is_ok() && remove.ensures((), Ok(())),
            Err(StageError::Published(e)) => binding == Err::<(),E>(e) ||
                (binding.is_ok() && remove.ensures((), Err(e))),
            _ => false,
        },
    },
{
    let cleanup = match (&status, binding) {
        (Ok(Outcome::Preserve(_, _)), result) => result,
        (_, Err(e)) => Err(e),
        (_, Ok(())) => remove(),
    };
    assert(binding.is_ok() && !(status matches Ok(Outcome::Preserve(_, _))) ==> remove.ensures((), cleanup));
    assert((binding.is_err() || (status matches Ok(Outcome::Preserve(_, _)))) ==> cleanup == binding);
    let extra = match cleanup {
        Ok(unit) => { assert(unit == ()); assert(cleanup == Ok::<(),E>(unit)); None },
        Err(e) => Some(e),
    };
    assert(extra == failure_of(cleanup));
    assert(cleanup == match extra { None => Ok::<(), E>(()), Some(e) => Err(e) });
    match status {
        Err(e) => Err(StageError::Preparation(e, extra)),
        Ok(Outcome::RolledBack(e, paths)) => Err(StageError::RolledBack(e, paths, extra)),
        Ok(Outcome::Published) => match extra {
            None => Ok(()), Some(e) => Err(StageError::Published(e)),
        },
        Ok(Outcome::Preserve(first, reason)) => Err(StageError::Preserve(first, reason, extra)),
    }
}

/// An unreadable backup is an observation failure even if no undo would follow.
pub(crate) fn decide_repair<E>(original: bool, has_backup: bool, matches_backup: bool,
    installed: bool, backup: Result<bool, E>, committed: bool) -> (out: Result<Repair, E>)
    ensures ({
        let before = original || (has_backup && matches_backup);
        match backup {
            Err(e) => out == Err::<Repair, E>(e),
            Ok(ready) => match out {
                Err(_) => false,
                Ok(action) =>
                    (action is Leave) == (if committed { installed } else { before })
                    && (action is Restore) == (!committed && !before && installed && (!has_backup || ready))
                    && (action is Preserve) == (if committed { !installed }
                        else { !before && (!installed || (has_backup && !ready)) }),
            },
        }
    }),
{
    let ready = backup?;
    let before = prior_state(original, has_backup, matches_backup);
    Ok(repair(before, installed, !has_backup || ready, committed))
}

pub(crate) struct Settlement<P, E> {
    pub published: Vec<P>,
    pub unrestored: Vec<P>,
    pub recovery: Vec<E>,
}

/// Report installed files even if the later restore fails. Keep backup and
/// error messages adjacent, in the order the caller needs for recovery.
pub(crate) fn record<P, E>(mut receipt: Settlement<P, E>, file: bool, installed: bool,
    path: P, failure: Option<(P, Option<E>, E)>) -> (out: Settlement<P, E>)
    ensures
        out.published@ == if installed && file { receipt.published@.push(path) } else { receipt.published@ },
        match failure {
            None => out.unrestored@ == receipt.unrestored@ && out.recovery@ == receipt.recovery@,
            Some((target, original, error)) => out.unrestored@ == receipt.unrestored@.push(target)
                && out.recovery@ == match original {
                    Some(note) => receipt.recovery@.push(note).push(error),
                    None => receipt.recovery@.push(error),
                },
        },
{
    if installed && file { receipt.published.push(path); }
    if let Some((target, original, error)) = failure {
        if let Some(note) = original { receipt.recovery.push(note); }
        receipt.recovery.push(error);
        receipt.unrestored.push(target);
    }
    receipt
}

#[verifier::prophetic]
pub(crate) open spec fn visits<T, S, F: Fn(S, bool, usize, &T) -> S>(start: S, rows: Seq<T>,
    file: bool, visit: &F, states: Seq<S>) -> bool
{
    0 < states.len() <= rows.len() + 1 && states[0] == start &&
        forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] visit.ensures((states[i], file, (rows.len()-1-i) as usize,
                &rows[rows.len()-1-i]), states[i+1])
}

/// Continue through every earlier entry, including after an unsuccessful restore.
fn reverse_group<T, S, F: Fn(S, bool, usize, &T) -> S>(start: S, rows: &[T],
    file: bool, visit: &F) -> (out: S)
    requires forall|s: S, f: bool, i: usize, row: &T| visit.requires((s, f, i, row)),
    ensures exists|states: Seq<S>| #[trigger] visits(start, rows@, file, visit, states)
        && states.len() == rows.len() + 1 && states.last() == out,
{
    let mut state = start;
    let ghost mut states = seq![start];
    let mut n = rows.len();
    while n > 0
        invariant n <= rows.len(), states.len() + n == rows.len() + 1, states.last() == state,
            visits(start, rows@, file, visit, states),
            forall|s: S, f: bool, i: usize, row: &T| visit.requires((s, f, i, row)),
        decreases n,
    {
        n -= 1;
        let next = visit(state, file, n, &rows[n]);
        proof {
            let prev = states;
            states = prev.push(next);
            assert forall|i: int| 0 <= i < states.len()-1 implies
                #[trigger] visit.ensures((states[i], file, (rows.len()-1-i) as usize,
                    &rows@[rows.len()-1-i]), states[i+1]) by {
                if i < prev.len()-1 {
                    assert(visit.ensures((prev[i], file, (rows.len()-1-i) as usize,
                        &rows@[rows.len()-1-i]), prev[i+1]));
                }
            }
        }
        state = next;
    }
    state
}

pub(crate) fn settle<T, P, E, F>(files: &[T], directories: &[T], visit: F)
    -> (out: Result<Vec<P>, Settlement<P, E>>)
    where F: Fn(Settlement<P, E>, bool, usize, &T) -> Settlement<P, E>,
    requires forall|s: Settlement<P, E>, f: bool, i: usize, row: &T| visit.requires((s, f, i, row)),
    ensures exists|a: Seq<Settlement<P, E>>, b: Seq<Settlement<P, E>>|
        #[trigger] visits(a[0], files@, true, &visit, a)
        && #[trigger] visits(a.last(), directories@, false, &visit, b)
        && a[0].published@.len() == 0 && a[0].unrestored@.len() == 0 && a[0].recovery@.len() == 0
        && a.len() == files.len()+1 && b.len() == directories.len()+1
        && out == if b.last().unrestored@.len() == 0 { Ok(b.last().published) } else { Err(b.last()) },
{
    let empty = Settlement { published: Vec::new(), unrestored: Vec::new(), recovery: Vec::new() };
    let first = reverse_group(empty, files, true, &visit);
    let last = reverse_group(first, directories, false, &visit);
    if last.unrestored.is_empty() { Ok(last.published) } else { Err(last) }
}

pub(crate) fn prior_state(original: bool, backup: bool, matches_backup: bool) -> (before: bool)
    ensures before == (original || (backup && matches_backup)),
{ original || (backup && matches_backup) }

pub(crate) fn same_digest(left: Option<&[u8; 32]>, right: Option<&[u8; 32]>) -> (same: bool)
    ensures same == match (left, right) {
        (Some(a), Some(b)) => a@ == b@,
        (None, None) => true,
        _ => false,
    },
{
    match (left, right) {
        (Some(a), Some(b)) => verified_bytes::equal(a.as_slice(), b.as_slice()),
        (None, None) => true,
        _ => false,
    }
}

pub(crate) fn same_observation(
    actual: (&[u8], u32, Option<&[u8; 32]>),
    expected: (&[u8], u32, Option<&[u8; 32]>),
) -> (same: bool)
    ensures same == (actual.0@ == expected.0@ && actual.1 == expected.1
        && match (actual.2, expected.2) {
            (Some(left), Some(right)) => left@ == right@,
            (None, None) => true,
            _ => false,
        }),
{
    verified_bytes::equal(actual.0, expected.0)
        && actual.1 == expected.1
        && same_digest(actual.2, expected.2)
}
}

verus! {
#[verifier::prophetic]
pub(crate) open spec fn mapped<A, B, E, F: Fn(usize, A) -> Result<B, E>>(
    rows: Seq<A>, visit: &F, prefix: Seq<B>,
) -> bool {
    prefix.len() <= rows.len() && forall|i: int| 0 <= i < prefix.len() ==>
        #[trigger] visit.ensures((i as usize, rows[i]), Ok::<B, E>(prefix[i]))
}

/// Move each owned row into its consumer. A failure records the whole successful prefix.
pub(crate) fn map_rows<A, B, E, F: Fn(usize, A) -> Result<B, E>>(
    rows: Vec<A>, visit: F,
) -> (out: Result<Vec<B>, E>)
    requires forall|i: usize, row: A| visit.requires((i, row)),
    ensures match out {
        Ok(done) => done.len() == rows.len() && mapped(rows@, &visit, done@),
        Err(e) => rejected(rows@, &visit, e),
    },
{
    let ghost source = rows@;
    let mut done = Vec::with_capacity(rows.len());
    let mut remaining = rows;
    remaining.reverse();
    while !remaining.is_empty()
        invariant
            source == rows@,
            remaining.len() + done.len() == source.len(),
            forall|i: int| 0 <= i < remaining.len() ==> #[trigger] remaining@[i] == source[source.len()-1-i],
            mapped(source, &visit, done@),
            forall|i: usize, row: A| visit.requires((i, row)),
        decreases remaining.len(),
    {
        let i = done.len();
        assert(remaining@[remaining.len()-1] == source[i as int]);
        let row = remaining.pop().unwrap();
        let result = visit(i, row);
        assert(visit.ensures((i, source[i as int]), result));
        let value = match result {
            Err(e) => {
                assert(mapped(source, &visit, done@));
                assert(visit.ensures((done@.len() as usize, source[done@.len() as int]), Err::<B,E>(e)));
                assert(rejected(source, &visit, e));
                return Err(e);
            }
            Ok(value) => value,
        };
        let ghost previous = done@;
        done.push(value);
        assert forall|j: int| 0 <= j < done.len() implies
            #[trigger] visit.ensures((j as usize, source[j]), Ok::<B,E>(done@[j])) by {
            if j < i { assert(visit.ensures((j as usize, source[j]), Ok::<B,E>(previous[j]))); }
        }
    }
    Ok(done)
}

pub(crate) open spec fn same_bytes<P>(c: FileChange<P>) -> bool {
    match (c.before, c.after) {
        (Some(old), After::Regular(bytes, _)) => old.bytes@ == bytes@,
        _ => false,
    }
}

/// New registration follows all outputs. Retained registration needs no encoding.
pub(crate) fn finish_changes<T, E, F: FnOnce() -> Result<T,E>>(
    mut initial: Vec<T>, mut outputs: Vec<T>, register: bool, manifest: F,
) -> (out: Result<Vec<T>, E>)
    requires manifest.requires(()),
    ensures if register {
        match out {
            Ok(all) => exists|last:T| #[trigger] manifest.ensures((), Ok::<T,E>(last))
                && all@ == (initial@ + outputs@).push(last),
            Err(e) => manifest.ensures((), Err::<T,E>(e)),
        }
    } else { out matches Ok(all) && all@ == initial@ + outputs@ },
{
    initial.append(&mut outputs);
    if register {
        let result = manifest();
        assert(manifest.ensures((), result));
        let last = result?;
        initial.push(last);
    }
    Ok(initial)
}

pub(crate) open spec fn selected_changes<P>(rows: Seq<FileChange<P>>, keep: bool)
    -> Seq<FileChange<P>>
    decreases rows.len(),
{
    if rows.len() == 0 { Seq::empty() } else {
        let tail = selected_changes(rows.skip(1), keep);
        if same_bytes(rows[0]) == keep { seq![rows[0]] + tail } else { tail }
    }
}

/// Both subsequences retain the exact publication order. Compare each pair of byte buffers once.
pub(crate) fn partition<P>(mut rows: Vec<FileChange<P>>)
    -> (out: (Vec<FileChange<P>>, Vec<FileChange<P>>))
    ensures out.0@ == selected_changes(rows@, false), out.1@ == selected_changes(rows@, true),
{
    let ghost source = rows@;
    let mut write = Vec::new();
    let mut keep = Vec::new();
    while !rows.is_empty()
        invariant rows.len() <= source.len(), rows@ == source.take(rows.len() as int),
            write@.reverse() == selected_changes(source.skip(rows.len() as int), false),
            keep@.reverse() == selected_changes(source.skip(rows.len() as int), true),
        decreases rows.len(),
    {
        let ghost n = rows.len() as int;
        let ghost w = write@;
        let ghost k = keep@;
        let change = rows.pop().unwrap();
        if change.unchanged() { keep.push(change); }
        else { write.push(change); }
        proof {
            let rest = source.skip(n-1);
            assert(rest.skip(1) =~= source.skip(n));
            assert(rows@ =~= source.take(n-1));
            assert(w.push(change).reverse() =~= seq![change] + w.reverse());
            assert(k.push(change).reverse() =~= seq![change] + k.reverse());
        }
    }
    assert(source.skip(0) =~= source);
    write.reverse();
    keep.reverse();
    (write, keep)
}
}

verus! {
#[verifier::prophetic]
pub(crate) open spec fn rejected<A,B,E,F: Fn(usize, A) -> Result<B,E>>(
    rows: Seq<A>, visit: &F, error: E,
) -> bool {
    exists|prefix: Seq<B>| #[trigger] mapped(rows, visit, prefix)
        && prefix.len() < rows.len()
        && visit.ensures((prefix.len() as usize, rows[prefix.len() as int]), Err::<B,E>(error))
}

/// Staging and input binding both finish the first group before touching the second.
pub(crate) fn map_pair<A,B,T,E,F: Fn(usize, A) -> Result<T,E>, G: Fn(usize, B) -> Result<T,E>>(
    first: Vec<A>, second: Vec<B>, read: F, next: G,
) -> (out: Result<(Vec<T>, Vec<T>), E>)
    requires forall|i: usize, a: A| read.requires((i,a)),
        forall|i: usize, b: B| next.requires((i,b)),
    ensures match out {
        Ok((a,b)) => a.len() == first.len() && b.len() == second.len()
            && mapped(first@, &read, a@) && mapped(second@, &next, b@),
        Err(e) => rejected(first@, &read, e)
            || (exists|a: Seq<T>| a.len() == first.len() && #[trigger] mapped(first@, &read, a)
                && rejected(second@, &next, e)),
    },
{
    let a = map_rows(first, read)?;
    assert(mapped(first@, &read, a@));
    let b = map_rows(second, next)?;
    Ok((a,b))
}

pub(crate) fn bind_groups<A,B,T,E,F: Fn(usize, A) -> Result<T,E>,
    G: Fn(usize, B) -> Result<T,E>, H: FnOnce() -> Result<T,E>>(
    inputs: Vec<A>, retained: Vec<B>, alias: bool, read: F, keep: G, link: H,
) -> (out: Result<(Vec<T>, Vec<T>, Option<T>), E>)
    requires forall|i: usize, a: A| read.requires((i,a)),
        forall|i: usize, b: B| keep.requires((i,b)), link.requires(()),
    ensures match out {
        Ok((a,b,c)) => a.len() == inputs.len() && b.len() == retained.len()
            && mapped(inputs@, &read, a@) && mapped(retained@, &keep, b@)
            && match c { Some(t) => alias && link.ensures((), Ok::<T,E>(t)), None => !alias },
        Err(e) => rejected(inputs@, &read, e)
            || (exists|a: Seq<T>| a.len() == inputs.len() && #[trigger] mapped(inputs@, &read, a)
                && (rejected(retained@, &keep, e) ||
                    (exists|b: Seq<T>| b.len() == retained.len() && #[trigger] mapped(retained@, &keep, b)
                        && alias && link.ensures((), Err::<T,E>(e))))),
    },
{
    let (a,b) = map_pair(inputs, retained, read, keep)?;
    assert(mapped(retained@, &keep, b@));
    let c = if alias {
        let result = link();
        assert(link.ensures((), result));
        Some(result?)
    } else { None };
    Ok((a,b,c))
}
}

#[cfg(not(verus_keep_ghost))]
use std::fs::{self, Permissions};
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};

#[cfg(not(verus_keep_ghost))]
pub(super) type Change = FileChange<PathBuf>;

verus! {

/// Charge the old and new contents together, before any staging or ancestor IO.
pub(crate) open spec fn staging_cost<P>(rows: Seq<FileChange<P>>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        let old = match rows[0].before { Some(s) => s.bytes@.len(), None => 0nat };
        let new = match rows[0].after { After::Regular(bytes, _) => bytes@.len(), _ => 0nat };
        old + new + staging_cost(rows.skip(1))
    }
}

pub(crate) fn fits<P>(changes: &[FileChange<P>], limit: u64) -> (ok: bool)
    ensures ok == (staging_cost(changes@) <= limit),
{
    let mut left = limit;
    assert(changes@.skip(0) =~= changes@);
    for i in 0..changes.len()
        invariant left + staging_cost(changes@) == limit + staging_cost(changes@.skip(i as int)),
    {
        proof {
            let rows = changes@.skip(i as int);
            assert(rows[0] == changes@[i as int]);
            assert(rows.skip(1) =~= changes@.skip(i+1));
        }
        let Some(rest) = changes[i].reserve_bytes(left) else { return false; };
        left = rest;
    }
    true
}

/// The native path iterator starts at the destination and stops before the host.
/// A direct child therefore has no ancestors inside the host.
pub(crate) fn ancestors<T>(chain: &[T]) -> (out: &[T])
    ensures out@ == if chain.len() == 0 { Seq::empty() } else { chain@.skip(1) },
{
    if chain.is_empty() { chain } else { &chain[1..] }
}

/// Match the first planned directory in path order, without a second path index.
pub(crate) fn first_match<T, F: Fn(&T) -> bool>(rows: &[T], same: F) -> (out: Option<usize>)
    requires forall|row: &T| same.requires((row,)),
    ensures match out {
        Some(i) => i < rows.len() && same.ensures((&rows@[i as int],), true) &&
            forall|j:int| 0 <= j < i ==> #[trigger] same.ensures((&rows@[j],), false),
        None => forall|j:int| 0 <= j < rows.len() ==> #[trigger] same.ensures((&rows@[j],), false),
    },
{
    for i in 0..rows.len()
        invariant forall|row: &T| same.requires((row,)),
            forall|j:int| 0 <= j < i ==> #[trigger] same.ensures((&rows@[j],), false),
    {
        let matched = same(&rows[i]);
        assert(same.ensures((&rows@[i as int],), matched));
        if matched { return Some(i); }
    }
    None
}

pub(crate) enum ParentBinding<'a, T> { Original(&'a Object), Created(&'a T) }

/// Never reclassify an original as a planned directory. No binding is an error.
pub(crate) fn parent_binding<'a, T, F: Fn(&T) -> bool>(
    original: Option<&'a Object>, created: &'a [T], same: F,
) -> (out: Result<ParentBinding<'a,T>, &'static str>)
    requires forall|row: &T| same.requires((row,)),
    ensures match original {
        Some(obj) => out == Ok(ParentBinding::Original(obj)),
        None => match out {
            Err(e) => e == "unbound publication parent" &&
                forall|j:int| 0 <= j < created.len() ==> #[trigger] same.ensures((&created@[j],), false),
            Ok(ParentBinding::Created(entry)) => exists|i:int| 0 <= i < created.len() && entry == &created@[i]
                && #[trigger] same.ensures((&created@[i],), true) &&
                forall|j:int| 0 <= j < i ==> #[trigger] same.ensures((&created@[j],), false),
            _ => false,
        },
    },
{
    if let Some(obj) = original { return Ok(ParentBinding::Original(obj)); }
    match first_match(created, same) {
        Some(i) => Ok(ParentBinding::Created(&created[i])),
        None => Err("unbound publication parent"),
    }
}

pub(crate) fn check_ancestors<T,E,F: Fn(bool, usize, &T) -> Result<(), E>, H: FnOnce() -> E>(
    host: &[u8], expected: &[u8], changed: H, chain: &[T], visit: F,
) -> (out: Result<(),E>)
    requires changed.requires(()), forall|f:bool, i:usize, row:&T| visit.requires((f,i,row)),
    ensures if host@ != expected@ {
        out matches Err(e) && changed.ensures((), e)
    } else {
        exists|parents:&[T]| parents@ == (if chain.len()==0 { Seq::empty() } else { chain@.skip(1) })
            && #[trigger] installed_group(parents, false, &visit, out)
    },
{
    if !verified_bytes::equal(host, expected) { return Err(changed()); }
    let parents = ancestors(chain);
    let result = install_group(parents, false, &visit);
    assert(installed_group(parents, false, &visit, result));
    result
}

/// A planned directory is not yet on disk. Only existing parents need a snapshot.
pub(crate) fn parent_snapshot<T,A,E,F: Fn(&T) -> bool, G: FnOnce() -> Result<A,E>>(
    directories: &[T], same: F, read: G,
) -> (out: Result<Option<A>,E>)
    requires forall|row:&T| same.requires((row,)), read.requires(()),
    ensures match out {
        Ok(None) => exists|j:int| 0 <= j < directories.len() &&
            #[trigger] same.ensures((&directories@[j],), true),
        _ => (forall|j:int| 0 <= j < directories.len() ==>
            #[trigger] same.ensures((&directories@[j],), false)) && match out {
                Ok(Some(a)) => read.ensures((), Ok::<A,E>(a)),
                Err(e) => read.ensures((), Err::<A,E>(e)),
                _ => false,
            },
    },
{
    if first_match(directories, same).is_some() { return Ok(None); }
    let result = read();
    assert(read.ensures((), result));
    Ok(Some(result?))
}

pub(crate) struct Snapshot {
    pub bytes: Vec<u8>,
    pub mode: u32,
    pub identity: String,
}

pub(crate) struct FileChange<P> {
    pub path: P,
    pub before: Option<Snapshot>,
    pub after: After,
}

pub(crate) enum After {
    Regular(Vec<u8>, u32),
    RelativeAlias,
}

impl<P> FileChange<P> {
    pub(crate) fn new(path: P, before: Option<Snapshot>, after: Vec<u8>) -> (out: Self)
        ensures out.path == path, out.before == before,
            out.after == After::Regular(after, match before { Some(s) => s.mode, None => 0o600u32 }),
    {
        let mode = match &before { Some(s) => Some(s.mode), None => None };
        Self::regular(path, before, after, mode)
    }

    /// A sole alternate guide supplies the mode without becoming the primary's old snapshot.
    pub(crate) fn regular(path: P, before: Option<Snapshot>, after: Vec<u8>, mode: Option<u32>)
        -> (out: Self)
        ensures out.path == path, out.before == before,
            out.after == After::Regular(after, match mode { Some(m) => m, None => 0o600u32 }),
    {
        let mode = match mode { Some(m) => m, None => 0o600 };
        Self { path, before, after: After::Regular(after, mode) }
    }

    /// An existing literal alias is bound for rechecking and never replaced.
    pub(crate) fn alias(path: P, before: Option<Snapshot>, installed: bool) -> (out: Option<Self>)
        ensures if installed { out.is_none() }
            else { out matches Some(c) && c.path == path && c.before == before && c.after is RelativeAlias },
    {
        if installed { return None; }
        Some(Self { path, before, after: After::RelativeAlias })
    }

    pub(crate) fn unchanged(&self) -> (same: bool)
        ensures same == match (&self.before, &self.after) {
            (Some(old), After::Regular(bytes, _)) => old.bytes@ == bytes@,
            _ => false,
        },
    {
        let old = match &self.before { Some(s) => Some(s.bytes.as_slice()), None => None };
        let next = match &self.after {
            After::Regular(bytes, _) => Some(bytes.as_slice()),
            After::RelativeAlias => None,
        };
        unchanged_content(old, next)
    }

    /// The staging limit counts file contents and retained originals, including
    /// a regular AGENTS.md that is about to become a symlink.
    pub(crate) fn reserve_bytes(&self, left: u64) -> (out: Option<u64>)
        ensures ({
            let old = match &self.before { Some(s) => s.bytes@.len(), None => 0nat };
            let new = match &self.after { After::Regular(bytes, _) => bytes@.len(), _ => 0nat };
            match out { Some(rest) => rest + old + new == left, None => old + new > left }
        }),
    {
        let old = match &self.before { Some(s) => s.bytes.len() as u64, None => 0 };
        let new = match &self.after {
            After::Regular(bytes, _) => bytes.len() as u64,
            After::RelativeAlias => 0,
        };
        reserve(left, old, new)
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::publication_decision::{Repair, repair};
#[cfg(not(verus_keep_ghost))]
use rustix::fs::{CWD, RenameFlags, renameat_with};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::{
    ffi::{OsStrExt, OsStringExt},
    fs::{MetadataExt, OpenOptionsExt, PermissionsExt, symlink},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 763fcf07c05319c0dc4d0b7d9e1db49aad73889ad9af1d1f80b887321e627c7b Hash retained file contents using the SHA-256 library.
pub(super) fn sha256(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e47bb671165807cf98577bd0d6216aca70969675c9555158c5822db6f29ab90d Format the filesystem device, inode and type observed without following symlinks.
pub(super) fn identity(path: &Path) -> Result<String, String> {
    let meta = fs::symlink_metadata(path).map_err(|err| super::error(path, err))?;
    Ok(format!(
        "{}:{}:{}",
        meta.dev(),
        meta.ino(),
        meta.mode() & libc::S_IFMT as u32
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f864b2fcaaeae75aa12925791177bafb26c8eaba8230530c71eb792304df3eb Publish through rustix renameat_with with NOREPLACE.
fn publish_entry(source: &Path, target: &Path) -> Result<(), String> {
    renameat_with(CWD, source, CWD, target, RenameFlags::NOREPLACE)
        .map_err(|err| super::error(target, err))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(super) struct Fault {
    pub after: Option<usize>,
    pub rollback: Option<usize>,
    pub checkpoint: Option<fn(&str)>,
    pub fail: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
impl Fault {
    // verus-boundary 0dc2fede65fadaf90677860de6df83d74237a87c112985d3e1d249128635aeab Invoke a fault-injection hook and render the test diagnostic.
    fn at(&self, point: &str) -> Result<(), String> {
        if let Some(hook) = self.checkpoint {
            hook(point);
        }
        if self.fail.as_deref() == Some(point) {
            return Err(format!("injected {point} state/cleanup failure"));
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
struct Plan {
    host: String,
    directories: Vec<Entry>,
    files: Vec<Entry>,
    parents: BTreeMap<String, Object>,
    bindings: Bindings,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(super) struct Bindings {
    inputs: Vec<(String, Option<Object>)>,
    unchanged: Vec<(String, Option<Object>)>,
    pub external: Vec<ExternalInput>,
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;

verus! {
/// Bind the pre-fetch digest or require the selection to stay absent.
/// The local publisher manifest must stay absent in either case.
pub(crate) fn sync_inputs<K: Ord>(config: K, manifest: K, digest: Option<[u8; 32]>)
    -> (out: (BTreeMap<K, [u8; 32]>, BTreeMap<K, Option<Object>>))
    requires vstd::laws_cmp::obeys_cmp::<K>(), !(config.cmp_spec(&manifest) is Equal),
    ensures btree_map_inv(&out.0), btree_map_inv(&out.1),
        match digest {
            Some(bytes) => out.0@ == Map::empty().insert(config, bytes)
                && out.1@ == Map::empty().insert(manifest, None),
            None => out.0@ == Map::<K, [u8; 32]>::empty()
                && out.1@ == Map::empty().insert(manifest, None).insert(config, None),
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut observed = BTreeMap::new();
    let mut absent = BTreeMap::new();
    absent.insert(manifest, None);
    match digest {
        Some(bytes) => { observed.insert(config, bytes); },
        None => { absent.insert(config, None); },
    }
    (observed, absent)
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d1a3192b131d08f766b4d934ec9df1330dd7456a98acd0c5aa704af6a0059bc8 Canonicalize the external path and pass identity and metadata to stable_read.
pub(super) fn external_input(path: &Path) -> Result<(Vec<u8>, ExternalInput), String> {
    let requested = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| e.to_string())?
            .join(path)
    };
    let resolved = fs::canonicalize(&requested).map_err(|e| super::error(path, e))?;
    let meta = fs::metadata(&resolved).map_err(|e| super::error(path, e))?;
    if !meta.is_file() {
        return Err(super::error(path, "expected a readable regular input file"));
    }
    let id = identity(&resolved)?;
    let bytes = fs::read(&resolved).map_err(|e| super::error(path, e))?;
    if !stable_read(&id, &identity(&resolved)?, stamp(&meta), false, || {
        fs::metadata(&resolved)
            .map(|m| stamp(&m))
            .map_err(|e| e.to_string())
    })? {
        return Err(super::error(path, "external input changed while reading"));
    }
    let binding = ExternalInput {
        requested: requested.as_os_str().as_bytes().to_vec(),
        resolved: resolved.as_os_str().as_bytes().to_vec(),
        identity: id,
        sha256: sha256(&bytes),
        mode: retained_mode(meta.mode()),
    };
    Ok((bytes, binding))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f1d6a2113adf047a325194a09acda22263d39746fb9590dc3835c9d3784bdcc Supply sorted inputs, object observations and literal alias metadata to map_rows and bind_groups.
pub(super) fn bind_inputs(
    root: &Path,
    inputs: BTreeMap<String, [u8; 32]>,
    absent: BTreeMap<String, Option<Object>>,
    changes: Vec<Change>,
    alias: bool,
) -> Result<(Vec<Change>, Bindings), String> {
    let (write, unchanged) = partition(changes);
    let (inputs, destinations, link) = bind_groups(
        inputs.into_iter().collect::<Vec<(String, [u8; 32])>>(),
        unchanged,
        alias,
        |_, (name, digest)| {
            let path = target(root, &name)?;
            let object = registered_object(observe(&path)?, &digest)
                .map_err(|message| super::error(&path, message))?;
            Ok((name, Some(object)))
        },
        |_, change| {
            let expected = change.before.as_ref().map(|b| Object {
                identity: b.identity.clone(),
                bytes: Some(sha256(&b.bytes)),
                mode: b.mode,
            });
            if !check_object(observe(&change.path), expected.as_ref())? {
                return Err(super::error(
                    &change.path,
                    "unchanged destination changed during preparation",
                ));
            }
            Ok((relative(root, &change.path)?, expected))
        },
        || {
            let path = root.join("AGENTS.md");
            let expected = observe(&path)?.ok_or("literal alias disappeared during preparation")?;
            let link = fs::symlink_metadata(&path)
                .map_err(|e| e.to_string())?
                .is_symlink();
            if !literal_alias(link, &expected, &sha256(b"CLAUDE.md")) {
                return Err(super::error(
                    &path,
                    "literal alias changed during preparation",
                ));
            }
            Ok(("AGENTS.md".to_owned(), Some(expected)))
        },
    )?;
    let mut retained = absent;
    retained.extend(destinations);
    retained.extend(link);
    let bindings = Bindings {
        inputs,
        unchanged: retained.into_iter().collect(),
        external: Vec::new(),
    };
    Ok((write, bindings))
}

#[cfg(not(verus_keep_ghost))]
struct Entry {
    target: String,
    before: Option<Object>,
    next: Object,
    backup: Option<Object>,
}

#[cfg(not(verus_keep_ghost))]
impl PartialEq for Object {
    // verus-boundary 4cecb0512bbb952dd662b67809c5b9979235c1f5e38c1677d833e43978239eab Delegate native object equality to matches_object.
    fn eq(&self, other: &Self) -> bool {
        matches_object(Some(self), Some(other))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b479746cb993f2f2d0706a9d3b0dd5c76290ecdc6917121451e91821c41f36d7 Read the filesystem timestamps, size, mode and link count for change detection.
pub(super) fn stamp(meta: &fs::Metadata) -> Stamp {
    (
        meta.len(),
        meta.mtime(),
        meta.mtime_nsec(),
        meta.ctime(),
        meta.ctime_nsec(),
        meta.mode(),
        meta.nlink(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0e4145225abe6782fb3f51e1730668616fe7cc551c9ff17e1d2e88f9a85dca84 Read the object selected by read_object and supply its metadata to stable_read.
fn observe(path: &Path) -> Result<Option<Object>, String> {
    let Some(meta) = super::metadata(path)? else {
        return Ok(None);
    };
    let id = identity(path)?;
    let bytes = match read_object(
        meta.is_file(),
        meta.nlink(),
        meta.is_symlink(),
        meta.is_dir(),
    ) {
        ReadObject::File => Some(sha256(&fs::read(path).map_err(|e| super::error(path, e))?)),
        ReadObject::Link => Some(sha256(
            fs::read_link(path)
                .map_err(|e| super::error(path, e))?
                .as_os_str()
                .as_bytes(),
        )),
        ReadObject::Directory => None,
        ReadObject::Reject => {
            return Err(super::error(
                path,
                "unexpected publication object type or hard link",
            ));
        }
    };
    if !stable_read(&id, &identity(path)?, stamp(&meta), meta.is_dir(), || {
        fs::symlink_metadata(path)
            .map(|m| stamp(&m))
            .map_err(|e| e.to_string())
    })? {
        return Err(super::error(
            path,
            "publication object identity/content changed during read",
        ));
    }
    Ok(Some(Object {
        identity: id,
        bytes,
        mode: retained_mode(meta.mode()),
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ebfc2b1e3b850dee8b9a59e416beb3ec9dfd88f7af2a01779d2425715bda034f Synchronize an open filesystem handle.
fn sync(path: &Path) -> Result<(), String> {
    fs::File::open(path)
        .and_then(|f| f.sync_all())
        .map_err(|e| super::error(path, e))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a3273174e3e4b51bce6ce9fcf7669c3153ec5673e7634e54fc4764d16720105f Create and flush a staged file with its registered Unix permissions.
fn write(path: &Path, bytes: &[u8], mode: u32) -> Result<(), String> {
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .map_err(|e| super::error(path, e))?;
    f.write_all(bytes)
        .and_then(|()| f.set_permissions(Permissions::from_mode(mode)))
        .and_then(|()| f.sync_all())
        .map_err(|e| super::error(path, e))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f54f22c89ad79c6a6214605d0a5146900b8bf5b533f6a859f86ed581cfa5122e Strip the filesystem host prefix and encode its relative path.
fn relative(root: &Path, path: &Path) -> Result<String, String> {
    let name = path
        .strip_prefix(root)
        .ok()
        .and_then(Path::to_str)
        .ok_or_else(|| super::error(path, "invalid host-relative publication path"))?;
    super::relative(name, false)?;
    Ok(name.into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0297895e1b138c945aaa9f1b6af95d495a857a64b31721fa3fc6e710684528e5 Resolve the bound path beneath the filesystem root.
fn target(root: &Path, name: &str) -> Result<PathBuf, String> {
    super::relative(name, false)?;
    let path = root.join(name);
    super::parents(root, name, &mut Default::default())?;
    Ok(path)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6ce2b02d9492466fd08559e59cd106f3a07d2b2992ac3c88ada933c8d4c6f312 Supply bounded path chains, snapshots and staging IO to fits, parent_snapshot and map_pair.
fn build_plan(
    root: &Path,
    directory: &Path,
    changes: Vec<Change>,
    directories: Vec<PathBuf>,
    bindings: Bindings,
    byte_limit: u64,
    fault: &Fault,
) -> Result<Plan, String> {
    if !fits(&changes, byte_limit) {
        return Err("instruction staging exceeds declared output byte limit".into());
    }
    let destinations: Vec<_> = directories
        .iter()
        .chain(changes.iter().map(|c| &c.path))
        .collect();
    let parents =
        crate::catalog::in_order(&destinations, BTreeMap::new(), |parents, _, destination| {
            let chain: Vec<_> = destination.ancestors().take_while(|p| *p != root).collect();
            crate::catalog::in_order(ancestors(&chain), parents, |mut parents, _, parent| {
                let binding = parent_snapshot(
                    &directories,
                    |path| path == *parent,
                    || {
                        Ok::<_, String>((
                            relative(root, parent)?,
                            observe(parent)?.ok_or("publication parent disappeared")?,
                        ))
                    },
                )?;
                if let Some((name, object)) = binding {
                    parents.insert(name, object);
                }
                Ok::<_, String>(parents)
            })
        })?;
    let (dir_entries, files) = map_pair(
        directories,
        changes,
        |i, path| {
            let name = relative(root, &path)?;
            if super::metadata(&target(root, &name)?)?.is_some() {
                return Err(super::error(
                    &path,
                    "directory destination changed during preparation",
                ));
            }
            let staged = directory.join(format!("dir-{i}"));
            fs::create_dir(&staged).map_err(|e| super::error(&staged, e))?;
            let entry = Entry {
                target: name,
                before: None,
                next: observe(&staged)?.unwrap(),
                backup: None,
            };
            fault.at(&format!("staged-dir-{i}"))?;
            Ok::<_, String>(entry)
        },
        |i, change| {
            let name = relative(root, &change.path)?;
            let before = change.before.as_ref().map(|b| Object {
                identity: b.identity.clone(),
                bytes: Some(sha256(&b.bytes)),
                mode: b.mode,
            });
            if !check_object(observe(&target(root, &name)?), before.as_ref())? {
                return Err(super::error(
                    &change.path,
                    "destination changed during preparation",
                ));
            }
            let next = directory.join(format!("next-{i}"));
            match change.after {
                After::Regular(bytes, mode) => write(&next, &bytes, mode)?,
                After::RelativeAlias => {
                    symlink("CLAUDE.md", &next).map_err(|e| super::error(&next, e))?
                }
            }
            let backup = if let Some(before) = change.before {
                let path = directory.join(format!("original-{i}"));
                write(&path, &before.bytes, before.mode)?;
                observe(&path)?
            } else {
                None
            };
            let entry = Entry {
                target: name,
                before,
                next: observe(&next)?.unwrap(),
                backup,
            };
            fault.at(&format!("staged-file-{i}"))?;
            Ok(entry)
        },
    )?;
    Ok(Plan {
        host: identity(root)?,
        directories: dir_entries,
        files,
        parents,
        bindings,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cccb6b7f51f10e87c8061180ee881f392ddd9715cdf21d200cd1e5e63690ef97 Reopen ancestors for check_ancestors, parent_binding and the original and created identity checks.
fn check_parents(root: &Path, plan: &Plan, path: &Path) -> Result<(), String> {
    let host = identity(root)?;
    let chain: Vec<_> = path.ancestors().take_while(|p| *p != root).collect();
    check_ancestors(
        host.as_bytes(),
        plan.host.as_bytes(),
        || "publication host identity changed; preserve state".to_string(),
        &chain,
        |_, _, parent| {
            let name = relative(root, parent)?;
            let observed = super::metadata(parent)?;
            let current = observed.as_ref().map(|_| identity(parent)).transpose()?;
            let binding = parent_binding(plan.parents.get(&name), &plan.directories, |entry| {
                entry.target == name
            })
            .map_err(|e| super::error(parent, e))?;
            match binding {
                ParentBinding::Original(expected) => {
                    if !original_parent(observed.is_some_and(|m| m.is_dir()), expected, || {
                        observe(parent)
                    })? {
                        return Err(super::error(
                            parent,
                            "original publication parent changed; preserve pending state",
                        ));
                    }
                }
                ParentBinding::Created(created) => {
                    if !created_parent(current.as_ref(), &created.next.identity) {
                        return Err(super::error(
                            parent,
                            "created publication parent changed; preserve pending state",
                        ));
                    }
                }
            }
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d306f53a3d572badda41750d449e222680aa7ebaf1102f9b06874be79bfff89f Reopen the bound paths for recheck, check_object and external_matches at both installation boundaries.
fn check_bindings(root: &Path, bindings: &Bindings) -> Result<(), String> {
    recheck(
        &bindings.inputs,
        &bindings.unchanged,
        &bindings.external,
        |retained, _, (name, expected)| {
            let path = target(root, name)?;
            if !check_object(observe(&path), expected.as_ref())? {
                return Err(super::error(
                    &path,
                    if retained {
                        "unchanged destination or literal alias changed"
                    } else {
                        "registered input changed after preparation"
                    },
                ));
            }
            Ok(())
        },
        |_, _, external| {
            let requested = PathBuf::from(std::ffi::OsString::from_vec(external.requested.clone()));
            let (_, observed) = external_input(&requested)?;
            if !external_matches(&observed, external) {
                return Err(super::error(
                    &requested,
                    "external input changed after preparation",
                ));
            }
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b576db0b82678bbeabb47fdf4d18a1f978a8d66c9a4363f4052174a892c719a Observe the destination, staged object and recovery copy for backed_installation, then rename and synchronize.
fn install(root: &Path, plan: &Plan, directory: &Path, fault: &Fault) -> Result<(), String> {
    install_plan(
        &plan.directories,
        &plan.files,
        check_bindings(root, &plan.bindings),
        || check_bindings(root, &plan.bindings),
        |file, i, entry| {
            let prefix = if file { "next" } else { "dir" };
            let path = target(root, &entry.target)?;
            check_parents(root, plan, &path)?;
            let staged = directory.join(format!("{prefix}-{i}"));
            let decision = installation(observe(&path), entry.before.as_ref(), &entry.next, || {
                observe(&staged)
            });
            let Some(replace) = backed_installation(
                decision,
                entry.before.as_ref(),
                entry.backup.as_ref(),
                || observe(&directory.join(format!("original-{i}"))),
            )?
            else {
                return Err(super::error(
                    &path,
                    "staging/destination drift; preserve pending state",
                ));
            };
            if file && fault.after == Some(i) {
                return Err(super::error(&path, "injected publication failure"));
            }
            if replace {
                fs::rename(&staged, &path).map_err(|e| super::error(&path, e))?;
            } else {
                publish_entry(&staged, &path)?;
            }
            sync(path.parent().unwrap())?;
            sync(directory)?;
            if file {
                fault.at(&format!("published-{i}"))?;
            } else {
                fault.at(&format!("published-dir-{i}"))?;
            }
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 23d49674b11384d21111b1a17943c70f9589d28c90ca9bc8696a14316439b07e Supply filesystem observations to settle and decide_repair, execute undo, and render the paths and OS errors recorded by record.
fn settle_effects(
    root: &Path,
    directory: &Path,
    plan: &Plan,
    committed: bool,
    fault: &Fault,
) -> Result<Vec<PathBuf>, String> {
    settle(
        &plan.files,
        &plan.directories,
        |receipt, is_file, i, entry| {
            let path = root.join(&entry.target);
            let backup = directory.join(format!("original-{i}"));
            let mut installed = false;
            let action: Result<(), String> = (|| {
                let path = target(root, &entry.target)?;
                check_parents(root, plan, &path)?;
                let current = observe(&path)?;
                installed = current.as_ref() == Some(&entry.next);
                let observed = match &entry.backup {
                    None => Ok(false),
                    Some(expected) => {
                        observe(&backup).map(|found| found.as_ref() == Some(expected))
                    }
                };
                match decide_repair(
                    current == entry.before,
                    entry.backup.is_some(),
                    current == entry.backup,
                    installed,
                    observed,
                    committed,
                )? {
                    Repair::Leave => Ok(()),
                    Repair::Preserve => {
                        Err("destination or original identity/content drift; preserve it".into())
                    }
                    Repair::Restore => {
                        if is_file && fault.rollback == Some(i) {
                            return Err("injected rollback failure".into());
                        }
                        match undo(
                            is_file,
                            entry.backup.is_some(),
                            !is_file
                                && receipt
                                    .unrestored
                                    .iter()
                                    .any(|p: &PathBuf| p.starts_with(&path)),
                        ) {
                            Undo::RetainParent => return Ok(()),
                            Undo::RenameBackup => fs::rename(&backup, &path),
                            Undo::RemoveFile => fs::remove_file(&path),
                            Undo::RemoveDirectory => fs::remove_dir(&path),
                        }
                        .map_err(|e| super::error(&path, e))?;
                        sync(path.parent().unwrap())?;
                        sync(directory)?;
                        fault.at(&format!(
                            "restored-{}-{i}",
                            if is_file { "file" } else { "dir" }
                        ))?;
                        Ok(())
                    }
                }
            })();
            let failure = action.err().map(|error| {
                let original = entry
                    .backup
                    .as_ref()
                    .is_some_and(|expected| {
                        check_object(observe(&backup), Some(expected)) == Ok(true)
                    })
                    .then(|| format!("original retained at {}", backup.display()));
                (
                    path.clone(),
                    original,
                    format!("{}: {error}", path.display()),
                )
            });
            record(receipt, is_file, installed, path, failure)
        },
    )
    .map_err(
        |Settlement {
             published,
             unrestored,
             recovery,
         }| {
            format!("published={published:?}; unrestored={unrestored:?}; recovery={recovery:?}")
        },
    )
}

// The advisory lock belongs to the host directory. Explicit unlock also
// releases inherited copies of the same open file description.
#[cfg(not(verus_keep_ghost))]
struct HostLock(fs::File);

#[cfg(not(verus_keep_ghost))]
impl Drop for HostLock {
    // verus-boundary b6a70c3fbb94dde0c9b04233c22aed5f7e6fd512537bf835cc704c1f238976bb Release the advisory lock when the native file handle drops.
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6d3b84ddfce0d10801da7a9ea8749fb40ed93930e30d2ee119da6157bc32b356 Supply lock, path and handle observations, filesystem effects and diagnostics to transact, settle_install, bound_stage and finish_stage.
pub(super) fn run(
    host: &Path,
    fault: Fault,
    prepare: impl FnOnce(&Path) -> Result<(Vec<Change>, Vec<PathBuf>, Bindings), String>,
) -> Result<Vec<PathBuf>, String> {
    let root = host.canonicalize().map_err(|e| super::error(host, e))?;
    let file = fs::File::open(&root).map_err(|e| super::error(&root, e))?;
    file.try_lock()
        .map_err(|e| format!("instructions operation busy or unavailable on this host: {e}"))?;
    let _lock = HostLock(file);
    let (changes, directories, bindings) = prepare(&root)?;
    transact(
        changes,
        directories,
        bindings,
        |bindings| check_bindings(&root, &bindings),
        |changes, directories, bindings| {
            // Take ownership immediately. TempDir's path-based Drop could otherwise
            // remove a replacement or hide an error on an early return.
            let stage = tempfile::Builder::new()
                .prefix(".chrono-instructions-")
                .tempdir_in(&root)
                .map_err(|e| super::error(&root, e))?
                .keep();
            let handle = fs::OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_DIRECTORY)
                .open(&stage)
                .map_err(|e| super::error(&stage, e))?;
            let pinned = handle.metadata().map_err(|e| super::error(&stage, e))?;
            let plan = build_plan(
                &root,
                &stage,
                changes,
                directories,
                bindings,
                64 * 1024 * 1024,
                &fault,
            )
            .and_then(|plan| {
                fault.at("prepared")?;
                Ok(plan)
            });
            let (status, files) = match plan {
                Err(e) => (Err(e), Vec::new()),
                Ok(plan) => {
                    let publication = install(&root, &plan, &stage, &fault);
                    let result = settle_install(publication, |committed| {
                        settle_effects(&root, &stage, &plan, committed, &fault)
                    });
                    (Ok(result), plan.files)
                }
            };
            let named = fs::symlink_metadata(&stage)
                .map(|m| (m.is_dir(), m.dev(), m.ino()))
                .map_err(|e| super::error(&stage, e));
            let binding = bound_stage((pinned.dev(), pinned.ino()), named, || {
                super::error(&stage, "staging directory identity changed; preserve it")
            });
            finish_stage(status, binding, || {
                fs::remove_dir_all(&stage).map_err(|e| super::error(&stage, e))
            })
            .map_err(|failure| {
                let cleanup = |first: String, error: Option<String>| match error {
                    Some(e) => format!("{first}; temporary cleanup failed: {e}"),
                    None => first,
                };
                match failure {
                    StageError::Preparation(e, error) => cleanup(e, error),
                    StageError::Published(e) => cleanup("instructions published".into(), Some(e)),
                    StageError::RolledBack(e, published, error) => cleanup(
                        format!("{e}; published={published:?}; unrestored=[]"),
                        error,
                    ),
                    StageError::Preserve(first, reason, binding) => {
                        let prefix = first.map(|e| format!("{e}; ")).unwrap_or_default();
                        match binding {
                            Some(e) => {
                                format!("{prefix}{reason}; original staging location unknown: {e}")
                            }
                            None => format!(
                                "{prefix}{reason}; original staging retained at {}",
                                stage.display()
                            ),
                        }
                    }
                }
            })?;
            map_rows(files, |_, entry| Ok(root.join(entry.target)))
        },
    )
}
