//! Digest comparison is shared by input admission and publication recovery.
#[cfg(not(verus_keep_ghost))]
use crate::verified_bytes;
#[cfg(verus_keep_ghost)]
#[path = "verified_bytes.rs"]
mod verified_bytes;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

pub(crate) enum Outcome { Published, RolledBack, Preserve }

pub(crate) fn outcome(committed: bool, settled: bool) -> (out: Outcome)
    ensures (out is Published) == (committed && settled),
        (out is RolledBack) == (!committed && settled),
        (out is Preserve) == !settled,
{
    if !settled { Outcome::Preserve }
    else if committed { Outcome::Published }
    else { Outcome::RolledBack }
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

#[cfg(not(verus_keep_ghost))]
use std::fs::{self, Permissions};
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};

#[cfg(not(verus_keep_ghost))]
pub(super) struct Snapshot {
    pub bytes: Vec<u8>,
    pub permissions: Permissions,
    pub identity: String,
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Change {
    pub path: PathBuf,
    pub before: Option<Snapshot>,
    pub after: After,
    pub permissions: Option<Permissions>,
}

#[cfg(not(verus_keep_ghost))]
pub(super) enum After {
    Regular(Vec<u8>),
    RelativeAlias,
}

#[cfg(not(verus_keep_ghost))]
impl Change {
    pub fn new(path: PathBuf, before: Option<Snapshot>, after: Vec<u8>) -> Self {
        let permissions = before.as_ref().map(|s| s.permissions.clone());
        Self {
            path,
            before,
            after: After::Regular(after),
            permissions,
        }
    }

    pub fn alias(path: PathBuf, before: Option<Snapshot>) -> Self {
        Self {
            path,
            before,
            after: After::RelativeAlias,
            permissions: None,
        }
    }

    pub fn unchanged(&self) -> bool {
        unchanged_content(
            self.before.as_ref().map(|b| b.bytes.as_slice()),
            match &self.after {
                After::Regular(bytes) => Some(bytes.as_slice()),
                After::RelativeAlias => None,
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
use crate::publication_decision::{Repair, repair};
#[cfg(not(verus_keep_ghost))]
use rustix::fs::{CWD, RenameFlags, renameat_with};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::{
    ffi::{OsStrExt, OsStringExt},
    fs::{MetadataExt, OpenOptionsExt, PermissionsExt, symlink},
};

#[cfg(not(verus_keep_ghost))]
pub(super) fn sha256(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

#[cfg(not(verus_keep_ghost))]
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
    inputs: BTreeMap<String, Object>,
    unchanged: BTreeMap<String, Option<Object>>,
    pub external: Vec<ExternalInput>,
}

#[cfg(not(verus_keep_ghost))]
impl Bindings {
    pub(super) fn require_absent(&mut self, path: &str) {
        self.unchanged.insert(path.to_owned(), None);
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct ExternalInput {
    requested: Vec<u8>,
    resolved: Vec<u8>,
    identity: String,
    sha256: [u8; 32],
    mode: u32,
}

#[cfg(not(verus_keep_ghost))]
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
    if identity(&resolved)? != id
        || stamp(&fs::metadata(&resolved).map_err(|e| e.to_string())?) != stamp(&meta)
    {
        return Err(super::error(path, "external input changed while reading"));
    }
    let binding = ExternalInput {
        requested: requested.as_os_str().as_bytes().to_vec(),
        resolved: resolved.as_os_str().as_bytes().to_vec(),
        identity: id,
        sha256: sha256(&bytes),
        mode: mode(&meta),
    };
    Ok((bytes, binding))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn bind_inputs(
    root: &Path,
    inputs: BTreeMap<String, [u8; 32]>,
    unchanged: Vec<&Change>,
    alias: bool,
) -> Result<Bindings, String> {
    let mut bound = Bindings::default();
    for (name, digest) in inputs {
        let path = target(root, &name)?;
        let object =
            observe(&path)?.ok_or_else(|| super::error(&path, "registered input disappeared"))?;
        if !same_digest(object.bytes.as_ref(), Some(&digest)) {
            return Err(super::error(
                &path,
                "registered input changed during preparation",
            ));
        }
        bound.inputs.insert(name, object);
    }
    for change in unchanged {
        let expected = change.before.as_ref().map(|b| Object {
            identity: b.identity.clone(),
            bytes: Some(sha256(&b.bytes)),
            mode: b.permissions.mode() & 0o777,
        });
        if observe(&change.path)? != expected {
            return Err(super::error(
                &change.path,
                "unchanged destination changed during preparation",
            ));
        }
        bound
            .unchanged
            .insert(relative(root, &change.path)?, expected);
    }
    if alias {
        let path = root.join("AGENTS.md");
        let expected = observe(&path)?.ok_or("literal alias disappeared during preparation")?;
        if !fs::symlink_metadata(&path)
            .map_err(|e| e.to_string())?
            .is_symlink()
            || !same_digest(expected.bytes.as_ref(), Some(&sha256(b"CLAUDE.md")))
        {
            return Err(super::error(
                &path,
                "literal alias changed during preparation",
            ));
        }
        bound.unchanged.insert("AGENTS.md".into(), Some(expected));
    }
    Ok(bound)
}

#[cfg(not(verus_keep_ghost))]
struct Entry {
    target: String,
    before: Option<Object>,
    next: Object,
    backup: Option<Object>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Eq)]
struct Object {
    identity: String,
    bytes: Option<[u8; 32]>,
    mode: u32,
}

#[cfg(not(verus_keep_ghost))]
impl PartialEq for Object {
    fn eq(&self, other: &Self) -> bool {
        same_observation(
            (self.identity.as_bytes(), self.mode, self.bytes.as_ref()),
            (other.identity.as_bytes(), other.mode, other.bytes.as_ref()),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
fn mode(meta: &fs::Metadata) -> u32 {
    meta.mode() & 0o777
}

#[cfg(not(verus_keep_ghost))]
fn stamp(meta: &fs::Metadata) -> (u64, i64, i64, i64, i64, u32, u64) {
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
    if identity(path)? != id
        || (!meta.is_dir()
            && stamp(&fs::symlink_metadata(path).map_err(|e| e.to_string())?) != stamp(&meta))
    {
        return Err(super::error(
            path,
            "publication object identity/content changed during read",
        ));
    }
    Ok(Some(Object {
        identity: id,
        bytes,
        mode: mode(&meta),
    }))
}

#[cfg(not(verus_keep_ghost))]
fn sync(path: &Path) -> Result<(), String> {
    fs::File::open(path)
        .and_then(|f| f.sync_all())
        .map_err(|e| super::error(path, e))
}

#[cfg(not(verus_keep_ghost))]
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
fn target(root: &Path, name: &str) -> Result<PathBuf, String> {
    super::relative(name, false)?;
    let path = root.join(name);
    super::parents(root, name, &mut Default::default())?;
    Ok(path)
}

#[cfg(not(verus_keep_ghost))]
fn build_plan(
    root: &Path,
    directory: &Path,
    changes: Vec<Change>,
    directories: Vec<PathBuf>,
    bindings: Bindings,
    byte_limit: u64,
    fault: &Fault,
) -> Result<Plan, String> {
    let mut parents = BTreeMap::new();
    let mut dir_entries = Vec::new();
    let mut files = Vec::new();
    let mut left = byte_limit;
    for change in &changes {
        let old = change.before.as_ref().map_or(0, |b| b.bytes.len() as u64);
        let new = match &change.after {
            After::Regular(bytes) => bytes.len() as u64,
            After::RelativeAlias => 0,
        };
        left = reserve(left, old, new)
            .ok_or("instruction staging exceeds declared output byte limit")?;
    }
    for destination in directories.iter().chain(changes.iter().map(|c| &c.path)) {
        for parent in destination.ancestors().skip(1).take_while(|p| *p != root) {
            if !directories.iter().any(|path| path == parent) {
                parents.insert(
                    relative(root, parent)?,
                    observe(parent)?.ok_or("publication parent disappeared")?,
                );
            }
        }
    }
    for (i, path) in directories.into_iter().enumerate() {
        let name = relative(root, &path)?;
        if super::metadata(&target(root, &name)?)?.is_some() {
            return Err(super::error(
                &path,
                "directory destination changed during preparation",
            ));
        }
        let staged = directory.join(format!("dir-{i}"));
        fs::create_dir(&staged).map_err(|e| super::error(&staged, e))?;
        dir_entries.push(Entry {
            target: name,
            before: None,
            next: observe(&staged)?.unwrap(),
            backup: None,
        });
        fault.at(&format!("staged-dir-{i}"))?;
    }
    for (i, change) in changes.into_iter().enumerate() {
        let name = relative(root, &change.path)?;
        let before = change.before.as_ref().map(|b| Object {
            identity: b.identity.clone(),
            bytes: Some(sha256(&b.bytes)),
            mode: b.permissions.mode() & 0o777,
        });
        if observe(&target(root, &name)?)? != before {
            return Err(super::error(
                &change.path,
                "destination changed during preparation",
            ));
        }
        let next = directory.join(format!("next-{i}"));
        match change.after {
            After::Regular(bytes) => write(
                &next,
                &bytes,
                change.permissions.map_or(0o600, |p| p.mode() & 0o777),
            )?,
            After::RelativeAlias => {
                symlink("CLAUDE.md", &next).map_err(|e| super::error(&next, e))?
            }
        }
        let backup = if let Some(before) = change.before {
            let path = directory.join(format!("original-{i}"));
            write(&path, &before.bytes, before.permissions.mode() & 0o777)?;
            observe(&path)?
        } else {
            None
        };
        files.push(Entry {
            target: name,
            before,
            next: observe(&next)?.unwrap(),
            backup,
        });
        fault.at(&format!("staged-file-{i}"))?;
    }
    Ok(Plan {
        host: identity(root)?,
        directories: dir_entries,
        files,
        parents,
        bindings,
    })
}

#[cfg(not(verus_keep_ghost))]
fn check_parents(root: &Path, plan: &Plan, path: &Path) -> Result<(), String> {
    if identity(root)? != plan.host {
        return Err("publication host identity changed; preserve state".into());
    }
    for parent in path.ancestors().skip(1).take_while(|p| *p != root) {
        let name = relative(root, parent)?;
        let observed = super::metadata(parent)?;
        let current = observed.as_ref().map(|_| identity(parent)).transpose()?;
        if let Some(expected) = plan.parents.get(&name) {
            if !observed.is_some_and(|m| m.is_dir()) || observe(parent)?.as_ref() != Some(expected)
            {
                return Err(super::error(
                    parent,
                    "original publication parent changed; preserve pending state",
                ));
            }
        } else if let Some(created) = plan.directories.iter().find(|e| e.target == name) {
            if current
                .as_ref()
                .is_some_and(|id| *id != created.next.identity)
            {
                return Err(super::error(
                    parent,
                    "created publication parent changed; preserve pending state",
                ));
            }
        } else {
            return Err(super::error(parent, "unbound publication parent"));
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn check_bindings(root: &Path, bindings: &Bindings) -> Result<(), String> {
    for (name, expected) in &bindings.inputs {
        let path = target(root, name)?;
        if observe(&path)?.as_ref() != Some(expected) {
            return Err(super::error(
                &path,
                "registered input changed after preparation",
            ));
        }
    }
    for (name, expected) in &bindings.unchanged {
        let path = target(root, name)?;
        if observe(&path)? != *expected {
            return Err(super::error(
                &path,
                "unchanged destination or literal alias changed",
            ));
        }
    }
    for external in &bindings.external {
        let requested = PathBuf::from(std::ffi::OsString::from_vec(external.requested.clone()));
        let (_, observed) = external_input(&requested)?;
        if !verified_bytes::equal(&observed.resolved, &external.resolved)
            || !same_observation(
                (
                    observed.identity.as_bytes(),
                    observed.mode,
                    Some(&observed.sha256),
                ),
                (
                    external.identity.as_bytes(),
                    external.mode,
                    Some(&external.sha256),
                ),
            )
        {
            return Err(super::error(
                &requested,
                "external input changed after preparation",
            ));
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn install(root: &Path, plan: &Plan, directory: &Path, fault: &Fault) -> Result<(), String> {
    check_bindings(root, &plan.bindings)?;
    for (entries, prefix) in [(&plan.directories, "dir"), (&plan.files, "next")] {
        for (i, entry) in entries.iter().enumerate() {
            let path = target(root, &entry.target)?;
            check_parents(root, plan, &path)?;
            let staged = directory.join(format!("{prefix}-{i}"));
            let unchanged = observe(&path)? == entry.before;
            let staged_matches = unchanged && observe(&staged)?.as_ref() == Some(&entry.next);
            let Some(replace) = install_mode(entry.before.is_some(), unchanged, staged_matches)
            else {
                return Err(super::error(
                    &path,
                    "staging/destination drift; preserve pending state",
                ));
            };
            if prefix == "next" && fault.after == Some(i) {
                return Err(super::error(&path, "injected publication failure"));
            }
            if replace {
                fs::rename(&staged, &path).map_err(|e| super::error(&path, e))?;
            } else {
                publish_entry(&staged, &path)?;
            }
            sync(path.parent().unwrap())?;
            sync(directory)?;
            if prefix == "next" {
                fault.at(&format!("published-{i}"))?;
            } else {
                fault.at(&format!("published-dir-{i}"))?;
            }
        }
    }
    check_bindings(root, &plan.bindings)
}

#[cfg(not(verus_keep_ghost))]
fn settle_effects(
    root: &Path,
    directory: &Path,
    plan: &Plan,
    committed: bool,
    fault: &Fault,
) -> Result<Vec<PathBuf>, String> {
    let mut unrestored = Vec::new();
    let mut recovery = Vec::new();
    let mut published = Vec::new();
    for (entries, is_file) in [(&plan.files, true), (&plan.directories, false)] {
        for (i, entry) in entries.iter().enumerate().rev() {
            let path = root.join(&entry.target);
            let backup = directory.join(format!("original-{i}"));
            let action: Result<(), String> = (|| {
                let path = target(root, &entry.target)?;
                check_parents(root, plan, &path)?;
                let current = observe(&path)?;
                let before = prior_state(
                    current == entry.before,
                    entry.backup.is_some(),
                    current == entry.backup,
                );
                let installed = current.as_ref() == Some(&entry.next);
                if installed && is_file {
                    published.push(path.clone());
                }
                let ready = entry.backup.is_none() || observe(&backup)? == entry.backup;
                match repair(before, installed, ready, committed) {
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
                            !is_file && unrestored.iter().any(|p: &PathBuf| p.starts_with(&path)),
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
            if let Err(error) = action {
                if entry.backup.is_some() && backup.is_file() {
                    recovery.push(format!("original retained at {}", backup.display()));
                }
                recovery.push(format!("{}: {error}", path.display()));
                unrestored.push(path);
            }
        }
    }
    if unrestored.is_empty() {
        Ok(published)
    } else {
        Err(format!(
            "published={published:?}; unrestored={unrestored:?}; recovery={recovery:?}"
        ))
    }
}

// The advisory lock belongs to the host directory. Explicit unlock also
// releases inherited copies of the same open file description.
#[cfg(not(verus_keep_ghost))]
struct HostLock(fs::File);

#[cfg(not(verus_keep_ghost))]
impl Drop for HostLock {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

#[cfg(not(verus_keep_ghost))]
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
    if changes.is_empty() && directories.is_empty() {
        check_bindings(&root, &bindings)?;
        return Ok(vec![]);
    }
    let stage = tempfile::Builder::new()
        .prefix(".chrono-instructions-")
        .tempdir_in(&root)
        .map_err(|e| super::error(&root, e))?;
    let plan = build_plan(
        &root,
        stage.path(),
        changes,
        directories,
        bindings,
        64 * 1024 * 1024,
        &fault,
    )?;
    fault.at("prepared")?;
    let publication = install(&root, &plan, stage.path(), &fault);
    let settlement = settle_effects(&root, stage.path(), &plan, publication.is_ok(), &fault);
    match outcome(publication.is_ok(), settlement.is_ok()) {
        Outcome::Published => {}
        Outcome::RolledBack => {
            let err = publication.unwrap_err();
            let published = settlement.unwrap();
            return Err(format!("{err}; published={published:?}; unrestored=[]"));
        }
        Outcome::Preserve => {
            let retained = stage.keep();
            let prefix = publication
                .err()
                .map(|e| format!("{e}; "))
                .unwrap_or_default();
            let reason = settlement.unwrap_err();
            return Err(format!(
                "{prefix}{reason}; original staging retained at {}",
                retained.display()
            ));
        }
    }
    stage
        .close()
        .map_err(|e| format!("instructions published; temporary cleanup failed: {e}"))?;
    Ok(plan
        .files
        .iter()
        .map(|entry| root.join(&entry.target))
        .collect())
}
