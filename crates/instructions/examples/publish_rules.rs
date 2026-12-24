//! Publish the rule data from a checked dev commit.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn current_source(remote: Option<&str>, source: &str) -> (current: bool)
    ensures current == (remote matches Some(sha) && sha@ == source@),
{
    match remote { Some(sha) => sha == source, None => false }
}

pub enum PublicationBase {
    Stale,
    First,
    Existing,
}

pub fn publication_base(current: bool, published: bool) -> (base: PublicationBase)
    ensures
        (base is Stale) == !current,
        (base is First) == (current && !published),
        (base is Existing) == (current && published),
{
    if !current { PublicationBase::Stale }
    else if published { PublicationBase::Existing }
    else { PublicationBase::First }
}

pub fn staged_change(status: i32) -> (changed: Option<bool>)
    ensures changed == (if status == 0 { Some(false) }
                        else if status == 1 { Some(true) }
                        else { None }),
{
    match status { 0 => Some(false), 1 => Some(true), _ => None }
}

/// A terminated process without an exit code can indicate neither
/// success (0) nor a staged change (1).
pub fn git_code(status: Option<i32>) -> (code: i32)
    ensures match status { Some(value) => code == value, None => code == -1 },
{
    match status { Some(value) => value, None => -1 }
}

#[derive(Clone, Copy)]
pub enum Change { Orphan, Fetch, Detach, Add, Commit, Push }

/// The checked source is the only event allowed to consult the publication ref.
pub fn checkout<E, B: FnOnce() -> Result<bool, E>, G: Fn(Change) -> Result<(), E>>(
    current: bool, branch: B, git: &G,
) -> (out: Result<bool, E>)
    requires current ==> branch.requires(()), forall|c: Change| git.requires((c,)),
    ensures if !current { out == Ok(false) } else {
        match out {
            Ok(ready) => ready && (
                (branch.ensures((), Ok(false)) && git.ensures((Change::Orphan,), Ok(()))) ||
                (branch.ensures((), Ok(true)) && git.ensures((Change::Fetch,), Ok(()))
                    && git.ensures((Change::Detach,), Ok(())))),
            Err(e) => branch.ensures((), Err(e)) ||
                (branch.ensures((), Ok(false)) && git.ensures((Change::Orphan,), Err(e))) ||
                (branch.ensures((), Ok(true)) && (git.ensures((Change::Fetch,), Err(e)) ||
                    (git.ensures((Change::Fetch,), Ok(())) && git.ensures((Change::Detach,), Err(e))))),
        }
    },
{
    let published = current && branch()?;
    match publication_base(current, published) {
        PublicationBase::Stale => return Ok(false),
        PublicationBase::First => git(Change::Orphan)?,
        PublicationBase::Existing => {
            git(Change::Fetch)?;
            git(Change::Detach)?;
        }
    }
    Ok(true)
}

/// Checkout errors, unchanged inputs and failures must not turn into a push.
pub fn submit<E, G: Fn(Change) -> Result<(), E>, S: FnOnce() -> Result<(), E>,
    D: FnOnce() -> Result<bool, E>>(
    ready: Result<bool, E>, git: &G, stage: S, changed: D,
) -> (out: Result<(), E>)
    requires stage.requires(()), changed.requires(()), forall|c: Change| git.requires((c,)),
    ensures match ready {
        Err(e) => out == Err::<(), E>(e),
        Ok(false) => out == Ok(()),
        Ok(true) => (out.is_err() && stage.ensures((), out)) ||
            (stage.ensures((), Ok(())) && ((out.is_err() && git.ensures((Change::Add,), out)) ||
            (git.ensures((Change::Add,), Ok(())) && (
                (out matches Err(e) && changed.ensures((), Err(e))) ||
                (changed.ensures((), Ok(false)) && out == Ok(())) ||
                (changed.ensures((), Ok(true)) && (
                    (out.is_err() && git.ensures((Change::Commit,), out)) ||
                    (git.ensures((Change::Commit,), Ok(())) && git.ensures((Change::Push,), out)))))))),
    },
{
    if !ready? { return Ok(()); }
    stage()?;
    git(Change::Add)?;
    if !changed()? { return Ok(()); }
    git(Change::Commit)?;
    git(Change::Push)
}

#[derive(Clone, Copy)]
pub enum Asset { Chinese, English, Attribution, License }

pub fn rendered<T, E>(code: u8, data: T, error: E) -> (out: Result<T, E>)
    ensures out == if code == 0 { Ok(data) } else { Err(error) },
{
    if code == 0 { Ok(data) } else { Err(error) }
}

pub struct Package<T> {
    pub chinese: T,
    pub english: T,
    pub attribution: T,
    pub license: T,
}

/// Obtain all inputs while still in the checked source tree.
pub fn prepare<T, E, R: Fn(Asset) -> Result<T, E>>(read: R) -> (out: Result<Package<T>, E>)
    requires forall|item: Asset| read.requires((item,)),
    ensures match out {
        Ok(p) => read.ensures((Asset::Chinese,), Ok(p.chinese))
            && read.ensures((Asset::English,), Ok(p.english))
            && read.ensures((Asset::Attribution,), Ok(p.attribution))
            && read.ensures((Asset::License,), Ok(p.license)),
        Err(e) => read.ensures((Asset::Chinese,), Err(e)) ||
            ((exists|c: T| read.ensures((Asset::Chinese,), Ok(c))) && (
            read.ensures((Asset::English,), Err(e)) ||
            ((exists|en: T| read.ensures((Asset::English,), Ok(en))) && (
            read.ensures((Asset::Attribution,), Err(e)) ||
            ((exists|a: T| read.ensures((Asset::Attribution,), Ok(a))) &&
            read.ensures((Asset::License,), Err(e))))))),
    },
{
    let chinese = read(Asset::Chinese)?;
    let english = read(Asset::English)?;
    let attribution = read(Asset::Attribution)?;
    let license = read(Asset::License)?;
    Ok(Package { chinese, english, attribution, license })
}

pub fn write_package<T, E, W: Fn(Asset, T) -> Result<(), E>>(
    p: Package<T>, write: W,
) -> (out: Result<(), E>)
    requires forall|item: Asset, data: T| write.requires((item, data)),
    ensures (out.is_err() && write.ensures((Asset::Chinese, p.chinese), out)) ||
        (write.ensures((Asset::Chinese, p.chinese), Ok(())) && (
        (out.is_err() && write.ensures((Asset::English, p.english), out)) ||
        (write.ensures((Asset::English, p.english), Ok(())) && (
        (out.is_err() && write.ensures((Asset::Attribution, p.attribution), out)) ||
        (write.ensures((Asset::Attribution, p.attribution), Ok(())) &&
        write.ensures((Asset::License, p.license), out)))))),
{
    write(Asset::Chinese, p.chinese)?;
    write(Asset::English, p.english)?;
    write(Asset::Attribution, p.attribution)?;
    write(Asset::License, p.license)
}
}

#[cfg(not(verus_keep_ghost))]
mod host {
    use super::{Asset, Change, checkout, prepare, rendered, staged_change, submit, write_package};
    use std::{ffi::OsString, io, path::Path};

    const DEV: &str = "refs/heads/dev";
    const PUBLISHED: &str = "refs/heads/published-rules";
    pub const FILES: [&str; 4] = [
        "rules.json",
        "methodology-attribution.md",
        "trureturing-Apache-2.0.txt",
        "rules.en.json",
    ];

    pub struct GitResult {
        pub code: i32,
        pub stdout: String,
    }

    impl GitResult {
        // verus-boundary 24c3899e0fc7eb7a6c0500affe9da94fb5afd858f6489f4170058c2b45577c45 Translate the checked Git process status and its captured stdout to io::Result.
        fn checked(self) -> io::Result<String> {
            if matches!(staged_change(self.code), Some(false)) {
                Ok(self.stdout)
            } else {
                Err(io::Error::other(format!("git exited with {}", self.code)))
            }
        }
    }

    // verus-boundary 81d1fb3c31a04669b7c7eb81ac64eab8bd16ee0d92e98dc528c4386ff3ed6813 Supply the remote observations and Git arguments to checkout and submit.
    pub fn publish(
        source: &str,
        git: impl Fn(&[&str]) -> io::Result<GitResult>,
        stage: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<()> {
        let dev = git(&["ls-remote", "origin", DEV])?.checked()?;
        let current = super::current_source(dev.split_ascii_whitespace().next(), source);
        let change = |step| {
            match step {
                Change::Orphan => git(&["switch", "--orphan", "published-rules"]),
                Change::Fetch => git(&["fetch", "--no-tags", "--depth=1", "origin", PUBLISHED]),
                Change::Detach => git(&["switch", "--detach", "FETCH_HEAD"]),
                Change::Add => git(&["add", "--", FILES[0], FILES[1], FILES[2], FILES[3]]),
                Change::Commit => git(&[
                    "-c",
                    "user.name=github-actions",
                    "-c",
                    "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                    "commit",
                    "-m",
                    &format!("Publish rules from {source}"),
                ]),
                Change::Push => git(&["push", "origin", "HEAD:refs/heads/published-rules"]),
            }?
            .checked()
            .map(|_| ())
        };
        let ready = checkout(
            current,
            || {
                Ok(!git(&["ls-remote", "--heads", "origin", PUBLISHED])?
                    .checked()?
                    .is_empty())
            },
            &change,
        );
        submit(ready, &change, stage, || {
            let diff = git(&["diff", "--cached", "--quiet"])?;
            staged_change(diff.code)
                .ok_or_else(|| io::Error::other(format!("git exited with {}", diff.code)))
        })
    }

    // verus-boundary fbf96f4e4d0ee0a5397472a283b9794d7d543ab72534f2bcc64fc41ef8a8523d Adapt the environment, locale arguments, license paths and publication filenames to prepare and write_package.
    pub fn run(
        source: Result<String, std::env::VarError>,
        dispatch: impl Fn(&[OsString]) -> chrono_instructions::CliOutput,
        read: impl Fn(&Path) -> io::Result<Vec<u8>>,
        git: impl Fn(&[&str]) -> io::Result<GitResult>,
        write: impl Fn(&str, Vec<u8>) -> io::Result<()>,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let source = source?;
        let licenses = Path::new("docs/licenses");
        let render = |args: &[OsString]| {
            let rules = dispatch(args);
            rendered(rules.exit_code, rules.stdout.into_bytes(), rules.stderr)
        };
        let package = prepare(|item| -> Result<_, Box<dyn std::error::Error>> {
            Ok(match item {
                Asset::Chinese => render(&["publish-rules".into()])?,
                Asset::English => {
                    render(&["publish-rules".into(), "--locale".into(), "en".into()])?
                }
                Asset::Attribution => read(&licenses.join(FILES[1]))?,
                Asset::License => read(&licenses.join(FILES[2]))?,
            })
        })?;
        publish(&source, git, || {
            write_package(package, |item, data| {
                let name = match item {
                    Asset::Chinese => FILES[0],
                    Asset::English => FILES[3],
                    Asset::Attribution => FILES[1],
                    Asset::License => FILES[2],
                };
                write(name, data)
            })
        })?;
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub use host::{GitResult, publish, run};
#[cfg(not(verus_keep_ghost))]
// verus-boundary f39e0d0527c10dcb65e1d06ae40d2f12c355a077ebf7499368bbe17a32142100 Connect OS inputs, Git stdout and status via git_code to run and return its result through Rust termination.
fn main() -> Result<(), Box<dyn std::error::Error>> {
    use std::{
        env, fs, io,
        process::{Command, Stdio},
    };
    run(
        env::var("SOURCE_SHA"),
        chrono_instructions::dispatch,
        |path| fs::read(path),
        |args| {
            let result = Command::new("git")
                .args(args)
                .stderr(Stdio::inherit())
                .output()?;
            Ok(GitResult {
                code: git_code(result.status.code()),
                stdout: String::from_utf8(result.stdout).map_err(io::Error::other)?,
            })
        },
        |name, bytes| fs::write(name, bytes),
    )
}
