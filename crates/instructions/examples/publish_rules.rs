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
}

#[cfg(not(verus_keep_ghost))]
mod host {
    use super::{PublicationBase, publication_base, staged_change};
    use std::{env, fs, io, path::Path, process::Command};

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

    // verus-boundary 728e563890589f5f5bf647a08d2bcf9386d4466a8961fec86c8414bb7f0c9e3d Issue Git commands and stage files using current_source, publication_base and staged_change.
    pub fn publish(
        source: &str,
        mut git: impl FnMut(&[&str]) -> io::Result<GitResult>,
        stage: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<()> {
        let dev = git(&["ls-remote", "origin", DEV])?.checked()?;
        let current = super::current_source(dev.split_ascii_whitespace().next(), source);
        // A stale event must not depend on the state of the publication branch.
        let published = current
            && !git(&["ls-remote", "--heads", "origin", PUBLISHED])?
                .checked()?
                .is_empty();
        match publication_base(current, published) {
            PublicationBase::Stale => return Ok(()),
            PublicationBase::First => {
                git(&["switch", "--orphan", "published-rules"])?.checked()?;
            }
            PublicationBase::Existing => {
                git(&["fetch", "--no-tags", "--depth=1", "origin", PUBLISHED])?.checked()?;
                git(&["switch", "--detach", "FETCH_HEAD"])?.checked()?;
            }
        }
        stage()?;
        git(&["add", "--", FILES[0], FILES[1], FILES[2], FILES[3]])?.checked()?;
        let diff = git(&["diff", "--cached", "--quiet"])?;
        match staged_change(diff.code) {
            Some(false) => return Ok(()),
            None => {
                diff.checked()?;
            }
            Some(true) => {}
        }
        git(&[
            "-c",
            "user.name=github-actions",
            "-c",
            "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit",
            "-m",
            &format!("Publish rules from {source}"),
        ])?
        .checked()?;
        git(&["push", "origin", "HEAD:refs/heads/published-rules"])?.checked()?;
        Ok(())
    }

    // verus-boundary aba53c6fa3eccd54742391e7b570a8d515c48ded6c57e646bc761bf6b5da7025 Read the CI environment and execute the release Git and filesystem adapters.
    pub fn run() -> Result<(), Box<dyn std::error::Error>> {
        use std::process::Stdio;
        let source = env::var("SOURCE_SHA")?;
        let rules = chrono_instructions::dispatch(&["publish-rules".into()]);
        if rules.exit_code != 0 {
            return Err(rules.stderr.into());
        }
        let english = chrono_instructions::dispatch(&[
            "publish-rules".into(),
            "--locale".into(),
            "en".into(),
        ]);
        if english.exit_code != 0 {
            return Err(english.stderr.into());
        }
        let licenses = Path::new("docs/licenses");
        let attribution = fs::read(licenses.join(FILES[1]))?;
        let license = fs::read(licenses.join(FILES[2]))?;
        publish(
            &source,
            |args| {
                let result = Command::new("git")
                    .args(args)
                    .stderr(Stdio::inherit())
                    .output()?;
                Ok(GitResult {
                    code: result.status.code().unwrap_or(-1),
                    stdout: String::from_utf8(result.stdout).map_err(io::Error::other)?,
                })
            },
            || {
                fs::write(FILES[0], rules.stdout)?;
                fs::write(FILES[3], english.stdout)?;
                fs::write(FILES[1], attribution)?;
                fs::write(FILES[2], license)
            },
        )?;
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub use host::{GitResult, publish};
#[cfg(not(verus_keep_ghost))]
// verus-boundary 163f964d4bca804ebc47043753ee1476aee837fb304da0528be8b7d32cf68699 Report publish failures through Rust's process termination interface.
fn main() -> Result<(), Box<dyn std::error::Error>> {
    host::run()
}
