//! Shared by the distribution command and the registered rule selection proof.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::{OsStr, OsString},
    fs,
    os::unix::{ffi::OsStringExt, process::ExitStatusExt},
    process::{Command, ExitCode, Stdio},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) enum Stage {
    Compile,
    Help,
    Create,
    Sync,
    Read,
    Observe,
    Copy,
}

#[cfg_attr(verus_keep_ghost, verus_spec(s => ensures
    s[0] == Stage::Compile, s[1] == Stage::Help, s[2] == Stage::Create,
    s[3] == Stage::Sync, s[4] == Stage::Read, s[5] == Stage::Observe,
    s[6] == Stage::Copy,
))]
fn order() -> [Stage; 7] {
    use Stage::*;
    [Compile, Help, Create, Sync, Read, Observe, Copy]
}

// Run the fixed release plan. A failure must be the result of a stage
// whose predecessors all succeeded.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|s: Stage| step.requires((s,)),
    ensures
        (out.is_err() && step.ensures((Stage::Compile,), out)) ||
        (step.ensures((Stage::Compile,), Ok(())) && (
        (out.is_err() && step.ensures((Stage::Help,), out)) ||
        (step.ensures((Stage::Help,), Ok(())) && (
        (out.is_err() && step.ensures((Stage::Create,), out)) ||
        (step.ensures((Stage::Create,), Ok(())) && (
        (out.is_err() && step.ensures((Stage::Sync,), out)) ||
        (step.ensures((Stage::Sync,), Ok(())) && (
        (out.is_err() && step.ensures((Stage::Read,), out)) ||
        (step.ensures((Stage::Read,), Ok(())) && (
        (out.is_err() && step.ensures((Stage::Observe,), out)) ||
        (step.ensures((Stage::Observe,), Ok(())) &&
         step.ensures((Stage::Copy,), out)))))))))))),
))]
pub(crate) fn execute<F: Fn(Stage) -> Result<(), u8>>(step: F) -> Result<(), u8> {
    let [compile, help, create, sync, read, observe, copy] = order();
    step(compile)?;
    step(help)?;
    step(create)?;
    step(sync)?;
    step(read)?;
    step(observe)?;
    step(copy)
}

// Command substitution strips all trailing LF bytes, and nothing else.
#[cfg(verus_keep_ghost)]
verus! {
spec fn suffix(bytes: &[u8], n: usize) -> bool {
    n <= bytes.len() && forall|j:int| n <= j < bytes.len() ==> bytes@[j] == 10u8
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n <= bytes.len(),
    n > 0 ==> bytes@[n - 1] != 10u8,
    forall|j:int| n <= j < bytes.len() ==> bytes@[j] == 10u8,
))]
pub(crate) fn link_len(bytes: &[u8]) -> usize {
    let mut n = bytes.len();
    while n > 0 && bytes[n - 1] == 10u8 {
        #[cfg(verus_keep_ghost_body)]
        invariant([suffix(bytes, n)]);
        #[cfg(verus_keep_ghost_body)]
        decreases((n,));
        n -= 1;
    }
    n
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    match code {
        Some(c) => if c == 0 { out == Ok(stdout) } else { out == Err(c as u8) },
        None => match signal {
            Some(s) => out == Err((128 + s) as u8),
            None => out == Err(128u8),
        },
    },
))]
pub(crate) fn child_result(
    code: Option<i32>,
    signal: Option<i32>,
    stdout: Vec<u8>,
) -> Result<Vec<u8>, u8> {
    match code {
        Some(0) => Ok(stdout),
        Some(c) => Err(c as u8),
        None => match signal {
            Some(s) => Err((128i64 + s as i64) as u8),
            None => Err(128),
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    match result { Ok(()) => code == 0, Err(e) => code == e },
))]
pub(crate) fn exit_code(result: Result<(), u8>) -> u8 {
    match result {
        Ok(()) => 0,
        Err(e) => e,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(status => ensures
    status == if missing { 127u8 } else { 126u8 },
))]
pub(crate) fn spawn_error(missing: bool) -> u8 {
    if missing { 127 } else { 126 }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 578fc465a13bb5576117146593127aa9177ec317f84bd6419488490bf66fce3e Append to the platform's non-UTF8 OsString.
fn append(base: &OsStr, suffix: &str) -> OsString {
    let mut name = base.to_owned();
    name.push(suffix);
    name
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cb2bcad0ada40a9ea630e3bd7bca9d45ed81995abf04c027aa39b187d4e0bfce Adapt each execute callback to commands and filesystem writes, truncating readlink output at link_len.
pub fn build(
    entry: &OsStr,
    platform: &OsStr,
    dist: &OsStr,
    target_dir: Option<OsString>,
    temp: Option<OsString>,
    mut invoke: impl FnMut(&mut Command, bool) -> Result<Vec<u8>, u8>,
) -> Result<(), u8> {
    let missing = |line, name| {
        eprintln!(
            "{}: line {line}: {name}: unbound variable",
            entry.to_string_lossy()
        );
        1u8
    };
    let mut binary = OsString::new();
    let mut host = OsString::new();
    let mut guide = OsString::new();
    let mut link = OsString::new();
    let perform = std::cell::RefCell::new(|stage| -> Result<(), u8> {
        match stage {
            Stage::Compile => {
                invoke(
                    Command::new("cargo").args([
                        "build",
                        "--release",
                        "--locked",
                        "--manifest-path",
                        "crates/instructions/Cargo.toml",
                    ]),
                    false,
                )?;
            }
            Stage::Help => {
                binary = append(
                    target_dir
                        .as_deref()
                        .ok_or_else(|| missing(7, "CARGO_TARGET_DIR"))?,
                    "/release/chrono-instructions",
                );
                invoke(Command::new(&binary).arg("--help"), false)?;
            }
            Stage::Create => {
                host = append(
                    temp.as_deref().ok_or_else(|| missing(9, "RUNNER_TEMP"))?,
                    "/guide",
                );
                guide = append(&host, "/AGENTS.md");
                invoke(
                    Command::new("mkdir")
                        .arg("-p")
                        .arg(append(&host, "/.chrono-harness")),
                    false,
                )?;
                for (line, suffix, contents) in [
                    (11, "/.chrono-harness/rules.json", "{\"mode\":\"off\"}\n"),
                    (12, "/CLAUDE.md", "Local setup.\n"),
                ] {
                    let path = append(&host, suffix);
                    fs::write(&path, contents).map_err(|e| {
                        eprintln!(
                            "{}: line {line}: {}: {e}",
                            entry.to_string_lossy(),
                            path.to_string_lossy()
                        );
                        1u8
                    })?;
                }
            }
            Stage::Sync => {
                invoke(
                    Command::new(&binary)
                        .args(["sync-rules", "--host-root"])
                        .arg(&host),
                    false,
                )?;
            }
            Stage::Read => {
                let mut bytes = invoke(Command::new("readlink").arg(&guide), true)?;
                bytes.truncate(link_len(&bytes));
                link = OsString::from_vec(bytes);
            }
            Stage::Observe => {
                invoke(
                    Command::new("cargo")
                        .args([
                            "run",
                            "--quiet",
                            "--locked",
                            "--release",
                            "--manifest-path",
                            "crates/instructions-tests/Cargo.toml",
                            "--example",
                            "release_observation",
                            "--",
                        ])
                        .arg(&link)
                        .arg(&guide),
                    false,
                )?;
            }
            Stage::Copy => {
                let mut artifact = append(dist, "/chrono-instructions-");
                artifact.push(platform);
                invoke(Command::new("cp").arg(&binary).arg(artifact), false)?;
            }
        }
        Ok(())
    });
    execute(|stage| perform.borrow_mut()(stage))
}

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
// verus-boundary 902254b053c963ae5258f89c7cb4199d9b00083167fcaa5c0b646ce7f17c5b78 Supply environment, stdio and OS status to spawn_error, child_result and exit_code.
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().collect();
    let result = build(
        &args[1],
        &args[2],
        &args[3],
        std::env::var_os("CARGO_TARGET_DIR"),
        std::env::var_os("RUNNER_TEMP"),
        |command, capture| {
            let output = command
                .stdin(Stdio::inherit())
                .stderr(Stdio::inherit())
                .stdout(if capture {
                    Stdio::piped()
                } else {
                    Stdio::inherit()
                })
                .output()
                .map_err(|e| {
                    eprintln!("{}: {e}", command.get_program().to_string_lossy());
                    spawn_error(e.kind() == std::io::ErrorKind::NotFound)
                })?;
            child_result(output.status.code(), output.status.signal(), output.stdout)
        },
    );
    ExitCode::from(exit_code(result))
}
