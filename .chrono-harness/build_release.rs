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

enum Stage {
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

#[cfg_attr(verus_keep_ghost, verus_spec(status => ensures
    status == if missing { 127u8 } else { 126u8 },
))]
fn spawn_error(missing: bool) -> u8 {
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
// verus-boundary 9f74c94bdeef0a2b601eac13ec73e2e161354b13e78c653fad0701ba30d8c804 Execute the verified stage order through Command and filesystem operations.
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
    for stage in order() {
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
                while bytes.last() == Some(&b'\n') {
                    bytes.pop();
                }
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
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
// verus-boundary dd50d0f411b1dc244be277c48866da0822a9038e548aeea4be9ca565e2bf1388 Read environment and process observations, applying spawn_error on launch failures.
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
            if output.status.success() {
                Ok(output.stdout)
            } else {
                Err(output
                    .status
                    .code()
                    .unwrap_or_else(|| 128 + output.status.signal().unwrap_or(0))
                    as u8)
            }
        },
    );
    ExitCode::from(result.err().unwrap_or(0))
}
