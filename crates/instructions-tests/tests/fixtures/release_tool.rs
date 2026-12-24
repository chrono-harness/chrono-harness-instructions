//! Only the isolated release test points its tool names at this binary.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn observed_target(actual: &[u8]) -> (ok: bool)
    ensures ok == (actual@ =~= seq![255u8, 10u8, 13u8]),
{
    actual.len() == 3 && actual[0] == 255 && actual[1] == 10 && actual[2] == 13
}
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    use std::{
        env, fs,
        io::{Read, Write},
        os::unix::ffi::OsStrExt,
        path::Path,
        process,
    };

    let argv: Vec<_> = env::args_os().collect();
    let args = &argv[1..];
    let tool = Path::new(&argv[0]).file_name().unwrap().to_str().unwrap();
    let name = match (tool, args.first().unwrap().to_str().unwrap()) {
        ("cargo", "build") => {
            assert_eq!(
                args,
                [
                    "build",
                    "--release",
                    "--locked",
                    "--manifest-path",
                    "crates/instructions/Cargo.toml"
                ]
            );
            let mut bytes = Vec::new();
            std::io::stdin().read_to_end(&mut bytes).unwrap();
            assert_eq!(bytes, b"input");
            println!("compiled");
            std::io::stdout().flush().unwrap();
            match env::var("REPLY").unwrap().as_str() {
                "code" => {
                    eprintln!("compile failed");
                    process::exit(37);
                }
                "signal" => {
                    eprintln!("terminated");
                    // SAFETY: signal only this disposable Rust substitute.
                    unsafe { libc::raise(libc::SIGTERM) };
                    panic!("fixture survived SIGTERM");
                }
                _ => "compile",
            }
        }
        ("chrono-instructions", "--help") if args.len() == 1 => "help",
        ("mkdir", "-p") => {
            assert_eq!(args, ["-p", "tmp/guide/.chrono-harness"]);
            fs::create_dir_all(&args[1]).unwrap();
            "mkdir"
        }
        ("chrono-instructions", "sync-rules") => {
            assert_eq!(args, ["sync-rules", "--host-root", "tmp/guide"]);
            assert_eq!(fs::read("tmp/guide/CLAUDE.md").unwrap(), b"Local setup.\n");
            "sync"
        }
        ("readlink", "tmp/guide/AGENTS.md") if args.len() == 1 => {
            std::io::stdout().write_all(b"\xff\n\r\n\n").unwrap();
            "readlink"
        }
        ("cargo", "run") => {
            assert_eq!(args.len(), 11);
            assert_eq!(
                &args[..9],
                [
                    "run",
                    "--quiet",
                    "--locked",
                    "--release",
                    "--manifest-path",
                    "crates/instructions-tests/Cargo.toml",
                    "--example",
                    "release_observation",
                    "--",
                ]
            );
            assert!(observed_target(args[9].as_bytes()));
            assert_eq!(args[10], "tmp/guide/AGENTS.md");
            "observe"
        }
        ("cp", "target dir/release/chrono-instructions") => {
            assert_eq!(args.len(), 2);
            assert_eq!(args[1], "dist dir/chrono-instructions-macos-aarch64");
            "copy"
        }
        _ => panic!("unexpected command: {argv:?}"),
    };
    eprintln!("{name}");
}
