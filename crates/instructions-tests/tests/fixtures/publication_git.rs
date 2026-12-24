//! Rust Git substitute for the first publication observation in an isolated PATH.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn observes_dev(args: &[String]) -> (valid: bool)
    ensures valid == (args.len() == 3 && args@[0]@ == "ls-remote"@
        && args@[1]@ == "origin"@ && args@[2]@ == "refs/heads/dev"@),
{
    args.len() == 3 && args[0] == "ls-remote".to_string()
        && args[1] == "origin".to_string() && args[2] == "refs/heads/dev".to_string()
}
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    use std::io::{Read, Write};

    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(observes_dev(&args), "unexpected arguments: {args:?}");
    assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
    std::fs::File::create_new("observed").unwrap();
    eprintln!("fixture: observed dev");
    match std::env::var("REPLY").unwrap().as_str() {
        "stale" => println!("other\trefs/heads/dev"),
        "failed" => std::process::exit(37),
        "invalid" => std::io::stdout().write_all(&[0xff]).unwrap(),
        "signal" => {
            // SAFETY: raise targets only this disposable fixture process.
            unsafe { libc::raise(libc::SIGTERM) };
            panic!("signal did not terminate the fixture");
        }
        _ => panic!("unexpected fixture request"),
    }
}
