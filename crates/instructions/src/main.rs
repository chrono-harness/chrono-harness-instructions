#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::finish_cli;
#[cfg(not(verus_keep_ghost))]
use chrono_instructions::publication_decision::finish_cli;

verus! {
/// A transport failure retains its cause if command output could be delivered.
pub fn stream_result<E>(written: bool, session: Result<u8, E>, business: u8) -> (out: (u8, Option<E>))
    ensures out == if !written { (1u8, None) }
        else { match session { Ok(code) => (code, None), Err(e) => (2u8, Some(e)) } },
{
    match session {
        Ok(code) => finish_cli(written, None, code),
        Err(error) => finish_cli(written, Some(error), business),
    }
}

/// The logger may already have reported startup failure. Only emit our
/// own diagnostic if a transport failed and command output was not lost.
pub(crate) fn command_exit<T, E, W: FnOnce(T) -> (u8, bool)>(
    started: Result<(T, Result<u8, E>), log::StartupError<E>>, write: W,
) -> (out: (u8, Option<(&'static str, E, Option<u8>)>))
    requires match started { Ok((t, _)) => write.requires((t,)), Err(_) => true },
    ensures match started {
        Err(log::StartupError::Reported) => out == (2u8, None),
        Err(log::StartupError::Transport(e)) => out == (2u8, Some(("E_LOG_CONFIG", e, None))),
        Ok((result, session)) => exists|delivery:(u8, bool)| #[trigger] write.ensures((result,),delivery)
            && out == if !delivery.1 { (1u8,None) } else {
                match session {
                    Ok(code) => (code, None),
                    Err(e) => (2u8, Some(("E_LOG_WRITE", e, Some(delivery.0)))),
                }
            },
    },
{
    let (result, session) = match started {
        Err(log::StartupError::Reported) => return (2, None),
        Err(log::StartupError::Transport(e)) => return (2, Some(("E_LOG_CONFIG", e, None))),
        Ok(pair) => pair,
    };
    let delivery = write(result);
    assert(write.ensures((result,), delivery));
    let (exit, cause) = stream_result(delivery.1, session, delivery.0);
    match cause {
        None => (exit, None),
        Some(error) => (exit, Some(("E_LOG_WRITE", error, Some(delivery.0)))),
    }
}
}

#[cfg(verus_keep_ghost)]
use super::runtime_log as log;
#[cfg(not(verus_keep_ghost))]
use std::io::{self, Write};
#[cfg(not(verus_keep_ghost))]
use std::process::ExitCode;

#[cfg(not(verus_keep_ghost))]
#[path = "log.rs"]
pub(crate) mod log;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9870e704a7799df5bb2993d17d6faacc524c27aa9e7819e072df3c3aadafb666 Supply the command's bytes and stream observations to command_exit and render the selected emergency record.
pub(crate) fn deliver(
    started: Result<log::Completed, log::StartError>,
    mut stdout: impl Write,
    mut stderr: impl Write,
) -> ExitCode {
    let (exit, diagnostic) = command_exit(started, |result| {
        let written = log::write_streams(
            result.stdout.as_bytes(),
            result.stderr.as_bytes(),
            |bytes| stdout.write_all(bytes).is_ok(),
            |bytes| stderr.write_all(bytes).is_ok(),
        );
        (result.exit_code, written)
    });
    if let Some((code, error, business)) = diagnostic {
        log::diagnostic(stderr, code, &error.to_string(), business);
    }
    ExitCode::from(exit)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 16c15b63768b99dafdfac185dcdde220bac31ed01188ef69032830303a1f0c1a Supply OS arguments and the process output streams to the session and delivery adapters.
fn main() -> ExitCode {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    deliver(log::run(&args), io::stdout().lock(), io::stderr().lock())
}
