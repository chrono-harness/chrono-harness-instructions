//! An opted-in host publishes events using its installed chrono-diagnostics.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The logging owner either reported the startup failure or left it to the caller.
pub(crate) enum StartupError<E> { Reported, Transport(E) }

/// The first complete --host-root pair wins. A trailing flag has no value.
pub(crate) fn host_value<'a, T, F: Fn(&'a T) -> bool>(
    args: &'a [T], flag: F,
) -> (out: Option<&'a T>)
    requires forall|a: &'a T| flag.requires((a,)),
    ensures match out {
        None => forall|i: int| 0 <= i && i + 1 < args.len() ==>
            #[trigger] flag.ensures((&args@[i],), false),
        Some(path) => exists|i: int| 0 <= i && i + 1 < args.len() && path == &args@[i + 1]
            && #[trigger] flag.ensures((&args@[i],), true)
            && forall|j: int| 0 <= j < i ==> #[trigger] flag.ensures((&args@[j],), false),
    },
{
    let mut i = 0usize;
    while i < args.len() && i + 1 < args.len()
        invariant
            i <= args.len(), forall|a: &'a T| flag.requires((a,)),
            forall|j: int| 0 <= j < i ==> #[trigger] flag.ensures((&args@[j],), false),
        decreases args.len() - i,
    {
        if flag(&args[i]) { return Some(&args[i + 1]); }
        i += 1;
    }
    None
}

/// Only a missing configuration permits independent execution.
pub(crate) fn configured<M, E, C, F: FnOnce(&E) -> bool, B: FnOnce() -> Result<C, E>>(
    metadata: Result<M, E>, missing: F, build: B,
) -> (out: Result<Option<C>, E>)
    requires
        forall|e: &E| missing.requires((e,)),
        metadata.is_ok() ==> build.requires(()),
    ensures match metadata {
        Ok(_) => match out {
            Ok(Some(c)) => build.ensures((), Ok::<C, E>(c)),
            Ok(None) => false,
            Err(e) => build.ensures((), Err::<C, E>(e)),
        },
        Err(e) => (missing.ensures((&e,), true) && out == Ok::<Option<C>, E>(None))
            || (missing.ensures((&e,), false) && out == Err::<Option<C>, E>(e)),
    },
{
    match metadata {
        Ok(_) => Ok(Some(build()?)),
        Err(error) => if missing(&error) { Ok(None) } else { Err(error) },
    }
}

/// A failed lookup or startup must never fall back to running the command alone.
pub(crate) fn dispatch_session<C, T, E, D: FnOnce() -> Result<T, E>,
    L: FnOnce(C) -> Result<T, E>>(
    command: Result<Option<C>, E>, standalone: D, logged: L,
) -> (out: Result<T, E>)
    requires
        command == Ok::<Option<C>, E>(None) ==> standalone.requires(()),
        forall|c: C| command == Ok::<Option<C>, E>(Some(c)) ==> logged.requires((c,)),
    ensures match command {
        Err(e) => out == Err::<T, E>(e),
        Ok(None) => standalone.ensures((), out),
        Ok(Some(c)) => logged.ensures((c,), out),
    },
{
    match command? {
        None => standalone(),
        Some(c) => logged(c),
    }
}

/// Only a whole line can acknowledge startup. Keep the decoder's own error.
pub(crate) fn ready_frame<'a, E, D: FnOnce(&'a [u8]) -> Result<bool, E>>(
    line: &'a [u8], decode: D,
) -> (out: Result<bool, E>)
    requires line.len() > 0 && line@[line.len() - 1] == 10u8 ==> decode.requires((line,)),
    ensures if line.len() == 0 || line@[line.len() - 1] != 10u8 {
        out == Ok(false)
    } else { decode.ensures((line,), out) },
{
    if line.len() == 0 || line[line.len() - 1] != b'\n' { return Ok(false); }
    decode(line)
}

/// Transfer the writer to the exit frame only after a successful diagnostic.
pub(crate) fn send_frames<'a, W, E, D: FnOnce(W, &'a str) -> Result<W, E>,
    F: FnOnce(W, u8) -> Result<(), E>>(
    input: W, message: &'a str, exit: u8, diagnostic: D, finish: F,
) -> (out: Result<(), E>)
    requires
        message@.len() > 0 ==> diagnostic.requires((input, message)),
        message@.len() == 0 ==> finish.requires((input, exit)),
        forall|w: W| message@.len() > 0 && diagnostic.ensures((input, message), Ok(w))
            ==> finish.requires((w, exit)),
    ensures if message@.len() == 0 {
        finish.ensures((input, exit), out)
    } else {
        (exists|e: E| diagnostic.ensures((input, message), Err(e)) && out == Err(e))
        || (exists|w: W| diagnostic.ensures((input, message), Ok(w))
            && finish.ensures((w, exit), out))
    },
{
    let writer = if message.is_empty() { input } else { diagnostic(input, message)? };
    finish(writer, exit)
}

/// Preserve stdout-first delivery and stop at the first failed stream.
pub(crate) fn write_streams<'a, 'b, O: FnOnce(&'a [u8]) -> bool, E: FnOnce(&'b [u8]) -> bool>(
    stdout: &'a [u8], stderr: &'b [u8], output: O, error: E,
) -> (ok: bool)
    requires output.requires((stdout,)), output.ensures((stdout,), true) ==> error.requires((stderr,)),
    ensures (output.ensures((stdout,), false) && !ok)
        || (output.ensures((stdout,), true) && error.ensures((stderr,), ok)),
{
    output(stdout) && error(stderr)
}

pub(crate) fn reported(status: Option<i32>) -> (handled: bool)
    ensures handled == (status == Some(2i32)),
{ matches!(status, Some(2)) }

/// The logging owner reports its own startup failure on status 2.
/// A failed wait cannot establish that the owner emitted a diagnostic.
pub(crate) enum Startup<E> { Reported, WaitFailed(E), Rejected(Option<i32>, E) }

pub(crate) fn startup_failure<E>(ready: E, joined: Result<Option<i32>, E>) -> (out: Startup<E>)
    ensures out == match joined {
        Err(e) => Startup::WaitFailed(e),
        Ok(status) => if status == Some(2i32) { Startup::Reported }
            else { Startup::Rejected(status, ready) },
    },
{
    match joined {
        Err(e) => Startup::WaitFailed(e),
        Ok(status) if reported(status) => Startup::Reported,
        Ok(status) => Startup::Rejected(status, ready),
    }
}

/// A completed logging session returns the business code or the owner's failure code.
pub fn session_exit(business: u8, status: Option<i32>) -> (exit: Option<u8>)
    ensures exit == if status == Some(business as i32) { Some(business) }
                    else if status == Some(2i32) { Some(2u8) } else { None },
{
    match status {
        Some(code) if code == business as i32 => Some(business),
        Some(2) => Some(2),
        _ => None,
    }
}

pub(crate) enum Delivery<E> { Transport(E), Unexpected(Option<i32>) }

/// The sender has already closed the pipe. Always join before returning,
/// including when the write itself failed. Keep the first transport error.
pub(crate) fn finish_session<E, W: FnOnce() -> Result<Option<i32>, E>>(
    business: u8, sent: Result<(), E>, wait: W,
) -> (out: Result<u8, Delivery<E>>)
    requires wait.requires(()),
    ensures exists|joined: Result<Option<i32>, E>| #[trigger] wait.ensures((), joined)
        && out == match sent {
            Err(e) => Err(Delivery::Transport(e)),
            Ok(()) => match joined {
                Err(e) => Err(Delivery::Transport(e)),
                Ok(status) => if status == Some(business as i32) { Ok(business) }
                    else if status == Some(2i32) { Ok(2u8) }
                    else { Err(Delivery::Unexpected(status)) },
            },
        },
{
    let joined = wait();
    assert(wait.ensures((), joined));
    if let Err(e) = sent { return Err(Delivery::Transport(e)); }
    match joined {
        Err(e) => Err(Delivery::Transport(e)),
        Ok(status) => match session_exit(business, status) {
            Some(code) => Ok(code),
            None => Err(Delivery::Unexpected(status)),
        },
    }
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;
#[cfg(not(verus_keep_ghost))]
mod native {
    use chrono_instructions::CliOutput;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io::{self, BufRead, BufReader, Read, Write};
    use std::path::Path;
    use std::process::{Command, Stdio};

    use serde_json::json;

    pub(crate) type StartError = super::StartupError<io::Error>;

    impl From<io::Error> for StartError {
        // verus-boundary 2d4748d3f9eaad4cf7d27fcdb31a1bd3ca93bb60a024f0a853df44f8abf2bc02 Convert io::Error into a transport diagnostic.
        fn from(error: io::Error) -> Self {
            Self::Transport(error)
        }
    }

    pub(crate) type Completed = (CliOutput, io::Result<u8>);

    // verus-boundary 76f22aa83c30c24b4eca5f7f679a84c74233b10eeb63102dd6b30ccb9fe53260 Supply OS flag comparisons and borrow the path selected by host_value.
    pub(crate) fn host(args: &[OsString]) -> &Path {
        super::host_value(args, |arg| arg == "--host-root").map_or(Path::new("."), Path::new)
    }

    // verus-boundary 5865ff65efdafc312a0048af742e5d77dabceae9d9381f22eb605ba902bcbabb Supply a bounded read and the Serde acknowledgement decoder to ready_frame.
    pub(crate) fn ready(reader: impl Read) -> io::Result<()> {
        let mut line = Vec::new();
        BufReader::new(reader)
            .take(256)
            .read_until(b'\n', &mut line)?;
        if super::ready_frame(&line, |bytes| {
            Ok::<_, io::Error>(
                serde_json::from_slice::<serde_json::Value>(bytes)? == json!({"ready": true}),
            )
        })? {
            Ok(())
        } else {
            Err(io::Error::other("chrono-diagnostics did not report ready"))
        }
    }

    // verus-boundary cb1637114bab47feef4ed4e6548c6b2bf5015663dafc84275eba5ebbe00320c8 Supply Serde JSON and newline writes to send_frames on the child pipe.
    pub(crate) fn complete(input: impl Write, message: &str, exit: u8) -> io::Result<()> {
        super::send_frames(
            input,
            message,
            exit,
            |mut pipe, text| {
                serde_json::to_writer(&mut pipe, &json!({"diagnostic": text.trim_end()}))?;
                pipe.write_all(b"\n")?;
                Ok(pipe)
            },
            |mut pipe, code| {
                serde_json::to_writer(&mut pipe, &json!({"exit_code": code}))?;
                pipe.write_all(b"\n")
            },
        )
    }

    // verus-boundary d28173b35771b24c56b3721bf7d9483433995eeb2030f11b47ca44c3e1a82166 Supply OS metadata, NotFound classification and command construction to configured.
    pub(crate) fn command(args: &[OsString], pid: u32) -> io::Result<Option<Command>> {
        let root = host(args);
        let metadata = fs::symlink_metadata(root.join(".chrono-harness/logging.json"));
        super::configured(
            metadata,
            |error| error.kind() == io::ErrorKind::NotFound,
            || {
                let operation = args.first().map_or(OsStr::new("help"), OsString::as_os_str);
                let mut command = Command::new("chrono-diagnostics");
                command
                    .arg("cli-events-v1")
                    .arg(root.canonicalize()?)
                    .arg("chrono-instructions")
                    .arg(operation.to_string_lossy().as_ref())
                    .arg(pid.to_string())
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::inherit());
                Ok(command)
            },
        )
    }

    // verus-boundary 1c7913baf07410ae435389fa17c15ddcf609edc9e6dc3b7303fb45c411df617a Own the pipes and render the startup_failure and finish_session results.
    pub(crate) fn communicate(
        input: impl Write,
        output: impl Read,
        wait: impl FnOnce() -> io::Result<Option<i32>>,
        work: impl FnOnce() -> CliOutput,
    ) -> Result<Completed, StartError> {
        if let Err(error) = ready(output) {
            drop(input);
            return match super::startup_failure(error, wait()) {
                super::Startup::Reported => Err(StartError::Reported),
                super::Startup::WaitFailed(error) => Err(error.into()),
                super::Startup::Rejected(status, error) => {
                    Err(io::Error::other(format!("chrono-diagnostics {status:?}: {error}")).into())
                }
            };
        }
        let result = work();
        // Close stdin before joining even if the diagnostic or terminal message cannot be sent.
        let sent = complete(input, &result.stderr, result.exit_code);
        let exit =
            super::finish_session(result.exit_code, sent, wait).map_err(|error| match error {
                super::Delivery::Transport(error) => error,
                super::Delivery::Unexpected(status) => {
                    io::Error::other(format!("unexpected chrono-diagnostics status {status:?}"))
                }
            });
        Ok((result, exit))
    }

    // verus-boundary 5c648fe7c574222846faaf8b7b690cd9a32bf81f9b4ab3f977eb2e19da2ab500 Provide dispatch_session with the host command and the child spawn and pipe adapters.
    pub(crate) fn run(args: &[OsString]) -> Result<Completed, StartError> {
        super::dispatch_session(
            command(args, std::process::id()).map_err(StartError::from),
            || {
                let result = chrono_instructions::dispatch(args);
                let exit = result.exit_code;
                Ok((result, Ok(exit)))
            },
            |mut command| {
                let mut child = command.spawn()?;
                let input = child.stdin.take().expect("requested stdin pipe");
                let output = child.stdout.take().expect("requested stdout pipe");
                communicate(
                    input,
                    output,
                    || child.wait().map(|s| s.code()),
                    || chrono_instructions::dispatch(args),
                )
            },
        )
    }

    /// Emergency output when the external logging process itself cannot be used.
    // verus-boundary dfea39de4df95f0b3e15640869998acd600fad130cd8dfe029338b9c80993629 Write a Serde diagnostic to the emergency stderr stream.
    pub(crate) fn diagnostic(mut sink: impl Write, code: &str, message: &str, exit: Option<u8>) {
        let row = json!({"schema":"chrono-log/v1","producer":"chrono-instructions","event":"runtime.logging_failed",
        "error":{"error":{"code":code,"message":message,"context":{"operation_exit_code":exit}}}});
        let _ = writeln!(sink, "{row}");
    }
}
