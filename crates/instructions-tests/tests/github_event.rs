#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy::{CapturedFields, Version, read_fields};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
fn valid_v6_capture_retains_its_machine(machine: &str, session: &str, parent: &str, task: &str, event: &str)
    requires
        session.spec_bytes() != parent.spec_bytes(), session.spec_bytes() != task.spec_bytes(),
        session.spec_bytes() != event.spec_bytes(), parent.spec_bytes() != task.spec_bytes(),
        parent.spec_bytes() != event.spec_bytes(), task.spec_bytes() != event.spec_bytes(),
{
    let capture = CapturedFields {
        fields: ["agent", session, parent, task, event, "review", "succeeded", "self"],
        model: "unknown", machine, closing: Some(event),
    };
    match read_fields(Version::V6, Some(capture)) {
        Ok(parsed) => { assert(parsed.machine == machine); }
        Err(_) => { assert(false); }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_instructions::github_event::{ReportedEvent, format, parse};

#[cfg(not(verus_keep_ghost))]
fn sample() -> ReportedEvent {
    serde_json::from_str(r#"{"machine":"build-a","agent":"codex/root/sub_task","session":"058ca5a5-1923-4ec4-8cf6-74a1694a510d","parent":"bf49786f-66b2-4f31-929b-1be2b859c64d","task":"a1000000-0000-4000-8000-000000000000","event":"e1000000-0000-4000-b000-000000000000","action":"ci.wait","state":"waiting","target":"org/repo/run/12/attempt/2"}"#).unwrap()
}
#[test]
fn roundtrip_raw_body_with_optional_single_terminator() {
    let event = sample();
    let line = format(&event).unwrap();
    for separator in ["\n", "\r\n"] {
        let line = line.replace('\n', separator);
        for ending in ["", separator] {
            assert_eq!(
                parse(&format!("done{separator}{separator}{line}{ending}")).unwrap(),
                event
            );
        }
    }
    assert_eq!(parse(&line).unwrap(), event);
}
#[test]
fn ignores_markdown_examples_and_rejects_ambiguous_or_nonterminal_frames() {
    let event = sample();
    let line = format(&event).unwrap();
    let quote = line
        .lines()
        .map(|row| format!("> > {row}"))
        .collect::<Vec<_>>()
        .join("\n");
    let indented = line
        .lines()
        .map(|row| format!("    {row}"))
        .collect::<Vec<_>>()
        .join("\n");
    for sample in [
        quote,
        indented,
        format!("~~~\n{line}\n~~~"),
        format!("<pre>\n{line}\n</pre>"),
    ] {
        assert!(parse(&sample).is_err(), "{sample}");
        assert_eq!(
            parse(&format!("{sample}\n\n{line}")).unwrap(),
            event,
            "{sample}"
        );
    }
    for invalid in [
        format!("message\n{line}"),
        format!("```\n\n{line}"),
        format!("<!--\n\n{line}"),
        format!("{line}\n\n{line}"),
        format!("{line}\nmore"),
        format!("{line}\n\n"),
        format!("{line} "),
        format!(" {line}"),
        line.replace(":v6 ", ":v5 "),
        line.replace("**Agent**", "**Аgent**"),
        line.replace("ci.wait", "ciXwait"),
        line.replace("**state**", "**State**"),
        line.replace(" · ", " | "),
        line.replace(
            "<!-- /chrono-agent:v6 event=e1",
            "<!-- /chrono-agent:v6 event=a1",
        ),
        line.replacen("e1000000", "f1000000", 1),
        line.split_once('\n').unwrap().1.to_string(),
        line.rsplit_once('\n').unwrap().0.to_string(),
        format!("<!-- chrono-agent:v4 bad -->\n\n{line}"),
        format!("{line}\rX"),
        format!(
            "- one\n\n{}",
            line.lines()
                .map(|row| format!("  {row}"))
                .collect::<Vec<_>>()
                .join("\n")
        ),
        line.replace(
            "parent=bf49786f-66b2-4f31-929b-1be2b859c64d",
            "parent=058ca5a5-1923-4ec4-8cf6-74a1694a510d",
        ),
    ] {
        if invalid != line {
            assert!(parse(&invalid).is_err(), "{invalid}");
        }
    }
}
#[test]
fn validates_targets_ids_and_emitted_fields() {
    let mut e = sample();
    for target in [
        "self",
        "task/a1000000-0000-4000-8000-000000000000",
        "org/repo#1",
        "org/repo/tag/v0.1.0-alpha.4",
        "org/repo@0123456789012345678901234567890123456789",
        "org/repo/run/1",
    ] {
        e.fields.target = target.into();
        assert_eq!(parse(&format(&e).unwrap()).unwrap(), e);
    }
    for target in [
        "org/repo#0",
        "org/repo/run/1/attempt/0",
        "self\n",
        "https://example.org",
        "org/repo/tag/无",
    ] {
        e.fields.target = target.into();
        assert!(format(&e).is_err());
    }
    e = sample();
    e.fields.session = e.fields.session.replace("4ec4", "7ec4");
    e.fields.parent = "run_parent.2".into();
    assert_eq!(parse(&format(&e).unwrap()).unwrap(), e);
    e.fields.session = "thread_A1:node/42".into();
    assert_eq!(parse(&format(&e).unwrap()).unwrap(), e);
    for invalid in ["", "-", "x\ny", "a`b", "x -->", "two words"] {
        e.fields.session = invalid.into();
        assert!(format(&e).is_err());
        e.fields.session = "run_X".into();
        if invalid != "-" {
            e.fields.parent = invalid.into();
            assert!(format(&e).is_err());
        }
        e.fields.parent = "-".into();
    }
    e.fields.task = "not-a-task-uuid".into();
    assert!(format(&e).is_err());
    e = sample();
    e.fields.event = e.fields.task.clone();
    assert!(format(&e).is_err());
}

#[test]
fn public_v2_events_remain_readable_and_mixed_records_are_ambiguous() {
    let mut e = sample();
    e.machine = "unknown".into();
    let old = format!(
        "CHRONO_AGENT_BEGIN_082981f29eb429599bac65802d2f5465 v=2 agent={} session={} parent={} task={} event={} action={} state={} target={} CHRONO_AGENT_END_94f7082e08249c1b16af162e9625946a",
        e.fields.agent,
        e.fields.session,
        e.fields.parent,
        e.fields.task,
        e.fields.event,
        e.fields.action,
        e.fields.state,
        e.fields.target
    );
    assert_eq!(
        parse(&format!("existing report\r\n\r\n{old}\r\n")).unwrap(),
        e
    );
    let new = format(&e).unwrap();
    assert!(parse(&format!("{old}\n\n{new}")).is_err());
    assert!(parse(&format!("{new}\n\n{old}")).is_err());
    assert_eq!(
        parse(&format!("prose\n{old}\n\n{new}")).unwrap_err(),
        "unknown: expected one final top-level event"
    );
    assert_eq!(parse(&format!("> prose\n> {old}\n\n{new}")).unwrap(), e);
}

#[test]
fn markdown_errors_precede_the_final_separator_check() {
    let event = sample();
    let frame = format(&event).unwrap();
    let conflict = frame.replacen(&event.fields.event, &event.fields.task, 1);
    assert_eq!(
        parse(&format!("note\n{frame}")).unwrap_err(),
        "unknown: missing blank separator"
    );
    assert!(
        parse(&format!("note\n{conflict}"))
            .unwrap_err()
            .contains("opening and closing")
    );
    assert_eq!(
        parse(&format!("note\n{conflict}\n\nmore")).unwrap_err(),
        "unknown: expected a top-level visible event summary"
    );
    assert_eq!(
        parse(&format!("note\r\n{conflict}\r")).unwrap_err(),
        "unknown: bare carriage return"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn ordinary_conversions_stop_at_the_first_read_decode_or_render_error() {
    use chrono_instructions::github_event::command_with;
    use std::io::{self, Read};

    struct LateError;
    impl Read for LateError {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("late stdin failure"))
        }
    }
    let event = sample();
    let frame = format(&event).unwrap();
    let json = serde_json::to_string(&event).unwrap();
    let no_lookup = || panic!("unexpected machine lookup");
    let encode = |e: &ReportedEvent| serde_json::to_string(e).map_err(|err| err.to_string());
    for (op, input, output) in [
        ("event-read", &frame, &json),
        ("event-format", &json, &frame),
    ] {
        assert_eq!(
            command_with(op, input.as_bytes(), no_lookup, encode),
            Ok(format!("{output}\n"))
        );
        let late = input.as_bytes().chain(LateError);
        assert_eq!(
            command_with(op, late, no_lookup, encode),
            Err("late stdin failure".into()),
            "{op}"
        );
    }
    assert_eq!(
        command_with("event-read", "bad".as_bytes(), no_lookup, |_| panic!(
            "encoded invalid event"
        )),
        Err("unknown: expected one final top-level event".into())
    );
    assert_eq!(
        command_with("event-read", frame.as_bytes(), no_lookup, |e| {
            assert_eq!(e, &event);
            Err("encode failure".into())
        }),
        Err("encode failure".into())
    );
    let invalid = json.replace("build-a", "BAD");
    let no_encode = |_: &ReportedEvent| panic!("unexpected JSON encoding");
    assert!(
        command_with("event-format", invalid.as_bytes(), no_lookup, no_encode)
            .unwrap_err()
            .starts_with("invalid machine name")
    );
    assert!(
        command_with("event-format", &b"{"[..], no_lookup, no_encode)
            .unwrap_err()
            .contains("EOF")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn machine_and_regex_never_consume_stdin() {
    use chrono_instructions::github_event::{PATTERN, command_with};
    struct NoInput;
    impl std::io::Read for NoInput {
        fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
            panic!("unexpected read")
        }
    }
    let no_encode = |_: &ReportedEvent| panic!("unexpected JSON encoding");
    assert_eq!(
        command_with(
            "event-regex",
            NoInput,
            || panic!("unexpected lookup"),
            no_encode
        ),
        Ok(PATTERN.to_string())
    );
    assert_eq!(
        command_with("machine", NoInput, || Ok("build-a".into()), no_encode),
        Ok("build-a\n".into())
    );
    assert_eq!(
        command_with(
            "machine",
            NoInput,
            || Err("lookup failed".into()),
            no_encode
        ),
        Err("lookup failed".into())
    );
}

#[cfg(verus_keep_ghost)]
verus! {
fn nested_blocks_preserve_the_previous_paragraph(a: &[u8], b: &[u8]) {
    use super::layout::*;
    let mut depth = 0usize;
    let mut last = None;
    let first = observe(&mut depth, &mut last, Block::Paragraph, 2, a);
    let nested = observe(&mut depth, &mut last, Block::Html, 3, b);
    let _ = observe(&mut depth, &mut last, Block::End, 4, b);
    let _ = observe(&mut depth, &mut last, Block::Paragraph, 5, b);
    assert(first == Some(Block::Paragraph) && nested == Some(Block::Other));
    assert(last == Some((2usize, a)) && depth == 2);
    let _ = observe(&mut depth, &mut last, Block::End, 6, b);
    let _ = observe(&mut depth, &mut last, Block::End, 7, a);
    let _ = observe(&mut depth, &mut last, Block::Paragraph, 8, b);
    assert(last == Some((8usize, b)) && depth == 1);
    let mut markers = Vec::new();
    record(&mut markers, Some(Marker::Opening(0)));
    record(&mut markers, None);
    record(&mut markers, Some(Marker::Closing(10)));
    let frame = select_frame(&markers);
    assert(frame == Frame::Framed(0,10));
}

fn conversion_errors_survive_later_failures(error: String) {
    use super::layout::*;
    proof { reveal_strlit("event-read"); reveal_strlit("machine"); reveal_strlit("event-regex"); }
    let early = ordinary("event-read", "", || Ok(String::new()),
        || -> (r: Result<String,String>) ensures r == Err::<String,String>(error), { Err(error) },
        |s:String| Ok(s), |s:String| Ok(s));
    assert(early == Err::<String,String>(error));
    let invalid = render_event(Err::<u8,u8>(7), |_| Err(9u8));
    assert(invalid == Err::<String,u8>(7));
    let failed = render_event(Ok::<u8,u8>(8), |n:u8| -> (r: Result<String,u8>)
        ensures r == Err::<String,u8>(n), { Err(n) });
    assert(failed == Err::<String,u8>(8));
}
}

#[test]
fn visible_identity_follows_each_event_across_models_and_sessions() {
    let base = serde_json::to_value(sample()).unwrap();
    let mut next = base.clone();
    for (session, model, event) in [
        (
            "058ca5a5-1923-4ec4-8cf6-74a1694a510d",
            "gpt-5.4",
            "11111111-1111-4111-8111-111111111111",
        ),
        (
            "058ca5a5-1923-4ec4-8cf6-74a1694a510d",
            "claude-opus-4-6",
            "22222222-2222-4222-8222-222222222222",
        ),
        (
            "33333333-3333-4333-8333-333333333333",
            "openrouter/Anthropic.Claude:beta",
            "44444444-4444-4444-8444-444444444444",
        ),
    ] {
        next["session"] = session.into();
        next["model"] = model.into();
        next["event"] = event.into();
        let record = serde_json::from_value(next.clone()).unwrap();
        let frame = format(&record).unwrap();
        let lines: Vec<_> = frame.lines().collect();
        assert_eq!(lines.len(), 3);
        assert_eq!(
            lines[1],
            std::format!(
                "**Agent** `codex/root/sub_task` · **session** `{session}` · **model** `{model}` · **action** `ci.wait` · **state** `waiting` · **target** `org/repo/run/12/attempt/2` · **machine** `build-a`"
            )
        );
        assert_eq!(serde_json::to_value(parse(&frame).unwrap()).unwrap(), next);
        assert_eq!(next["task"], base["task"]);
    }
    for model in ["", "GPT 5", "x`x", "x\ny", "x<!--y"] {
        next["model"] = model.into();
        let record = serde_json::from_value(next.clone()).unwrap();
        assert!(format(&record).is_err());
    }
}

#[test]
fn v3_read_preserves_its_correlations_and_uses_unknown_for_the_unrecorded_model() {
    let mut event = sample();
    event.machine = "unknown".into();
    let old = std::format!(
        "<!-- chrono-agent:v3 event={id} session={} parent={} task={} -->\n**Agent** `{}` · **action** `{}` · **state** `{}` · **target** `{}`\n<!-- /chrono-agent:v3 event={id} -->",
        event.fields.session,
        event.fields.parent,
        event.fields.task,
        event.fields.agent,
        event.fields.action,
        event.fields.state,
        event.fields.target,
        id = event.fields.event
    );
    for altered in [
        old.replacen(":v3 ", ":v30 ", 1),
        old.replacen(":v3 ", ":v4 ", 1),
    ] {
        assert_eq!(parse(&altered).unwrap_err(), "unknown: malformed v4 frame");
    }
    assert_eq!(
        parse(&old.replacen(" event=", " X=", 1)).unwrap_err(),
        "unknown: malformed v3 frame"
    );
    let parsed = parse(&old).unwrap();
    assert_eq!(serde_json::to_value(&parsed).unwrap()["model"], "unknown");
    assert_eq!(parsed, event);
    let new = format(&event).unwrap();
    assert!(new.contains("**model** `unknown`"));
    assert!(parse(&std::format!("{old}\n\n{new}")).is_err());
    assert!(parse(&std::format!("{new}\n\n{old}")).is_err());
}

#[test]
fn raw_event_reader_checks_every_captured_identity() {
    let sample = sample();
    let wire = format(&sample).unwrap();
    let ids = [
        &sample.fields.session,
        &sample.fields.parent,
        &sample.fields.task,
        &sample.fields.event,
    ];
    for (i, a) in ids.iter().enumerate() {
        for b in &ids[i + 1..] {
            let collision = wire.replace(b.as_str(), a.as_str());
            let message = parse(&collision).unwrap_err();
            assert!(message.contains("independent IDs"), "{message}");
        }
    }
    let wrong_end = wire.replace(
        &std::format!("<!-- /chrono-agent:v6 event={}", sample.fields.event),
        &std::format!("<!-- /chrono-agent:v6 event={}", sample.fields.task),
    );
    assert!(
        parse(&wrong_end)
            .unwrap_err()
            .contains("opening and closing")
    );
    assert_eq!(parse(&wire).unwrap(), sample);
}

#[test]
fn ordinary_event_reports_the_origin_machine_in_the_visible_summary_and_json() {
    let mut input = serde_json::to_value(sample()).unwrap();
    for machine in ["build-a", "build-b"] {
        input["machine"] = machine.into();
        let frame = format(&serde_json::from_value(input.clone()).unwrap()).unwrap();
        assert!(
            frame
                .lines()
                .nth(1)
                .unwrap()
                .contains(&format!("**machine** `{machine}`"))
        );
        assert_eq!(serde_json::to_value(parse(&frame).unwrap()).unwrap(), input);
    }
}

#[test]
fn omitted_machine_round_trips_as_a_stable_pseudonym_across_sessions() {
    let mut input = serde_json::to_value(sample()).unwrap();
    input.as_object_mut().unwrap().remove("machine");
    let first: ReportedEvent = serde_json::from_value(input.clone()).unwrap();
    let preview = chrono_instructions::dispatch(&["machine".into()]);
    assert_eq!(preview.exit_code, 0);
    assert_eq!(preview.stdout, format!("{}\n", first.machine));
    assert!(preview.stderr.is_empty());
    assert_eq!(parse(&format(&first).unwrap()).unwrap(), first);

    input["session"] = "33333333-3333-4333-8333-333333333333".into();
    let second: ReportedEvent = serde_json::from_value(input.clone()).unwrap();
    assert_eq!(first.machine, second.machine);
    input["machine"] = serde_json::Value::Null;
    assert!(serde_json::from_value::<ReportedEvent>(input).is_err());
}

#[test]
fn hostname_mapping_is_stable_and_does_not_publish_network_identifiers() {
    use chrono_instructions::github_event::{WORDS, format_with_machine_source};
    assert!(WORDS.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(
        WORDS
            .iter()
            .all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_lowercase()))
    );
    let dir = tempfile::tempdir().unwrap();
    let input = serde_json::to_string(&sample().fields).unwrap();
    for (host, expected) in [
        ("studio-a", "cozy-wood-barn-raven"),
        ("Studio-A.", "cozy-wood-barn-raven"),
        ("studio-b", "lagoon-apex-drift-sun"),
        ("192.0.2.1", "clover-orchard-pastel-barley"),
        ("ip-192-0-2-1.example", "orange-moon-noble-winter"),
    ] {
        let frame = format_with_machine_source(&input, dir.path(), || Ok(host.into())).unwrap();
        assert!(!frame.contains(host));
        assert_eq!(parse(&frame).unwrap().machine, expected);
    }
    assert!(format_with_machine_source(&input, dir.path(), || Ok(vec![])).is_err());
    assert!(format_with_machine_source(&input, dir.path(), || Err("unavailable".into())).is_err());
}

#[test]
fn machine_configuration_precedes_hostname_and_invalid_input_stays_private() {
    use chrono_instructions::github_event::format_with_machine_source;
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join(".chrono-harness/machine");
    std::fs::create_dir(config.parent().unwrap()).unwrap();
    let event = sample();
    let local = serde_json::to_string(&event.fields).unwrap();
    let run = |input: &str| {
        format_with_machine_source(input, dir.path(), || panic!("unexpected hostname lookup"))
    };
    let longest = "x".repeat(100);
    std::fs::write(&config, format!("{longest}\r\n")).unwrap();
    assert_eq!(parse(&run(&local).unwrap()).unwrap().machine, longest);
    std::fs::write(&config, format!("{longest}\r\nx")).unwrap();
    assert!(run(&local).is_err());
    for text in ["desk-7", "desk-7\n", "desk-7\r\n"] {
        std::fs::write(&config, text).unwrap();
        assert_eq!(parse(&run(&local).unwrap()).unwrap().machine, "desk-7");
    }
    for bad in [
        "",
        "not public",
        "desk\nother",
        "desk-7\n\n",
        "desk-7\r",
        "192.0.2.1",
        "2001:db8::1",
        "ip-192-0-2-1",
        &"x".repeat(101),
    ] {
        std::fs::write(&config, bad).unwrap();
        let error = run(&local).unwrap_err();
        assert!(error.contains("~/.chrono-harness/machine"));
        assert!(bad.is_empty() || !error.contains(bad));
    }
    std::fs::write(&config, [0xff]).unwrap();
    assert!(run(&local).is_err());
    std::fs::remove_file(&config).unwrap();
    std::fs::create_dir(&config).unwrap();
    assert!(run(&local).is_err());
    assert_eq!(
        parse(&run(&serde_json::to_string(&event).unwrap()).unwrap()).unwrap(),
        event
    );
}
#[test]
fn v4_preserves_its_model_and_never_uses_the_readers_machine() {
    let old = "<!-- chrono-agent:v4 event=e1000000-0000-4000-b000-000000000000 parent=- task=a1000000-0000-4000-8000-000000000000 -->\n**Agent** `codex/root` · **session** `058ca5a5-1923-4ec4-8cf6-74a1694a510d` · **model** `gpt-5.4` · **action** `review` · **state** `succeeded` · **target** `self`\n<!-- /chrono-agent:v4 event=e1000000-0000-4000-b000-000000000000 -->";
    let parsed = parse(old).unwrap();
    assert_eq!(parsed.machine, "unknown");
    assert_eq!(parsed.fields.model, "gpt-5.4");
    assert!(parse(&old.replace(":v4 ", ":v6 ")).is_err());
}

#[test]
fn machine_must_fit_on_one_visible_line() {
    let mut event = sample();
    for name in [
        "",
        "bad name",
        "x\ny",
        "x`y",
        "-prefix",
        &"a".repeat(101),
        "192.0.2.1",
        "ip-192-0-2-1",
        "2001:db8::1",
    ] {
        event.machine = name.into();
        assert!(format(&event).is_err(), "{name:?}");
    }
    event.machine = "a".repeat(100);
    assert_eq!(parse(&format(&event).unwrap()).unwrap(), event);
}
#[cfg(verus_keep_ghost)]
verus! {
fn machine_sources_keep_their_first_result(alias: String, error: String) {
    use super::layout::*;
    let supplied = reported_machine(Machine::Alias(alias), || Err(String::new()));
    assert(supplied == Ok::<String, String>(alias));
    let omitted = reported_machine(Machine::Local, || -> (r: Result<String, String>)
        ensures r == Err::<String, String>(error), { Err(error) });
    assert(omitted == Err::<String, String>(error));
    let relative_home = absolute_home(Some(42u8), false);
    assert(relative_home.is_none());
    let absolute = absolute_home(Some(42u8), true);
    assert(absolute == Some(42u8));
    let read = |n: u8| -> (r: Result<u8,u8>) ensures r == Err::<u8,u8>(n), { Err(n) };
    let host = || -> (r: Result<u8,u8>) ensures r == Ok::<u8,u8>(7), { Ok(7) };
    let found = configured_machine(Ok::<u8,(bool,u8)>(3), &read, &host);
    assert(found == Err::<u8,u8>(3));
    let missing = configured_machine(Err::<u8,_>((true, 4u8)), &read, &host);
    assert(missing == Ok::<u8,u8>(7));
    let denied = configured_machine(Err::<u8,_>((false, 4u8)), &read, &host);
    assert(denied == Err::<u8,u8>(4));
}

fn only_bounded_observations_are_accepted() {
    use super::layout::*;
    let line = alias_end(&[97u8, 10, 13, 10]);
    assert(line == 2);
    let bare = alias_end(&[97u8, 13]);
    assert(bare == 2);
    let failed = host_read(-1, &[97u8, 0]);
    assert(failed is Failed);
    let full = host_read(0, &[97u8, 98]);
    assert(full is Truncated);
    let observed = host_read(0, &[97u8, 0, 98, 0]);
    assert(observed == HostRead::Complete(1));
    let dotted = host_end(&[97u8, 46]);
    assert(dotted == Some(1usize));
    let empty = host_end(&[46u8]);
    assert(empty.is_none());
}
}

#[test]
fn machine_lookup_rejects_unusable_homes_and_only_falls_back_for_missing_files() {
    use chrono_instructions::github_event::resolve_machine;
    use std::{io, path::Path};

    for home in [None, Some(Path::new("relative"))] {
        let error = resolve_machine(
            home,
            |_| panic!("opened a file without an absolute home"),
            || panic!("read host without an absolute home"),
        )
        .unwrap_err();
        assert!(error.starts_with("cannot locate home directory;"));
    }
    let home = tempfile::tempdir().unwrap();
    for kind in [
        io::ErrorKind::NotADirectory,
        io::ErrorKind::PermissionDenied,
    ] {
        let error = resolve_machine(
            Some(home.path()),
            |path| {
                assert_eq!(path, home.path().join(".chrono-harness/machine"));
                Err(io::Error::new(kind, "private details"))
            },
            || panic!("hostname fallback on {kind}"),
        )
        .unwrap_err();
        assert_eq!(
            error,
            format!(
                "cannot open machine configuration: {kind}; set a public alias in ~/.chrono-harness/machine"
            )
        );
    }
    let missing = resolve_machine(
        Some(home.path()),
        |_| Err(io::ErrorKind::NotFound.into()),
        || Err("host unavailable".into()),
    );
    assert_eq!(missing, Err("host unavailable".into()));
}

#[test]
fn machine_hostname_respects_status_and_first_nul_within_the_buffer() {
    use chrono_instructions::github_event::{hostname, resolve_machine};
    let failed = hostname(|bytes| {
        bytes[..3].copy_from_slice(b"ok\0");
        -1
    });
    assert!(failed.unwrap_err().starts_with("cannot read hostname;"));
    let truncated = hostname(|bytes| {
        assert_eq!(bytes.len(), 256);
        bytes.fill(b'x');
        0
    });
    assert!(truncated.unwrap_err().starts_with("hostname too long;"));
    let full = hostname(|bytes| {
        bytes[..255].fill(b'x');
        0
    });
    assert_eq!(full.unwrap(), vec![b'x'; 255]);
    let home = tempfile::tempdir().unwrap();
    let read = |value: &[u8]| {
        resolve_machine(
            Some(home.path()),
            |_| Err(std::io::ErrorKind::NotFound.into()),
            || {
                hostname(|bytes| {
                    bytes[..value.len()].copy_from_slice(value);
                    0
                })
            },
        )
    };
    assert_eq!(read(b"Studio-A.\0ignored").unwrap(), "cozy-wood-barn-raven");
    for empty in [b"\0".as_slice(), b".\0"] {
        assert!(read(empty).unwrap_err().starts_with("empty hostname;"));
    }
}
