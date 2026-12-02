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
    let (prefix, digest) = first.machine.split_at_checked(2).unwrap();
    assert!(prefix == "m-" && digest.len() == 64);
    assert!(
        digest
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    );
    assert_eq!(parse(&format(&first).unwrap()).unwrap(), first);

    input["session"] = "33333333-3333-4333-8333-333333333333".into();
    let second: ReportedEvent = serde_json::from_value(input.clone()).unwrap();
    assert_eq!(first.machine, second.machine);
    input["machine"] = serde_json::Value::Null;
    assert!(serde_json::from_value::<ReportedEvent>(input).is_err());
}

#[test]
fn independent_system_ids_have_distinct_stable_public_aliases() {
    use chrono_instructions::github_event::format_with_linux_machine_file;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("machine-id");
    let mut input = serde_json::to_value(sample()).unwrap();
    input.as_object_mut().unwrap().remove("machine");
    let input = input.to_string();
    for (id, expected) in [
        (
            "14189bf6140547cc9b62a9e5240bc4fb",
            "m-956d6613832071c99d5769a18c0e004650e49ed6da366d1b6c6a8e31ac16fd91",
        ),
        (
            "1e9c9f71687843b5b2c814a58cc5a95b",
            "m-6d6a97661ef8892f3fddce5a95eb37559225ba9e90a7721ad6f3857a100cd5b8",
        ),
    ] {
        for contents in [id.to_owned(), format!("{id}\n")] {
            std::fs::write(&path, contents).unwrap();
            let frame = format_with_linux_machine_file(&input, &path).unwrap();
            assert!(!frame.contains(id));
            assert_eq!(parse(&frame).unwrap().machine, expected);
        }
    }
}

#[test]
fn unavailable_local_identity_preserves_explicit_origin_and_reports_a_safe_error() {
    use chrono_instructions::github_event::format_with_linux_machine_file;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("machine-id");
    let event = sample();
    let mut input = serde_json::to_value(&event).unwrap();
    assert_eq!(
        parse(&format_with_linux_machine_file(&input.to_string(), &path).unwrap()).unwrap(),
        event
    );
    input.as_object_mut().unwrap().remove("machine");
    let input = input.to_string();
    let missing = format_with_linux_machine_file(&input, &path).unwrap_err();
    assert!(missing.contains("reading machine-id"));
    assert!(missing.contains("public machine alias"));
    for id in [
        "",
        "uninitialized",
        "private-data-that-must-not-be-echoed",
        "00000000000000000000000000000000",
        "ffffffffffffffffffffffffffffffff",
    ] {
        std::fs::write(&path, id).unwrap();
        let error = format_with_linux_machine_file(&input, &path).unwrap_err();
        assert!(error.contains("public machine alias"));
        assert!(id.is_empty() || !error.contains(id));
    }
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
    for name in ["", "bad name", "x\ny", "x`y", "-prefix", &"a".repeat(101)] {
        event.machine = name.into();
        assert!(format(&event).is_err(), "{name:?}");
    }
    event.machine = "a".repeat(100);
    assert_eq!(parse(&format(&event).unwrap()).unwrap(), event);
}
