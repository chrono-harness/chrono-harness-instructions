use chrono_instructions::github_event::{AgentEvent, format, parse};

fn sample() -> AgentEvent {
    serde_json::from_str(r#"{"agent":"codex/root/sub_task","session":"058ca5a5-1923-4ec4-8cf6-74a1694a510d","parent":"bf49786f-66b2-4f31-929b-1be2b859c64d","task":"a1000000-0000-4000-8000-000000000000","event":"e1000000-0000-4000-b000-000000000000","action":"ci.wait","state":"waiting","target":"org/repo/run/12/attempt/2"}"#).unwrap()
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
        line.replace(":v4 ", ":v5 "),
        line.replace("**Agent**", "**Аgent**"),
        line.replace("ci.wait", "ciXwait"),
        line.replace("**state**", "**State**"),
        line.replace(" · ", " | "),
        line.replace(
            "<!-- /chrono-agent:v4 event=e1",
            "<!-- /chrono-agent:v4 event=a1",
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
        e.target = target.into();
        assert_eq!(parse(&format(&e).unwrap()).unwrap(), e);
    }
    for target in [
        "org/repo#0",
        "org/repo/run/1/attempt/0",
        "self\n",
        "https://example.org",
        "org/repo/tag/无",
    ] {
        e.target = target.into();
        assert!(format(&e).is_err());
    }
    e = sample();
    e.session = e.session.replace("4ec4", "7ec4");
    assert!(format(&e).is_err());
    e = sample();
    e.event = e.task.clone();
    assert!(format(&e).is_err());
}

#[test]
fn public_v2_events_remain_readable_and_mixed_records_are_ambiguous() {
    let e = sample();
    let old = format!(
        "CHRONO_AGENT_BEGIN_082981f29eb429599bac65802d2f5465 v=2 agent={} session={} parent={} task={} event={} action={} state={} target={} CHRONO_AGENT_END_94f7082e08249c1b16af162e9625946a",
        e.agent, e.session, e.parent, e.task, e.event, e.action, e.state, e.target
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
                "**Agent** `codex/root/sub_task` · **session** `{session}` · **model** `{model}` · **action** `ci.wait` · **state** `waiting` · **target** `org/repo/run/12/attempt/2`"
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
    let event = sample();
    let old = std::format!(
        "<!-- chrono-agent:v3 event={id} session={} parent={} task={} -->\n**Agent** `{}` · **action** `{}` · **state** `{}` · **target** `{}`\n<!-- /chrono-agent:v3 event={id} -->",
        event.session,
        event.parent,
        event.task,
        event.agent,
        event.action,
        event.state,
        event.target,
        id = event.event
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
    let ids = [&sample.session, &sample.parent, &sample.task, &sample.event];
    for (i, a) in ids.iter().enumerate() {
        for b in &ids[i + 1..] {
            let collision = wire.replace(b.as_str(), a.as_str());
            let message = parse(&collision).unwrap_err();
            assert!(message.contains("independent IDs"), "{message}");
        }
    }
    let wrong_end = wire.replace(
        &std::format!("<!-- /chrono-agent:v4 event={}", sample.event),
        &std::format!("<!-- /chrono-agent:v4 event={}", sample.task),
    );
    assert!(
        parse(&wrong_end)
            .unwrap_err()
            .contains("opening and closing")
    );
    assert_eq!(parse(&wire).unwrap(), sample);
}

#[test]
fn signed_identity_survives_account_switches_and_rejects_forgery_and_relocation() {
    use chrono_instructions::signed_event::{sign, verify};
    use serde_json::{Value, json};
    use ssh_key::{LineEnding, PrivateKey, private::Ed25519Keypair};

    let temp = tempfile::tempdir().unwrap();
    let mut bindings = Vec::new();
    for (seed, machine) in [(1, "build-a"), (2, "build-b"), (3, "outsider")] {
        let key = PrivateKey::new(Ed25519Keypair::from_seed(&[seed; 32]).into(), "").unwrap();
        key.write_openssh_file(&temp.path().join(machine), LineEnding::LF)
            .unwrap();
        if machine != "outsider" {
            bindings.push(json!({"principal":"release", "machine":machine,
                "public_key":key.public_key().to_openssh().unwrap()}));
        }
    }
    let trust = json!(bindings).to_string();
    let mut request =
        json!({"event":sample(),"body":"构建成功。","principal":"release","machine":"build-a"});
    let mut source = json!({"node_id":"IC_example1","html_url":"https://github.com/org/repo/issues/2#issuecomment-3",
        "user":{"id":410},"author_association":"MEMBER"});
    for (machine, account, association, session) in [
        (
            "build-a",
            410,
            "MEMBER",
            "058ca5a5-1923-4ec4-8cf6-74a1694a510d",
        ),
        (
            "build-a",
            610,
            "NONE",
            "058ca5a5-1923-4ec4-8cf6-74a1694a510d",
        ),
        (
            "build-b",
            410,
            "MEMBER",
            "33333333-3333-4333-8333-333333333333",
        ),
        (
            "build-b",
            410,
            "MEMBER",
            "44444444-4444-4444-8444-444444444444",
        ),
    ] {
        request["machine"] = machine.into();
        request["event"]["session"] = session.into();
        source["user"]["id"] = account.into();
        source["author_association"] = association.into();
        let wire = sign(
            &request.to_string(),
            &source.to_string(),
            &temp.path().join(machine),
        )
        .unwrap();
        source["body"] = format!("{}\r\n", wire.replace('\n', "\r\n")).into();
        let verified: Value =
            serde_json::from_str(&verify(&source.to_string(), &trust).unwrap()).unwrap();
        assert_eq!(verified["authentication"], "verified");
        assert_eq!(verified["principal"], "release");
        assert_eq!(verified["machine"], machine);
        assert_eq!(verified["event"], request["event"]);
        assert_eq!(verified["github"]["author_id"], account);
        assert_eq!(verified["github"]["author_association"], association);
    }
    let original = source.clone();
    for (path, substitute) in [
        ("/user/id", json!(610)),
        ("/node_id", json!("IC_example2")),
        (
            "/html_url",
            json!("https://github.com/other/repo/issues/2#issuecomment-3"),
        ),
    ] {
        let mut copied = original.clone();
        *copied.pointer_mut(path).unwrap() = substitute;
        assert!(verify(&copied.to_string(), &trust).is_err(), "{path}");
    }
    let body = original["body"].as_str().unwrap();
    for changed in [
        body.replace("构建成功", "部署成功"),
        body.replace("release`", "trusted`"),
        body.replace("build-b`", "build-a`"),
        body.replace("44444444", "55555555"),
        body.replace("waiting`", "succeeded`"),
        body.replace("sig=", "sig=A"),
        format!("~~~\n{body}~~~"),
        format!("{body}\n{body}"),
        format(&sample()).unwrap(),
    ] {
        assert_ne!(changed, body);
        source["body"] = changed.into();
        assert!(verify(&source.to_string(), &trust).is_err());
    }
    // An unregistered key may claim every public field, including the registered machine.
    source["body"] = sign(
        &request.to_string(),
        &source.to_string(),
        &temp.path().join("outsider"),
    )
    .unwrap()
    .into();
    assert!(verify(&source.to_string(), &trust).is_err());
    assert!(verify(&original.to_string(), "[]").is_err());
    let reused = json!([bindings[1], {"principal":"other", "machine":"elsewhere",
        "public_key":bindings[1]["public_key"]}]);
    assert!(verify(&original.to_string(), &reused.to_string()).is_err());
}
