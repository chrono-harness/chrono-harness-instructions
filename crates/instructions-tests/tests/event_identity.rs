//! Boundary expectations for the identity decision used by the event reader and formatter.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../instructions/src/event_identity.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_instructions::event_identity as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(not(verus_keep_ghost))]
use chrono_instructions::github_event as layout;
#[cfg(verus_keep_ghost)]
use policy::layout;

#[cfg(verus_keep_ghost)]
mod github_event;

#[cfg(verus_keep_ghost)]
use policy::signed_event;

verus! {
#[cfg(verus_keep_ghost)]
fn signed_admission_boundaries() {
    use policy::signed_event::*;
    let empty = policy::valid_name(&[], false);
    let dotted = policy::valid_name(&[46u8, 97], false);
    let address = policy::valid_name(&[97u8], true);
    let alias = policy::valid_name(&[97u8, 45, 50], false);
    let old = envelope(true, 2, 0, true);
    let tail = envelope(false, 1, 0, true);
    let exact = envelope(true, 1, 0, true);
    let duplicate = binding_allowed(true, false, true);
    let zero = object_allowed(0, &[65u8], &[65u8], true);
    let protected = policy::layout::frame_reader(true, false, false);
    let regular = policy::layout::frame_reader(false, false, true);
    let mismatch = policy::layout::round_trip("a", Some("other"), true);
    proof { reveal_strlit("a"); reveal_strlit("other"); }
    assert(protected is Protected && regular is Sixth && !mismatch);
    assert(!empty && !dotted && !address && alias);
    assert(!old && !tail && exact && !duplicate && !zero);
}

#[cfg(verus_keep_ghost)]
fn protected_inputs_and_binding_admission() {
    use policy::signed_event::*;
    let early = ordered(Err::<u8,u8>(7), || Err::<u8,u8>(8));
    let late = ordered(Ok::<u8,u8>(1), || -> (r: Result<u8,u8>)
        ensures r == Err::<u8,u8>(8), { Err(8) });
    let pair = ordered(Ok::<u8,u8>(3), || -> (r: Result<u8,u8>)
        ensures r == Ok::<u8,u8>(4), { Ok(4) });
    assert(early == Err::<(u8,u8),u8>(7));
    assert(late == Err::<(u8,u8),u8>(8));
    assert(pair == Ok::<(u8,u8),u8>((3,4)));
    let denied = admit_binding(9u8, true, true, false, true);
    let miss = admit_binding(8u8, true, true, true, false);
    let hit = admit_binding(7u8, true, true, true, true);
    assert(denied is Err && miss == Ok::<Option<u8>,&str>(None) &&
        hit == Ok::<Option<u8>,&str>(Some(7)));
    expect(signing_key_allowed(true, false));
    expect(!signing_key_allowed(true, true));
    expect(!signing_key_allowed(false, false));
}

#[cfg(verus_keep_ghost)]
fn a_later_binding_error_overrides_a_match() {
    use policy::signed_event::*;
    let visit = |_:u8, i:usize| -> (r: Result<(u8,Option<u8>),usize>)
        ensures r == if i == 0 { Ok((1u8,Some(7u8))) } else { Err(i) },
    { if i == 0 { Ok((1u8,Some(7u8))) } else { Err(i) } };
    let missing = || -> (e:usize) ensures e == 9, { 9usize };
    let out = select_binding(3, 0u8, visit, missing);
    proof {
        let trace = choose|t: Seq<(u8,Option<u8>)>| #[trigger] binding_prefix(0u8,&visit,t) &&
            match out {
                Ok(k) => t.len() == 4 && t.last().1 == Some(k),
                Err(e) => if t.len() == 4 { t.last().1.is_none() && missing.ensures((),e) }
                    else { t.len() <= 3 && visit.ensures((t.last().0,(t.len()-1) as usize),Err(e)) },
            };
        assert forall|j:int| 0 <= j < trace.len()-1 implies #[trigger] trace[j].0 == 0
            && j == 0 && trace[j+1].1 == Some(7u8) by {
            assert(binding_step(&visit,j as usize,trace[j],trace[j+1]));
        }
        if trace.len() > 2 { assert(trace[1].0 == 0); }
        assert(trace.len() <= 2);
        assert(trace.len() == 2);
        assert(trace[0].0 == 0);
        assert(trace[1].1 == Some(7u8));
    }
    assert(out == Err::<u8,usize>(1usize));
}

#[cfg(verus_keep_ghost)]
fn protected_binding_requires_both_names(p: &[u8], m: &[u8], other_p: &[u8], other_m: &[u8])
    requires p@ != other_p@, m@ != other_m@,
{
    expect(signed_event::matches_binding(p, m, p, m));
    expect(!signed_event::matches_binding(p, m, other_p, m));
    expect(!signed_event::matches_binding(p, m, p, other_m));
}

fn expect(valid: bool)
    requires valid,
{
    if !valid { panic!(); }
}

// The last block's parser offset and content must describe the same bytes as the frame.
#[cfg(verus_keep_ghost)]
fn accepts_contiguous_top_level_summary(opening: usize, offset: usize, opening_len: usize,
    summary: &[u8], closing: usize)
    requires offset as int == opening as int + opening_len as int + 1,
        closing as int == offset as int + summary.len() as int + 1,
{
    expect(layout::visible_summary(Some((offset, summary)), opening, opening_len, summary, closing));
    expect(layout::paragraph_matches(Some((offset, summary)), offset, summary));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn event_layout_requires_visible_bytes_exact_offsets_and_a_blank_line() {
    let text: &[u8] = &[65u8, 0, 128];
    let wrong: &[u8] = &[65u8, 1, 128];
    proof { assert(text@[1] != wrong@[1]); }
    expect(layout::separated(&[]));
    expect(layout::separated(&[65u8, 10, 10]));
    expect(!layout::separated(&[10u8]));
    expect(!layout::separated(&[10u8, 65]));
    expect(!layout::separated(&[65u8, 10]));
    expect(!layout::paragraph_matches(None, 2, text));
    expect(!layout::paragraph_matches(Some((1usize, text)), 2, text));
    expect(!layout::paragraph_matches(Some((2usize, wrong)), 2, text));
    expect(layout::visible_summary(Some((2usize, text)), 0, 1, text, 6));
    expect(!layout::visible_summary(None, 0, 1, text, 6));
    expect(!layout::visible_summary(Some((2usize, wrong)), 0, 1, text, 6));
    expect(!layout::visible_summary(Some((2usize, text)), 1, 1, text, 6));
    expect(!layout::visible_summary(Some((2usize, text)), 0, 1, text, 5));
    expect(!layout::visible_summary(Some((2usize, text)), 0, 1, text, 7));
    expect(!layout::visible_summary(Some((0usize, text)), usize::MAX, 0, text, 4));
}

// State the independent cases using concatenation, arbitrary truncation and a
// differing byte. This covers every suffix, including an empty payload.
#[cfg(verus_keep_ghost)]
fn legacy_marker_followed_by_any_payload(frame: &[u8], tail: &[u8])
    requires frame@ == "<!-- chrono-agent:v3 ".spec_bytes() + tail@,
{
    let ghost marker = "<!-- chrono-agent:v3 ".spec_bytes();
    assert(frame@.subrange(0, marker.len() as int) =~= marker);
    expect(policy::uses_v3_frame(frame));
}

#[cfg(verus_keep_ghost)]
fn truncated_marker_or_different_byte(frame: &[u8], position: usize)
    requires ({
        let marker = "<!-- chrono-agent:v3 ".spec_bytes();
        frame.len() < marker.len() || (position < frame.len() && position < marker.len()
            && frame@[position as int] != marker[position as int])
    }),
{
    let ghost marker = "<!-- chrono-agent:v3 ".spec_bytes();
    proof {
        if frame.len() >= marker.len() {
            assert(frame@.subrange(0,marker.len() as int)[position as int] != marker[position as int]);
        }
    }
    expect(!policy::uses_v3_frame(frame));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn distinguishes_every_identity_role_and_both_delimiters() {
    let s = &[0u8,1]; let p = &[0u8,2]; let t = &[0u8,3]; let e = &[0u8,4];
    expect(matches!(policy::identity(s,p,t,e,Some(e)), policy::Identity::Valid));
    expect(matches!(policy::identity(s,&[45u8],t,e,None), policy::Identity::Valid));
    expect(matches!(policy::identity(s,&[45u8],t,e,Some(e)), policy::Identity::Valid));
    expect(matches!(policy::identity(s,p,t,e,Some(t)), policy::Identity::ClosingMismatch));
    let longer: &[u8] = &[0u8,4,0];
    let event: &[u8] = e;
    proof { assert(longer@.len() != event@.len()); }
    expect(matches!(policy::identity(s,p,t,event,Some(longer)), policy::Identity::ClosingMismatch));
    expect(matches!(policy::identity(s,s,t,e,Some(t)), policy::Identity::ClosingMismatch));
    expect(matches!(policy::identity(s,s,t,e,Some(e)), policy::Identity::ReusedId));
    expect(matches!(policy::identity(s,p,s,e,Some(e)), policy::Identity::ReusedId));
    expect(matches!(policy::identity(s,p,t,s,Some(s)), policy::Identity::ReusedId));
    expect(matches!(policy::identity(s,p,p,e,Some(e)), policy::Identity::ReusedId));
    expect(matches!(policy::identity(s,p,t,p,Some(p)), policy::Identity::ReusedId));
    expect(matches!(policy::identity(s,p,t,t,Some(t)), policy::Identity::ReusedId));
}
#[cfg_attr(not(verus_keep_ghost), test)]
fn marker_inventory_admits_only_one_ordered_candidate() {
    use layout::{Frame, Marker};
    expect(matches!(layout::select_frame(&[]), Frame::MissingOrAmbiguous));
    expect(matches!(layout::select_frame(&[Marker::Legacy(8)]), Frame::Legacy(8)));
    expect(matches!(layout::select_frame(&[Marker::Opening(8)]), Frame::MissingOrAmbiguous));
    expect(matches!(layout::select_frame(&[Marker::Opening(8), Marker::Closing(34)]),
        Frame::Framed(8, 34)));
    expect(matches!(layout::select_frame(&[Marker::Closing(8), Marker::Opening(34)]),
        Frame::MissingOrAmbiguous));
    expect(matches!(layout::select_frame(&[Marker::Legacy(8), Marker::Legacy(34)]),
        Frame::MissingOrAmbiguous));
    expect(matches!(layout::select_frame(&[Marker::Legacy(2), Marker::Opening(8), Marker::Closing(34)]),
        Frame::MissingOrAmbiguous));
    expect(matches!(layout::select_frame(&[Marker::Opening(8), Marker::Closing(34), Marker::Opening(40)]),
        Frame::MissingOrAmbiguous));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn event_admission_keeps_terminator_and_layout_errors_in_order() {
    use layout::FrameLayout;
    let summary: &[u8] = &[67u8];
    let paragraph = Some((2usize, summary));
    expect(layout::body_end(&[10u8, 10]) == Some(1));
    expect(layout::body_end(&[13u8, 10]).is_none());
    expect(layout::body_end(&[]) == Some(0));
    expect(layout::is_top_level(0));
    expect(!layout::is_top_level(1));
    expect(matches!(layout::framed_layout(paragraph, 0, 4, None), FrameLayout::MissingSummary));
    expect(matches!(layout::framed_layout(None, 0, 4, Some((1, None))), FrameLayout::MissingClosing));
    expect(matches!(layout::framed_layout(None, 0, 4, Some((1, Some(summary)))),
        FrameLayout::HiddenOrMisplaced));
    expect(matches!(layout::framed_layout(paragraph, 0, 4, Some((1, Some(summary)))),
        FrameLayout::Visible));
}

#[cfg(verus_keep_ghost)]
fn opening_marker_keeps_the_observed_start(start: usize, raw: &[u8], rest: &[u8])
    requires raw@ == "<!-- chrono-agent:".spec_bytes() + rest@,
{
    let ghost prefix = "<!-- chrono-agent:".spec_bytes();
    assert(raw@.subrange(0, prefix.len() as int) =~= prefix);
    expect(matches!(layout::html_marker(start, raw), Some(layout::Marker::Opening(at)) if at == start));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn roundtrip_compares_every_field() {
    let value: &[u8] = &[1u8, 2];
    let changed: &[u8] = &[1u8, 3];
    let original = [value, value, value, value, value, value, value, value, value];
    proof { assert forall|j: int| 0 <= j < 9 implies (#[trigger] original@[j])@ == original@[j]@ by {} }
    expect(layout::same_fields(&original, &original));
    let first = [changed, value, value, value, value, value, value, value, value];
    let last = [value, value, value, value, value, value, value, value, changed];
    proof {
        assert(first@[0]@ != original@[0]@);
        assert(last@[8]@ != original@[8]@);
    }
    expect(!layout::same_fields(&original, &first));
    expect(!layout::same_fields(&original, &last));
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn source_read_precedes_request_and_returns_the_original_error() {
    use chrono_instructions::signed_event::sign_from_file;
    use std::io::{Error, ErrorKind};

    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("object");
    let key = temp.path().join("unused");
    let read_error = || {
        sign_from_file("{", &source, &key)
            .unwrap_err()
            .downcast::<Error>()
            .unwrap()
            .kind()
    };
    assert_eq!(read_error(), ErrorKind::NotFound);
    std::fs::write(&source, [0xff]).unwrap();
    assert_eq!(read_error(), ErrorKind::InvalidData);
    std::fs::write(&source, "{}").unwrap();
    let err = sign_from_file("{", &source, &key).unwrap_err();
    assert!(err.downcast::<serde_json::Error>().unwrap().is_eof());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn signed_identity_survives_account_switches_and_rejects_forgery_and_relocation() {
    use chrono_instructions::github_event::{AgentEvent, ReportedEvent, format};
    use chrono_instructions::signed_event::{sign, verify};
    fn sample() -> AgentEvent {
        serde_json::from_str(r#"{"agent":"codex/root/sub_task","session":"058ca5a5-1923-4ec4-8cf6-74a1694a510d","parent":"bf49786f-66b2-4f31-929b-1be2b859c64d","task":"a1000000-0000-4000-8000-000000000000","event":"e1000000-0000-4000-b000-000000000000","action":"ci.wait","state":"waiting","target":"org/repo/run/12/attempt/2"}"#).unwrap()
    }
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
        ("build-a", 410, "MEMBER", "run_native-712"),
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
    let path = temp.path().join("observation");
    std::fs::write(&path, original.to_string()).unwrap();
    let from_file = chrono_instructions::signed_event::sign_from_file(
        &request.to_string(),
        &path,
        &temp.path().join("build-b"),
    )
    .unwrap();
    let mut reread = original.clone();
    reread["body"] = from_file.into();
    let reversed = json!([bindings[1], bindings[0]]);
    assert_eq!(
        verify(&reread.to_string(), &reversed.to_string()).unwrap(),
        verify(&original.to_string(), &trust).unwrap()
    );

    // No file at this path. Earlier failures must win over opening it.
    let unused = temp.path().join("unused");
    let mut invalid = request.clone();
    invalid["principal"] = "!".into();
    invalid["machine"] = "!".into();
    let json_error = |input: &str| {
        sign(input, "!", &unused)
            .unwrap_err()
            .downcast::<serde_json::Error>()
            .unwrap()
    };
    assert!(json_error("{").is_eof());
    assert!(json_error(&invalid.to_string()).is_syntax());
    let error =
        |input: &Value| sign(&input.to_string(), &original.to_string(), &unused).unwrap_err();
    assert_eq!(
        error(&invalid).to_string(),
        "invalid principal or machine name"
    );
    invalid["principal"] = "release".into();
    invalid["body"] = "bad\r".into();
    assert!(
        error(&invalid)
            .to_string()
            .starts_with("invalid machine name")
    );
    invalid["machine"] = "build-b".into();
    let mut bad_object = original.clone();
    bad_object["user"]["id"] = 0.into();
    assert_eq!(
        sign(&invalid.to_string(), &bad_object.to_string(), &unused)
            .unwrap_err()
            .to_string(),
        "bare carriage return"
    );
    assert!(
        sign(&request.to_string(), &bad_object.to_string(), &unused)
            .unwrap_err()
            .to_string()
            .starts_with("expected a github.com object")
    );

    let rejected = |rows: Value| {
        verify(&original.to_string(), &rows.to_string())
            .unwrap_err()
            .to_string()
    };
    let mut duplicate_name = bindings[0].clone();
    duplicate_name["machine"] = "build-b".into();
    let ambiguous = "ambiguous or unsupported trust binding";
    assert_eq!(rejected(json!([bindings[1], duplicate_name])), ambiguous);
    let mut invalid_name = bindings[0].clone();
    invalid_name["principal"] = "!".into();
    assert_eq!(
        rejected(json!([bindings[1], invalid_name])),
        "invalid principal or machine name"
    );
    assert_eq!(rejected(json!([bindings[0], invalid_name])), ambiguous);
    let missing = "unregistered principal and machine";
    assert_eq!(rejected(json!([])), missing);
    assert_eq!(rejected(json!([bindings[0]])), missing);
    let mut malformed = original.clone();
    malformed["body"] = "not an event".into();
    assert_eq!(
        verify(&malformed.to_string(), "!").unwrap_err().to_string(),
        "protected identity requires a signed v5 event"
    );
    malformed["body"] = original["body"]
        .as_str()
        .unwrap()
        .replace("sig=", "sig=!")
        .into();
    assert_eq!(
        verify(&malformed.to_string(), "[]")
            .unwrap_err()
            .to_string(),
        missing
    );
    assert!(verify(&malformed.to_string(), &trust).is_err());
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
        format(&ReportedEvent {
            fields: sample(),
            machine: "build-b".into(),
        })
        .unwrap(),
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
