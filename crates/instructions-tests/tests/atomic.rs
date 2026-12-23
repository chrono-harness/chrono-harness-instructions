#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn a_root_between_two_extras_does_not_change_their_order(
    first: &policy::catalog::Output, guide: &policy::catalog::Output, last: &policy::catalog::Output,
)
    requires first.format is Markdown, guide.format is RootGuide, last.format is Skill,
{
    let mut block = None;
    let mut extra = Vec::new();
    first.collect_rendered(vec![1u8], &mut block, &mut extra);
    guide.collect_rendered(vec![2u8], &mut block, &mut extra);
    last.collect_rendered(vec![3u8], &mut block, &mut extra);
    assert(block matches Some(bytes) && bytes@ == seq![2u8]);
    assert(extra.len() == 2);
    assert(extra@[0].0 == first && extra@[0].1@ == seq![1u8]);
    assert(extra@[1].0 == last && extra@[1].1@ == seq![3u8]);
}

fn stop_at_the_first_rejected_row() {
    use policy::catalog::{in_order, prefix};
    let rows = [8u8, 7u8, 6u8];
    let visit = |_: u8, i: usize, row: &u8| -> (r: Result<u8, usize>)
        ensures r == if *row == 8 { Ok(*row) } else { Err(i) },
    { if *row == 8 { Ok(*row) } else { Err(i) } };
    let result = in_order(&rows, 0u8, visit);
    proof {
        let states = choose|states: Seq<u8>| #[trigger] prefix(rows@, 0u8, &visit, states) &&
            match result {
                Ok(done) => states.len() == rows.len()+1 && done == states.last(),
                Err(e) => {
                    let i = states.len()-1;
                    i < rows.len() && visit.ensures((states.last(), i as usize, &rows@[i]), Err::<u8,usize>(e))
                },
            };
        assert forall|j:int| 0 <= j < states.len()-1 implies *#[trigger] &rows@[j] == 8 by {
            assert(visit.ensures((states[j], j as usize, &rows@[j]), Ok::<u8,usize>(states[j+1])));
        }
        assert(rows@[1] == 7);
        assert(states.len() <= 2);
    }
    assert(result == Err::<u8, usize>(1usize));
}

fn title_failure_precedes_missing_skill(output: &policy::catalog::Output)
    requires output.title.is_some(), output.format is Skill, output.skill.is_none(),
{
    use policy::catalog::{MetadataError, Skill};
    let title = |t: &String| -> (r: Result<(),String>) ensures r == Err::<(),String>(*t),
        { Err(t.clone()) };
    let skill = |_: &Skill| -> (r: Result<(),String>) ensures r.is_ok(), { Ok(()) };
    let result = output.metadata(title, skill);
    assert(result == Err::<(),MetadataError>(MetadataError::Invalid(output.title->Some_0)));
}

fn no_description_cannot_yield_an_owned_body(name: &[u8], body: &str) {
    use policy::catalog::{SkillLines, skill_body};
    let lines = SkillLines { opening: Some("---"), name: Some(name), description: None,
        closing: Some("---"), rest: Some(body) };
    let parse = |_: &[u8]| -> (r: bool) ensures r, { true };
    let result = skill_body(lines, parse);
    assert(result.is_none());
}

fn a_plain_output_keeps_every_body_byte(output: &policy::catalog::Output, body: &str)
    requires output.title.is_none(), output.skill.is_none(),
{
    use vstd::utf8::encode_utf8;
    let header = |_: &policy::catalog::Skill| { String::new() };
    let out = output.full_output("notice", body, "begin", "end", header);
    assert(out@ == encode_utf8(Seq::<char>::empty()) + encode_utf8("begin"@) + seq![10u8]
        + encode_utf8("notice"@) + seq![10u8, 10u8] + encode_utf8(body@)
        + seq![10u8] + encode_utf8("end"@) + seq![10u8]);
}

fn validation_includes_the_unselected_tail(catalog: &policy::catalog::Catalog)
    requires catalog.atoms.len() == 3,
{
    let ids = catalog.all_atom_ids();
    assert(ids@ == seq![&catalog.atoms@[0].id, &catalog.atoms@[1].id, &catalog.atoms@[2].id]);
}

fn all_file_paths_include_later_translations(catalog: &policy::catalog::Catalog)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), catalog.atoms.len() == 1,
        catalog.atoms@[0].variants.len() == 3,
        catalog.atoms@[0].variants@[0].source is Inline,
        catalog.atoms@[0].variants@[1].source is File,
        catalog.atoms@[0].variants@[2].source == catalog.atoms@[0].variants@[1].source,
{
    use policy::catalog::{Content, declared, variant_paths};
    let paths = catalog.file_inputs();
    proof {
        reveal_with_fuel(declared, 2);
        reveal_with_fuel(variant_paths, 4);
        let variants = catalog.atoms@[0].variants@;
        if let Content::File { path } = variants[1].source {
            assert(variant_paths(variants, 3, Set::empty()) =~= set![path@]);
            assert(paths.deep_view() =~= set![path@]);
        }
    }
}

fn fresh_method_replaces_roots_and_discards_layout_and_title(
    mut output: policy::catalog::Output, locale: &str,
) {
    let ghost original = output;
    output.bind_locale(locale, false);
    assert(output.roots == original.roots && output.layout == original.layout);
    assert(original.locale@ != locale@ ==> output.title.is_none());
    output.bind_locale(locale, true);
    assert(output.roots.len() == 1 && output.roots@[0]@ == "legacy.method"@);
    assert(output.locale@ == locale@ && output.title.is_none() && output.layout.is_none());
}

fn matching_locale_uses_the_first_equal_row(rows: &[policy::catalog::Variant], requested: &str)
    requires rows.len() == 3, rows@[0].locale@ != requested@,
        rows@[1].locale@ == requested@, rows@[2].locale@ == requested@,
{
    use policy::catalog::{CatalogKey, named};
    let result = named(rows, requested);
    assert(rows@[1].name() == requested@);
    assert(result == Some(&rows@[1]));
}

fn a_missing_first_translation_stops_body_resolution(first: &policy::catalog::Atom,
    next: &policy::catalog::Atom, locale: &str)
    requires first.variants.len() == 0,
{
    use policy::catalog::{BodyError, resolve_bodies, rendered, row_result};
    let order = [first, next];
    let read = |_: &String| -> (r: Result<&str, String>) ensures r is Ok, { Ok("file") };
    let check = |_: &str| -> (r: Result<(), String>) ensures r is Ok, { Ok(()) };
    let result = resolve_bodies(&order, locale, read, check);
    proof { reveal_with_fuel(rendered, 3); }
    assert(order@ == seq![first, next]);
    assert forall|text: &str| !#[trigger] row_result(first, locale@, &read, &check, Ok(text)) by {}
    assert forall|prefix: Seq<policy::catalog::Body>|
        !#[trigger] rendered(order@, locale@, &read, &check, 1, prefix) by {}
    assert forall|prefix: Seq<policy::catalog::Body>|
        !#[trigger] rendered(order@, locale@, &read, &check, 2, prefix) by {}
    assert forall|e: BodyError| #[trigger] row_result(first, locale@, &read, &check, Err(e))
        implies e == BodyError::Missing(&first.id) by {}
    assert(result == Err::<Vec<policy::catalog::Body>, BodyError>(BodyError::Missing(&first.id)));
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
const CATALOG: &str = ".chrono-harness/instructions/catalog.json";

#[cfg(not(verus_keep_ghost))]
fn value(host: &Host, path: &str) -> Value {
    serde_json::from_slice(&host.read(path)).unwrap()
}
#[cfg(not(verus_keep_ghost))]
fn put(host: &Host, path: &str, v: &Value) {
    host.write(path, serde_json::to_vec_pretty(v).unwrap());
}
#[cfg(not(verus_keep_ghost))]
fn atom(id: &str, requires: &[&str], text: &str) -> Value {
    json!({"id":id,"requires":requires,"variants":[{"locale":"en","source":{"type":"inline","text":text}}]})
}
#[cfg(not(verus_keep_ghost))]
fn fixture() -> Host {
    let host = Host::new();
    let result = cli_init(&host, None, None);
    assert_eq!(result.exit_code, 0, "{result:?}");
    let mut cat = value(&host, CATALOG);
    cat.as_object_mut().unwrap().remove("layouts");
    cat["atoms"] = json!([
        atom("base", &[], "base\r\n"),
        atom("left", &["base"], "left"),
        atom("right", &["base"], "right"),
        atom("top", &["left", "right"], "top")
    ]);
    put(&host, CATALOG, &cat);
    let mut manifest = value(&host, MANIFEST);
    manifest["outputs"] = json!([
        {"id":"root","path":"CLAUDE.md","format":"root-guide","locale":"en","roots":["top"]},
        {"id":"doc","path":"docs/nested/guide.md","format":"markdown","locale":"en","roots":["right","left","top"]}
    ]);
    put(&host, MANIFEST, &manifest);
    host
}

#[test]
fn diamond_composition_uses_declared_order_and_renders_shared_prerequisite_once() {
    let host = fixture();
    generate(&host.root).unwrap();
    let root = String::from_utf8(host.read("CLAUDE.md")).unwrap();
    let doc = String::from_utf8(host.read("docs/nested/guide.md")).unwrap();
    assert!(root.contains("base\r\n\n\nleft\n\nright\n\ntop"), "{root}");
    assert!(doc.contains("base\r\n\n\nright\n\nleft\n\ntop"), "{doc}");
    assert_eq!(root.matches("base\r\n").count(), 1);
    assert_eq!(doc.matches("base\r\n").count(), 1);
    assert!(generate(&host.root).unwrap().is_empty());
}

#[test]
fn selected_missing_translation_fails_before_any_output_write() {
    let host = fixture();
    let mut cat = value(&host, CATALOG);
    cat["atoms"][0]["variants"] = json!([]);
    put(&host, CATALOG, &cat);
    let before = host.snapshot();
    let err = generate(&host.root).unwrap_err();
    assert!(
        err.contains("root") && err.contains("base") && err.contains("en"),
        "{err}"
    );
    assert_eq!(host.snapshot(), before);
}

#[cfg(not(verus_keep_ghost))]
fn fails_unchanged(host: &Host, expected: &str) {
    let before = host.snapshot();
    let err = generate(&host.root).unwrap_err();
    assert!(err.contains(expected), "expected {expected:?}: {err}");
    assert_eq!(host.snapshot(), before, "{err}");
}

#[cfg(not(verus_keep_ghost))]
fn layout_fixture() -> Host {
    let host = fixture();
    let mut cat = value(&host, CATALOG);
    cat["layouts"] = json!([{"id":"guide","sections":[
        {"depth":1,"titles":[{"locale":"en","text":"Methods"},{"locale":"zh-CN","text":"方法"}],"atoms":[]},
        {"depth":2,"titles":[{"locale":"en","text":"Decide"},{"locale":"zh-CN","text":"决策"}],"atoms":["top","right"]},
        {"depth":2,"titles":[{"locale":"en","text":"Inspect"},{"locale":"zh-CN","text":"核验"}],"atoms":["base","left"]}
    ]}]);
    put(&host, CATALOG, &cat);
    let mut m = value(&host, MANIFEST);
    // A late output must be fully validated before even the root can change.
    m["outputs"][1]["layout"] = json!("guide");
    put(&host, MANIFEST, &m);
    host
}

#[test]
fn layout_orders_bodies_separately_from_dependencies_and_reuses_translated_headings() {
    let host = layout_fixture();
    let mut cat = value(&host, CATALOG);
    for a in cat["atoms"].as_array_mut().unwrap() {
        let mut variant = a["variants"][0].clone();
        variant["locale"] = json!("zh-CN");
        a["variants"].as_array_mut().unwrap().push(variant);
    }
    put(&host, CATALOG, &cat);
    generate(&host.root).unwrap();
    let flat_root = host.read("CLAUDE.md");
    let doc = String::from_utf8(host.read("docs/nested/guide.md")).unwrap();
    assert!(
        doc.contains("# Methods\n\n## Decide\n\ntop\n\nright\n\n## Inspect\n\nbase\r\n\n\nleft")
    );
    let mut m = value(&host, MANIFEST);
    m["outputs"][1]["locale"] = json!("zh-CN");
    m["outputs"][1]["title"] = json!("指南");
    put(&host, MANIFEST, &m);
    generate(&host.root).unwrap();
    let doc = String::from_utf8(host.read("docs/nested/guide.md")).unwrap();
    assert!(
        doc.contains(
            "# 指南\n\n## 方法\n\n### 决策\n\ntop\n\nright\n\n### 核验\n\nbase\r\n\n\nleft"
        )
    );
    assert_eq!(host.read("CLAUDE.md"), flat_root);
    assert_alias(&host);
    assert!(generate(&host.root).unwrap().is_empty());
    m["outputs"][1].as_object_mut().unwrap().remove("layout");
    m["outputs"][1].as_object_mut().unwrap().remove("title");
    m["outputs"][1]["locale"] = json!("en");
    put(&host, MANIFEST, &m);
    generate(&host.root).unwrap();
    let plain = fixture();
    generate(&plain.root).unwrap();
    assert_eq!(
        host.read("docs/nested/guide.md"),
        plain.read("docs/nested/guide.md")
    );
}

#[test]
fn layout_rejects_invalid_placement_locale_and_depth_before_any_writes() {
    for (kind, expected) in [
        ("missing", "missing placement for base"),
        ("dependency-omitted", "missing placement for base"),
        ("repeated", "duplicate placement top"),
        ("unknown", "unknown atom lost"),
        ("outside", "outside the selected nonempty body closure"),
        ("empty-body", "outside the selected nonempty body closure"),
        ("unknown-layout", "unknown layout lost"),
        ("duplicate-layout", "duplicate layout guide"),
        ("missing-heading", "missing selected locale en"),
        ("duplicate-heading", "duplicate title locale en"),
        ("unknown-heading-locale", "unregistered title locale xx"),
        ("blank-heading", "nonempty single-line"),
        ("multiline-heading", "nonempty single-line"),
        ("marker-heading", "reserved marker"),
        ("zero-depth", "depth"),
        ("deep", "depth"),
        ("skipped-depth", "depth"),
        ("initial-depth", "depth"),
        ("title-overflow", "depth"),
        ("empty-layout", "no sections"),
    ] {
        let host = layout_fixture();
        let mut cat = value(&host, CATALOG);
        let mut m = value(&host, MANIFEST);
        match kind {
            "missing" | "dependency-omitted" => {
                cat["layouts"][0]["sections"][2]["atoms"] = json!(["left"]);
                if kind == "dependency-omitted" {
                    m["outputs"][1]["roots"] = json!(["top"]);
                }
            }
            "repeated" => {
                cat["layouts"][0]["sections"][2]["atoms"] = json!(["base", "left", "top"])
            }
            "unknown" => {
                cat["layouts"][0]["sections"][2]["atoms"] = json!(["base", "left", "lost"])
            }
            "outside" | "empty-body" => {
                cat["atoms"].as_array_mut().unwrap().push(atom(
                    "other",
                    &[],
                    if kind == "outside" { "other" } else { "" },
                ));
                cat["layouts"][0]["sections"][2]["atoms"] = json!(["base", "left", "other"]);
                if kind == "empty-body" {
                    m["outputs"][1]["roots"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!("other"));
                }
            }
            "unknown-layout" => m["outputs"][1]["layout"] = json!("lost"),
            "duplicate-layout" => {
                let layout = cat["layouts"][0].clone();
                cat["layouts"].as_array_mut().unwrap().push(layout);
            }
            "missing-heading" => cat["layouts"][0]["sections"][2]["titles"] = json!([]),
            "duplicate-heading" => {
                cat["layouts"][0]["sections"][2]["titles"] =
                    json!([{"locale":"en","text":"A"},{"locale":"en","text":"B"}])
            }
            "unknown-heading-locale" => {
                cat["layouts"][0]["sections"][2]["titles"][0]["locale"] = json!("xx")
            }
            "blank-heading" => cat["layouts"][0]["sections"][2]["titles"][0]["text"] = json!(" "),
            "multiline-heading" => {
                cat["layouts"][0]["sections"][2]["titles"][0]["text"] = json!("A\nB")
            }
            "marker-heading" => {
                cat["layouts"][0]["sections"][2]["titles"][0]["text"] =
                    json!("<!-- chrono-instructions")
            }
            "zero-depth" => cat["layouts"][0]["sections"][0]["depth"] = json!(0),
            "deep" => cat["layouts"][0]["sections"][1]["depth"] = json!(7),
            "skipped-depth" => cat["layouts"][0]["sections"][1]["depth"] = json!(3),
            "initial-depth" => cat["layouts"][0]["sections"][0]["depth"] = json!(2),
            "title-overflow" => {
                let section = cat["layouts"][0]["sections"][0].clone();
                for depth in 3..=6 {
                    let mut deeper = section.clone();
                    deeper["depth"] = json!(depth);
                    cat["layouts"][0]["sections"]
                        .as_array_mut()
                        .unwrap()
                        .push(deeper);
                }
                m["outputs"][1]["title"] = json!("Guide");
            }
            "empty-layout" => cat["layouts"][0]["sections"] = json!([]),
            _ => unreachable!(),
        }
        put(&host, CATALOG, &cat);
        put(&host, MANIFEST, &m);
        fails_unchanged(&host, expected);
    }
}

#[test]
fn layout_coverage_uses_actual_selected_file_bytes_and_allows_empty_aggregates() {
    let host = layout_fixture();
    let mut cat = value(&host, CATALOG);
    cat["atoms"]
        .as_array_mut()
        .unwrap()
        .push(atom("bundle", &["top"], ""));
    cat["atoms"][0]["variants"][0]["source"] =
        json!({"type":"file","path":".chrono-harness/body.txt"});
    host.write(".chrono-harness/body.txt", "\u{feff}\r\n  ");
    put(&host, CATALOG, &cat);
    let mut m = value(&host, MANIFEST);
    m["outputs"][1]["roots"] = json!(["bundle"]);
    put(&host, MANIFEST, &m);
    generate(&host.root).unwrap();
    assert!(
        String::from_utf8(host.read("docs/nested/guide.md"))
            .unwrap()
            .contains("\n\n\u{feff}\r\n  \n\nleft")
    );
    host.write(".chrono-harness/body.txt", "");
    fails_unchanged(&host, "outside the selected nonempty body closure");
    cat["layouts"][0]["sections"][2]["atoms"] = json!(["left"]);
    put(&host, CATALOG, &cat);
    generate(&host.root).unwrap();
}

#[test]
fn layout_depth_six_is_valid_without_document_title() {
    let host = layout_fixture();
    let mut cat = value(&host, CATALOG);
    let section = cat["layouts"][0]["sections"][0].clone();
    for depth in 3..=6 {
        let mut deeper = section.clone();
        deeper["depth"] = json!(depth);
        cat["layouts"][0]["sections"]
            .as_array_mut()
            .unwrap()
            .push(deeper);
    }
    put(&host, CATALOG, &cat);
    generate(&host.root).unwrap();
    assert!(
        String::from_utf8(host.read("docs/nested/guide.md"))
            .unwrap()
            .contains("\n\n###### Methods\n")
    );
}

#[test]
fn layout_json_remains_strict_at_every_new_level() {
    for (needle, replacement) in [
        ("\"sections\": [", "\"extra\":0,\"sections\": ["),
        ("\"depth\": 1", "\"depth\": 1,\"depth\": 2"),
        ("\"depth\": 1", "\"extra\":0,\"depth\": 1"),
        (
            "\"text\": \"Methods\"",
            "\"text\": \"Methods\",\"text\":\"ignored\"",
        ),
        ("\"text\": \"Methods\"", "\"text\": \"Methods\",\"extra\":0"),
    ] {
        let host = layout_fixture();
        let original = String::from_utf8(host.read(CATALOG)).unwrap();
        let edited = original.replacen(needle, replacement, 1);
        assert_ne!(original, edited);
        host.write(CATALOG, edited);
        fails_unchanged(&host, "invalid catalog");
    }
}

#[test]
fn graph_integrity_includes_unselected_atoms_and_diagnoses_chains() {
    for (kind, expected) in [
        ("cycle", "top -> left -> base -> top"),
        ("unselected-cycle", "orphan -> orphan"),
        ("missing-dependency", "unresolved atom lost"),
        ("missing-root", "output doc: unresolved atom lost"),
        ("duplicate-atom", "duplicate atom base"),
        ("duplicate-variant", "duplicate variant en"),
        ("duplicate-locale", "duplicate locale en"),
        ("unknown-locale", "unregistered locale xx"),
        ("duplicate-output", "duplicate output ID root"),
        ("duplicate-path", "duplicate output path CLAUDE.md"),
        ("extra-root", "exactly one root-guide"),
    ] {
        let host = fixture();
        let mut cat = value(&host, CATALOG);
        let mut m = value(&host, MANIFEST);
        match kind {
            "cycle" => {
                cat["atoms"].as_array_mut().unwrap().reverse();
                cat["atoms"][3]["requires"] = json!(["top"]);
            }
            "unselected-cycle" => {
                cat["atoms"]
                    .as_array_mut()
                    .unwrap()
                    .push(atom("orphan", &["orphan"], ""))
            }
            "missing-dependency" => cat["atoms"][0]["requires"] = json!(["lost"]),
            "missing-root" => m["outputs"][1]["roots"] = json!(["lost"]),
            "duplicate-atom" => {
                let duplicate = cat["atoms"][0].clone();
                cat["atoms"].as_array_mut().unwrap().push(duplicate);
            }
            "duplicate-variant" => {
                let v = cat["atoms"][0]["variants"][0].clone();
                cat["atoms"][0]["variants"].as_array_mut().unwrap().push(v);
            }
            "duplicate-locale" => {
                let v = cat["locales"][1].clone();
                cat["locales"].as_array_mut().unwrap().push(v);
            }
            "unknown-locale" => cat["atoms"][0]["variants"][0]["locale"] = json!("xx"),
            "duplicate-output" => m["outputs"][1]["id"] = json!("root"),
            "duplicate-path" => m["outputs"][1]["path"] = json!("CLAUDE.md"),
            "extra-root" => {
                m["outputs"].as_array_mut().unwrap().remove(0);
            }
            _ => unreachable!(),
        };
        put(&host, CATALOG, &cat);
        put(&host, MANIFEST, &m);
        fails_unchanged(&host, expected);
    }
}

#[test]
fn strict_json_rejects_duplicate_and_unknown_fields_in_nested_data() {
    for (path, needle, replacement) in [
        (
            CATALOG,
            "\"schema_version\": 1",
            "\"schema_version\": 1, \"schema_version\": 1",
        ),
        (
            CATALOG,
            "\"id\": \"base\"",
            "\"id\": \"base\", \"id\": \"base\"",
        ),
        (
            CATALOG,
            "\"text\": \"left\"",
            "\"text\": \"left\", \"text\": \"ignored\"",
        ),
        (
            CATALOG,
            "\"type\": \"inline\"",
            "\"type\": \"inline\", \"extra\": 0",
        ),
        (
            CATALOG,
            "\"type\": \"inline\"",
            "\"type\": \"inline\", \"type\": \"file\"",
        ),
        (
            CATALOG,
            "\"requires\": []",
            "\"requires\": [], \"unknown\": 0",
        ),
        (
            MANIFEST,
            "\"locale\": \"en\"",
            "\"locale\": \"en\", \"locale\": \"en\"",
        ),
    ] {
        let host = fixture();
        let original = String::from_utf8(host.read(path)).unwrap();
        let edited = original.replacen(needle, replacement, 1);
        assert_ne!(original, edited);
        host.write(path, edited);
        fails_unchanged(&host, "invalid");
    }
}

#[test]
fn explicit_third_locale_uses_its_own_frame_notice_and_exact_variants() {
    let host = fixture();
    let mut cat = value(&host, CATALOG);
    let mut m = value(&host, MANIFEST);
    cat["locales"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id":"test-ZZ","root_frame":"FRAME-ZZ","projection_notice":"NOTICE-ZZ"}));
    for (i, a) in cat["atoms"].as_array_mut().unwrap().iter_mut().enumerate() {
        a["variants"].as_array_mut().unwrap().push(
            json!({"locale":"test-ZZ","source":{"type":"inline","text":format!("ZZ-{i}\r\n")}}),
        );
    }
    // An unselected atom may lack translations entirely.
    cat["atoms"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id":"unused","requires":[],"variants":[]}));
    for o in m["outputs"].as_array_mut().unwrap() {
        o["locale"] = json!("test-ZZ");
    }
    put(&host, CATALOG, &cat);
    put(&host, MANIFEST, &m);
    generate(&host.root).unwrap();
    let root = String::from_utf8(host.read("CLAUDE.md")).unwrap();
    let doc = String::from_utf8(host.read("docs/nested/guide.md")).unwrap();
    assert!(
        root.contains("FRAME-ZZ\n")
            && root.contains("ZZ-0\r\n\n\nZZ-1\r\n\n\nZZ-2\r\n\n\nZZ-3\r\n")
    );
    assert!(
        doc.contains("NOTICE-ZZ\n") && doc.contains("ZZ-0\r\n\n\nZZ-2\r\n\n\nZZ-1\r\n\n\nZZ-3\r\n")
    );
    m["outputs"][1]["locale"] = json!("unregistered");
    put(&host, MANIFEST, &m);
    fails_unchanged(&host, "output doc: unregistered locale");
}

#[test]
fn every_declared_file_precedes_translation_and_layout_errors() {
    let host = layout_fixture();
    let mut cat = value(&host, CATALOG);
    let late = ".chrono-harness/rules/late.md";
    // The second variant is not selected by either output, but is still an input.
    cat["atoms"][3]["variants"]
        .as_array_mut()
        .unwrap()
        .push(json!({
            "locale":"zh-CN","source":{"type":"file","path":late}
        }));
    for i in [0, 1] {
        cat["atoms"][i]["variants"][0]["locale"] = json!("zh-CN");
    }
    cat["layouts"][0]["sections"][0]["titles"][0]["locale"] = json!("und");
    put(&host, CATALOG, &cat);
    fails_unchanged(&host, "late.md: registered source is missing");
    host.write(late, [0xff]);
    fails_unchanged(&host, "late.md: expected UTF-8");
    host.write(late, "not the selected translation");
    for (i, id) in [(0, "base"), (1, "left")] {
        fails_unchanged(
            &host,
            &format!("output root: atom {id} missing selected locale en"),
        );
        cat["atoms"][i]["variants"][0]["locale"] = json!("en");
        put(&host, CATALOG, &cat);
    }
    fails_unchanged(
        &host,
        "output doc layout guide section 1: missing selected locale en",
    );
    cat["layouts"][0]["sections"][0]["titles"][0]["locale"] = json!("en");
    put(&host, CATALOG, &cat);
    generate(&host.root).unwrap();
    assert!(
        String::from_utf8(host.read("docs/nested/guide.md"))
            .unwrap()
            .contains("Decide\n\ntop\n\nright")
    );
}

#[test]
fn methodology_reuse_requires_one_dependency_free_file_in_the_bound_language() {
    let host = Host::new();
    let mut args = vec![
        "init".into(),
        "--host-root".into(),
        host.root.clone().into_os_string(),
        "--methodology".into(),
        host.method.clone().into_os_string(),
        "--locale".into(),
        "missing".into(),
    ];
    let failed = dispatch(&args);
    assert_eq!(failed.exit_code, 1);
    assert!(failed.stderr.contains("unregistered locale missing"));
    assert!(host.snapshot().is_empty());
    args[6] = "en".into();
    assert_eq!(dispatch(&args).exit_code, 0);
    let before = value(&host, CATALOG);
    assert_eq!(
        before["atoms"],
        json!([{"id":"legacy.method","requires":[],"variants":[
        {"locale":"en","source":{"type":"file","path":METHOD}}]}])
    );
    assert!(before.get("layouts").is_none());
    let mut m = value(&host, MANIFEST);
    assert_eq!(
        m["outputs"][0],
        json!({"id":"root","format":"root-guide","path":"CLAUDE.md","locale":"en","roots":["legacy.method"]})
    );
    let mut cat = before;
    let other = ".chrono-harness/rules/other.md";
    host.write(other, "other language");
    cat["atoms"][0]["variants"].as_array_mut().unwrap().insert(
        0,
        json!({
            "locale":"zh-CN","source":{"type":"file","path":other}
        }),
    );
    cat["atoms"]
        .as_array_mut()
        .unwrap()
        .insert(0, atom("extra", &[], "extra"));
    put(&host, CATALOG, &cat);
    let unchanged = host.snapshot();
    assert_eq!(dispatch(&args).exit_code, 0);
    assert_eq!(host.snapshot(), unchanged);
    for change in ["multiple", "dependency", "inline", "other-language"] {
        let mut changed = cat.clone();
        m["outputs"][0]["roots"] = json!(["legacy.method"]);
        match change {
            "multiple" => m["outputs"][0]["roots"] = json!(["legacy.method", "extra"]),
            "dependency" => changed["atoms"][1]["requires"] = json!(["extra"]),
            "inline" => {
                changed["atoms"][1]["variants"][1]["source"] =
                    json!({"type":"inline","text":fs::read_to_string(&host.method).unwrap()})
            }
            _ => m["outputs"][0]["locale"] = json!("zh-CN"),
        }
        put(&host, MANIFEST, &m);
        put(&host, CATALOG, &changed);
        let snapshot = host.snapshot();
        let result = dispatch(&args[..5]);
        assert_eq!(result.exit_code, 1, "{change}");
        assert!(
            result.stderr.contains("init inputs differ"),
            "{change}: {}",
            result.stderr
        );
        assert_eq!(host.snapshot(), snapshot);
    }
}

#[test]
fn file_variants_are_exact_shared_explicit_inputs_even_when_unselected() {
    let host = fixture();
    let mut cat = value(&host, CATALOG);
    let path = ".chrono-harness/rules/exact.md";
    let body = "\u{feff}file\r\nlast";
    host.write(path, body);
    cat["atoms"][0]["variants"][0]["source"] = json!({"type":"file","path":path});
    let mut unused = atom("unused", &[], "");
    unused["variants"][0]["source"] = json!({"type":"file","path":path});
    cat["atoms"].as_array_mut().unwrap().push(unused);
    put(&host, CATALOG, &cat);
    generate(&host.root).unwrap();
    assert!(
        String::from_utf8(host.read("CLAUDE.md"))
            .unwrap()
            .contains(&format!("{body}\n\nleft"))
    );
    assert_eq!(host.read(path), body.as_bytes());
    cat["atoms"].as_array_mut().unwrap().last_mut().unwrap()["variants"][0]["source"]["path"] =
        json!(".chrono-harness/rules/unselected.md");
    put(&host, CATALOG, &cat);
    fails_unchanged(&host, "unselected.md: registered source is missing");
    host.write(".chrono-harness/rules/unselected.md", [0xff]);
    fails_unchanged(&host, "expected UTF-8");
}

#[cfg(not(verus_keep_ghost))]
fn add_skill(m: &mut Value) {
    m["outputs"].as_array_mut().unwrap().push(json!({"id":"skill","path":"skills/repair/SKILL.md","format":"skill","locale":"en","roots":["left"],"skill":{"name":"repair","description":"Use when a failure repeats: inspect \"actual evidence\" and C:\\logs."}}));
}
#[test]
fn skills_start_with_yaml_and_preserve_declared_scalar_metadata() {
    let host = fixture();
    let mut m = value(&host, MANIFEST);
    add_skill(&mut m);
    put(&host, MANIFEST, &m);
    generate(&host.root).unwrap();
    let text = String::from_utf8(host.read("skills/repair/SKILL.md")).unwrap();
    assert!(text.starts_with("---\nname: \"repair\"\ndescription: "));
    let lines: Vec<_> = text.lines().collect();
    let name: String = serde_json::from_str(lines[1].strip_prefix("name: ").unwrap()).unwrap();
    let desc: String =
        serde_json::from_str(lines[2].strip_prefix("description: ").unwrap()).unwrap();
    assert_eq!(name, m["outputs"][2]["skill"]["name"]);
    assert_eq!(desc, m["outputs"][2]["skill"]["description"]);
    assert_eq!(lines[3], "---");
    assert!(lines[4].contains("id=skill format=skill begin"));
    assert!(text.contains("base\r\n\n\nleft\n"));
    assert!(!text.contains("\nright\n"));
    assert!(generate(&host.root).unwrap().is_empty());
    m["outputs"][2]["skill"]["description"] = json!("Updated declared purpose.");
    put(&host, MANIFEST, &m);
    assert_eq!(
        generate(&host.root).unwrap(),
        vec![
            fs::canonicalize(&host.root)
                .unwrap()
                .join("skills/repair/SKILL.md")
        ]
    );
}

#[test]
fn invalid_skill_metadata_and_format_bindings_fail_without_writes() {
    for (pointer, v) in [
        ("/skill/name", json!("Repair")),
        ("/skill/name", json!("-repair")),
        ("/skill/name", json!("repair--it")),
        ("/skill/name", json!("a".repeat(64))),
        ("/skill/name", json!("different")),
        ("/skill/description", json!(" ")),
        ("/skill/description", json!("line\nbreak")),
        ("/skill/description", json!("<tag>")),
        ("/skill/description", json!("a".repeat(1025))),
        ("/skill/description", json!("line\u{2028}break")),
        ("/path", json!("skills/repair/readme.md")),
        ("/format", json!("markdown")),
        ("/skill", Value::Null),
    ] {
        let host = fixture();
        let mut m = value(&host, MANIFEST);
        add_skill(&mut m);
        *m["outputs"][2]
            .pointer_mut(pointer)
            .unwrap_or_else(|| panic!("{pointer}")) = v;
        put(&host, MANIFEST, &m);
        fails_unchanged(&host, "output skill");
    }
}

#[test]
fn output_admission_reports_the_first_row_before_catalog_and_ownership() {
    let host = fixture();
    let mut plan = value(&host, MANIFEST);
    let mut cat = value(&host, CATALOG);
    add_skill(&mut plan);
    plan["outputs"][2]["skill"] = Value::Null;
    let doc = &mut plan["outputs"][1];
    doc["id"] = json!("root");
    doc["path"] = json!("CLAUDE.md");
    doc["roots"] = json!([]);
    doc["title"] = json!("bad\ntitle");
    cat["locales"][1]["id"] = cat["locales"][0]["id"].clone();
    cat["atoms"][1]["id"] = json!("base");
    put(&host, CATALOG, &cat);
    for (expected, key, replacement) in [
        ("duplicate output ID root", "id", json!("doc")),
        (
            "duplicate output path CLAUDE.md",
            "path",
            json!("docs/nested/guide.md"),
        ),
        (
            "output doc: roots must not be empty",
            "roots",
            json!(["top"]),
        ),
        (
            "output doc: title must be nonempty",
            "title",
            json!("Guide"),
        ),
    ] {
        put(&host, MANIFEST, &plan);
        fails_unchanged(&host, expected);
        plan["outputs"][1][key] = replacement;
    }
    put(&host, MANIFEST, &plan);
    fails_unchanged(&host, "output skill: missing skill metadata");
    plan["outputs"].as_array_mut().unwrap().pop();
    plan["outputs"][0]["format"] = json!("markdown");
    put(&host, MANIFEST, &plan);
    fails_unchanged(&host, "CLAUDE.md is reserved for root-guide");
    plan["outputs"][0]["path"] = json!("elsewhere.md");
    put(&host, MANIFEST, &plan);
    fails_unchanged(&host, "exactly one root-guide");
    plan["outputs"][0]["format"] = json!("root-guide");
    put(&host, MANIFEST, &plan);
    fails_unchanged(&host, "root-guide path must be CLAUDE.md");
    plan["outputs"][0]["path"] = json!("CLAUDE.md");
    put(&host, MANIFEST, &plan);
    fails_unchanged(&host, "duplicate locale");
    cat["locales"][1]["id"] = json!("en");
    put(&host, CATALOG, &cat);
    fails_unchanged(&host, "duplicate atom base");
}

#[test]
fn complete_outputs_preserve_title_bytes_and_require_both_scalar_fields() {
    let host = fixture();
    let mut plan = value(&host, MANIFEST);
    add_skill(&mut plan);
    plan["outputs"][0]["title"] = json!("Main");
    plan["outputs"][1]["title"] = json!("检查");
    plan["outputs"][2]["skill"]["description"] = json!("Repair now");
    plan["outputs"].as_array_mut().unwrap().swap(0, 2);
    put(&host, MANIFEST, &plan);
    let mut cat = value(&host, CATALOG);
    cat["locales"][1]["projection_notice"] = json!("Notice");
    put(&host, CATALOG, &cat);
    generate(&host.root).unwrap();
    let path = "skills/repair/SKILL.md";
    let skill = concat!(
        "---\nname: \"repair\"\ndescription: \"Repair now\"\n---\n",
        "<!-- chrono-instructions:output producer=chrono-instructions id=skill format=skill begin -->\n",
        "Notice\n\nbase\r\n\n\nleft\n",
        "<!-- chrono-instructions:output producer=chrono-instructions id=skill format=skill end -->\n",
    );
    assert_eq!(host.read(path), skill.as_bytes());
    assert_eq!(host.read("docs/nested/guide.md"), concat!(
        "<!-- chrono-instructions:output producer=chrono-instructions id=doc format=markdown begin -->\n",
        "Notice\n\n# 检查\n\nbase\r\n\n\nright\n\nleft\n\ntop\n",
        "<!-- chrono-instructions:output producer=chrono-instructions id=doc format=markdown end -->\n",
    ).as_bytes());
    assert!(
        String::from_utf8(host.read("CLAUDE.md"))
            .unwrap()
            .contains("\n\n# Main\n\nbase\r\n")
    );
    assert!(generate(&host.root).unwrap().is_empty());
    cat["atoms"][0]["variants"][0]["source"]["text"] = json!("pending root edit");
    put(&host, CATALOG, &cat);
    for (old, new) in [
        ("\"Repair now\"", "null"),
        (
            "name: \"repair\"\ndescription: \"Repair now\"",
            "description: \"Repair now\"\nname: \"repair\"",
        ),
        ("description: ", "name: "),
        ("\n---\n", "\n...\n"),
        ("Notice", "Notice <!-- chrono-instructions:extra -->"),
    ] {
        host.write(path, skill.replacen(old, new, 1));
        fails_unchanged(
            &host,
            "output skill (skills/repair/SKILL.md): unowned or malformed",
        );
    }
}

#[test]
fn extra_outputs_require_complete_matching_ownership_and_skill_frontmatter() {
    for kind in [
        "unowned",
        "id",
        "format",
        "producer",
        "end",
        "duplicate",
        "skill-prefix",
        "skill-header",
    ] {
        let host = fixture();
        let mut m = value(&host, MANIFEST);
        add_skill(&mut m);
        put(&host, MANIFEST, &m);
        generate(&host.root).unwrap();
        let path = if kind.starts_with("skill") {
            "skills/repair/SKILL.md"
        } else {
            "docs/nested/guide.md"
        };
        let old = String::from_utf8(host.read(path)).unwrap();
        let edited = match kind {
            "unowned" => "host-owned original".into(),
            "id" => old.replace("id=doc", "id=other"),
            "format" => old.replace("format=markdown", "format=skill"),
            "producer" => old.replace("producer=chrono-instructions", "producer=other"),
            "end" => old.replace(" end -->", " broken -->"),
            "duplicate" => format!("{old}<!-- chrono-instructions:extra -->"),
            "skill-prefix" => format!("\n{old}"),
            "skill-header" => old.replacen("name: \"repair\"", "name: [broken", 1),
            _ => unreachable!(),
        };
        host.write(path, edited);
        // Another output needs a change; ownership failures must precede all writes.
        let mut cat = value(&host, CATALOG);
        cat["atoms"][0]["variants"][0]["source"]["text"] = json!("changed");
        put(&host, CATALOG, &cat);
        fails_unchanged(&host, "unowned or malformed");
    }
}

#[test]
fn removed_and_renamed_outputs_remain_untouched_until_explicit_retirement() {
    let host = fixture();
    let mut m = value(&host, MANIFEST);
    add_skill(&mut m);
    put(&host, MANIFEST, &m);
    generate(&host.root).unwrap();
    let old_doc = host.read("docs/nested/guide.md");
    let old_skill = host.read("skills/repair/SKILL.md");
    m["outputs"].as_array_mut().unwrap().pop();
    m["outputs"][1]["path"] = json!("new/guide.md");
    put(&host, MANIFEST, &m);
    generate(&host.root).unwrap();
    assert_eq!(host.read("docs/nested/guide.md"), old_doc);
    assert_eq!(host.read("skills/repair/SKILL.md"), old_skill);
    assert_eq!(host.read("new/guide.md"), old_doc);
    assert!(generate(&host.root).unwrap().is_empty());
}

#[test]
fn source_output_and_file_ancestor_conflicts_are_rejected_before_writes() {
    for path in [
        "/absolute.md",
        "./doc.md",
        "docs//doc.md",
        "docs/../doc.md",
        "docs\\doc.md",
        "docs/\nfile.md",
        "AGENTS.md",
        CATALOG,
        CONTEXT,
        MANIFEST,
        ".chrono-harness",
        "CLAUDE.md/child",
        ".chrono-harness/instructions/catalog.json/child",
    ] {
        let host = fixture();
        let mut m = value(&host, MANIFEST);
        m["outputs"][1]["path"] = json!(path);
        put(&host, MANIFEST, &m);
        let before = host.snapshot();
        assert!(generate(&host.root).is_err(), "{path}");
        assert_eq!(host.snapshot(), before);
    }
    for path in [
        "outside.md",
        "../outside.md",
        MANIFEST,
        CATALOG,
        CONTEXT,
        ".chrono-harness",
    ] {
        let host = fixture();
        let mut cat = value(&host, CATALOG);
        cat["atoms"][0]["variants"][0]["source"] = json!({"type":"file","path":path});
        put(&host, CATALOG, &cat);
        let before = host.snapshot();
        assert!(generate(&host.root).is_err(), "{path}");
        assert_eq!(host.snapshot(), before);
    }
    let host = fixture();
    let mut m = value(&host, MANIFEST);
    m["catalog"] = json!(CONTEXT);
    put(&host, MANIFEST, &m);
    fails_unchanged(&host, "source/control overlap");
}

#[cfg(unix)]
#[test]
fn output_and_input_links_and_linked_ancestors_never_publish() {
    use std::os::unix::fs::symlink;
    for kind in [
        "output-symlink",
        "output-hardlink",
        "ancestor",
        "source-link",
        "source-hardlink",
        "file-ancestor",
    ] {
        let host = fixture();
        match kind {
            "ancestor" => symlink(host.temp.path(), host.root.join("docs")).unwrap(),
            "file-ancestor" => host.write("docs", "ordinary file"),
            "output-symlink" | "output-hardlink" => {
                fs::create_dir_all(host.root.join("docs/nested")).unwrap();
                if kind == "output-symlink" {
                    symlink(&host.method, host.root.join("docs/nested/guide.md")).unwrap();
                } else {
                    fs::hard_link(&host.method, host.root.join("docs/nested/guide.md")).unwrap();
                }
            }
            _ => {
                let path = ".chrono-harness/input.md";
                if kind == "source-link" {
                    symlink(&host.method, host.root.join(path)).unwrap();
                } else {
                    fs::hard_link(&host.method, host.root.join(path)).unwrap();
                }
                let mut cat = value(&host, CATALOG);
                cat["atoms"][0]["variants"][0]["source"] = json!({"type":"file","path":path});
                put(&host, CATALOG, &cat);
            }
        }
        let before = host.snapshot();
        assert!(generate(&host.root).is_err(), "{kind}");
        assert_eq!(host.snapshot(), before);
    }
}

#[test]
fn root_and_owned_outputs_have_stable_order_even_with_a_middle_root() {
    let host = fixture();
    let root = fs::canonicalize(&host.root).unwrap();
    let mut m = value(&host, MANIFEST);
    add_skill(&mut m);
    m["outputs"].as_array_mut().unwrap().swap(0, 1);
    put(&host, MANIFEST, &m);
    let doc = "docs/nested/guide.md";
    let skill = "skills/repair/SKILL.md";
    host.write(doc, "owner A");
    host.write(skill, "owner B");
    fails_unchanged(&host, "output doc (docs/nested/guide.md)");
    fs::remove_file(root.join(doc)).unwrap();
    fails_unchanged(&host, "output skill (skills/repair/SKILL.md)");
    fs::remove_file(root.join(skill)).unwrap();
    let before = host.snapshot();
    let error = test_support::generate_with_failure(&root, 2, None).unwrap_err();
    let earlier = [root.join(doc), root.join("CLAUDE.md")];
    assert_eq!(
        error,
        format!(
            "{}: injected publication failure; published={earlier:?}; unrestored=[]",
            root.join(skill).display()
        )
    );
    assert_eq!(host.snapshot(), before);
    assert_eq!(
        generate(&root).unwrap(),
        [root.join("CLAUDE.md"), root.join(doc), root.join(skill)]
    );
    m["outputs"][0]["title"] = json!("Doc");
    m["outputs"][2]["title"] = json!("Skill");
    put(&host, MANIFEST, &m);
    assert_eq!(generate(&root).unwrap(), [root.join(doc), root.join(skill)]);
    assert!(generate(&root).unwrap().is_empty());
}

#[test]
fn new_registration_is_last_and_never_published_after_an_earlier_failure() {
    let host = Host::new();
    let root = fs::canonicalize(&host.root).unwrap();
    let before = host.snapshot();
    let error =
        test_support::init_with_failure(&root, &host.method, &host.context, 5, None).unwrap_err();
    assert!(
        error.starts_with(&format!(
            "{}: injected publication failure",
            root.join(MANIFEST).display()
        )),
        "{error}"
    );
    assert_eq!(host.snapshot(), before);
    let paths = [CATALOG, CONTEXT, METHOD, "CLAUDE.md", "AGENTS.md", MANIFEST];
    assert_eq!(host.init().unwrap(), paths.map(|path| root.join(path)));
}

#[test]
fn registration_and_unchanged_destinations_are_rechecked_before_and_after_writing() {
    thread_local! {
        static EDIT: std::cell::RefCell<Option<(&'static str, Vec<PathBuf>)>> = const { std::cell::RefCell::new(None) };
    }
    fn edit(point: &str) {
        EDIT.with_borrow_mut(|pending| {
            if let Some((when, paths)) = pending.as_ref() {
                if *when == point {
                    for path in paths {
                        if path.is_symlink() {
                            fs::remove_file(path).unwrap();
                        }
                        fs::write(path, b"independent edit").unwrap();
                    }
                    pending.take();
                }
            }
        });
    }

    for when in ["prepared", "published-0"] {
        for first in [MANIFEST, "AGENTS.md", "doc.md"] {
            let host = Host::new();
            host.init().unwrap();
            let mut m = value(&host, MANIFEST);
            let mut doc = m["outputs"][0].clone();
            doc["id"] = json!("doc");
            doc["path"] = json!("doc.md");
            doc["format"] = json!("markdown");
            m["outputs"].as_array_mut().unwrap().push(doc);
            put(&host, MANIFEST, &m);
            generate(&host.root).unwrap();
            let guide = host.read("CLAUDE.md");
            m["outputs"][0]["title"] = json!("New title");
            put(&host, MANIFEST, &m);
            let mut paths = vec![host.root.join(first), host.context.clone()];
            if first == MANIFEST {
                paths.push(host.root.join("doc.md"));
            }
            EDIT.with_borrow_mut(|pending| *pending = Some((when, paths)));
            let error =
                test_support::init_with_checkpoint(&host.root, &host.method, &host.context, edit)
                    .unwrap_err();
            assert!(EDIT.with_borrow(Option::is_none), "{error}");
            let reason = if first == MANIFEST {
                "registered input changed after preparation"
            } else {
                "unchanged destination or literal alias changed"
            };
            let path = fs::canonicalize(&host.root).unwrap().join(first);
            assert!(
                error.starts_with(&format!("{}: {reason}", path.display())),
                "{error}"
            );
            assert!(error.ends_with("unrestored=[]"), "{error}");
            assert_eq!(host.read("CLAUDE.md"), guide);
            assert_eq!(host.read(first), b"independent edit");
            assert_eq!(fs::read(&host.context).unwrap(), b"independent edit");
        }
    }
}

#[test]
fn late_extra_output_failure_rolls_back_nested_directories_and_prior_outputs() {
    for after in [1, 2] {
        let host = fixture();
        let mut m = value(&host, MANIFEST);
        add_skill(&mut m);
        put(&host, MANIFEST, &m);
        let before = host.snapshot();
        let (result, called) = test_support::with_repair_observation(|| {
            test_support::generate_with_failure(&host.root, after, None)
        });
        assert!(
            called,
            "E_VERUS_COVERAGE: rollback did not call the proved repair decision"
        );
        let err = result.unwrap_err();
        assert!(
            err.contains("injected publication failure") && err.contains("unrestored=[]"),
            "{err}"
        );
        assert_eq!(host.snapshot(), before, "{err}");
        generate(&host.root).unwrap();
        assert!(generate(&host.root).unwrap().is_empty());
    }
}

#[test]
fn incomplete_extra_output_rollback_reports_retained_file_and_allows_explicit_recovery() {
    let host = fixture();
    let mut m = value(&host, MANIFEST);
    add_skill(&mut m);
    put(&host, MANIFEST, &m);
    let root = host.read("CLAUDE.md");
    let err = test_support::generate_with_failure(&host.root, 2, Some(1)).unwrap_err();
    let path = fs::canonicalize(&host.root)
        .unwrap()
        .join("docs/nested/guide.md");
    assert!(err.contains(&format!("unrestored=[{path:?}]")), "{err}");
    assert_eq!(host.read("CLAUDE.md"), root);
    assert!(path.is_file());
    fs::remove_file(path).unwrap();
    generate(&host.root).unwrap();
    assert!(generate(&host.root).unwrap().is_empty());
}

#[cfg(unix)]
#[test]
fn raw_method_bytes_and_modes_survive_init_and_generate() {
    use std::os::unix::fs::PermissionsExt;
    for init_command in [false, true] {
        let host = Host::new();
        host.init().unwrap();
        let body = "\u{feff}opaque arbitrary language\r\nno final newline";
        host.write(METHOD, body);
        fs::set_permissions(host.root.join(METHOD), fs::Permissions::from_mode(0o640)).unwrap();
        let context = host.read(CONTEXT);
        if init_command {
            assert_eq!(cli_init(&host, None, None).exit_code, 0);
        } else {
            generate(&host.root).unwrap();
        }
        assert_eq!(host.read(METHOD), body.as_bytes());
        assert_eq!(host.read(CONTEXT), context);
        assert_eq!(
            fs::metadata(host.root.join(METHOD))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o640
        );
        assert!(generate(&host.root).unwrap().is_empty());
    }
}

#[test]
fn init_locale_is_a_fresh_binding_and_registered_overrides_cannot_replace_atoms() {
    for method in [false, true] {
        let host = Host::new();
        let mut args = vec![
            "init".into(),
            "--host-root".into(),
            host.root.clone().into_os_string(),
            "--locale".into(),
            "en".into(),
        ];
        if method {
            args.extend(["--methodology".into(), host.method.clone().into_os_string()]);
        }
        let output = dispatch(&args);
        assert_eq!(output.exit_code, 0, "{output:?}");
        let m = value(&host, MANIFEST);
        assert_eq!(m["outputs"][0]["locale"], "en");
        if method {
            assert_eq!(host.read(METHOD), fs::read(&host.method).unwrap());
        }
        let before = host.snapshot();
        assert_eq!(dispatch(&args).exit_code, 0);
        assert_eq!(host.snapshot(), before);
        args[4] = "zh-CN".into();
        assert_eq!(dispatch(&args).exit_code, 1);
        assert_eq!(host.snapshot(), before);
        if !method {
            assert_eq!(cli_init(&host, Some(&host.method), None).exit_code, 1);
            assert_eq!(host.snapshot(), before);
        }
    }
    let host = Host::new();
    let r = dispatch(&[
        "init".into(),
        "--host-root".into(),
        host.root.clone().into_os_string(),
        "--locale".into(),
        "missing".into(),
    ]);
    assert_eq!(r.exit_code, 1);
    assert!(host.snapshot().is_empty());
}

#[cfg(target_os = "macos")]
#[test]
fn case_aliases_in_prospective_mac_paths_fail_before_publication() {
    for other in ["docs/nested/Guide.md", "DOCS/nested/other.md"] {
        let host = fixture();
        let mut m = value(&host, MANIFEST);
        let mut extra = m["outputs"][1].clone();
        extra["id"] = json!("other");
        extra["path"] = json!(other);
        m["outputs"].as_array_mut().unwrap().push(extra);
        put(&host, MANIFEST, &m);
        fails_unchanged(&host, "case alias");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn unicode_casefold_aliases_in_prospective_mac_files_fail_before_writes() {
    rejects_prospective_unicode_casefold_aliases("docs/straße.md", "docs/STRASSE.md");
}

#[cfg(target_os = "macos")]
#[test]
fn unicode_casefold_aliases_in_prospective_mac_directories_fail_before_writes() {
    // Different leaf names still require one unambiguous spelling for the directory.
    rejects_prospective_unicode_casefold_aliases("docs/straße/goal.md", "docs/STRASSE/evidence.md");
}

#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
fn rejects_prospective_unicode_casefold_aliases(first: &str, second: &str) {
    use std::os::unix::fs::MetadataExt;

    // Exercise both an existing alias and an alias that publication would create.
    for retained_alias in [true, false] {
        let host = Host::new();
        assert_eq!(cli_init(&host, None, None).exit_code, 0);
        if !retained_alias {
            fs::remove_file(host.root.join("AGENTS.md")).unwrap();
        }
        let mut m = value(&host, MANIFEST);
        m["outputs"][0]["title"] = json!("Pending root change");
        for (id, path, atom) in [
            ("street-original", first, "core.goal"),
            ("street-folded", second, "core.evidence"),
        ] {
            m["outputs"].as_array_mut().unwrap().push(json!({
                "id": id, "path": path, "format": "markdown", "locale": "en", "roots": [atom]
            }));
        }
        put(&host, MANIFEST, &m);
        assert!(!host.root.join("docs").exists());
        let before = host.snapshot();
        let identities = || {
            before
                .keys()
                .map(|path| {
                    let meta = fs::symlink_metadata(host.root.join(path)).unwrap();
                    (meta.ino(), meta.mtime(), meta.mtime_nsec())
                })
                .collect::<Vec<_>>()
        };
        let identities_before = identities();
        let result = dispatch(&[
            "generate".into(),
            "--host-root".into(),
            host.root.clone().into_os_string(),
        ]);
        assert_eq!(result.exit_code, 1, "{result:?}");
        assert!(result.stderr.contains("case alias"), "{result:?}");
        assert!(result.stderr.contains("straße"), "{result:?}");
        assert!(result.stderr.contains("STRASSE"), "{result:?}");
        assert_eq!(host.snapshot(), before);
        assert_eq!(identities(), identities_before);
    }
}

#[cfg(target_os = "macos")]
#[test]
fn unicode_normalization_aliases_in_new_mac_outputs_fail_before_writes() {
    let host = fixture();
    let mut m = value(&host, MANIFEST);
    m["outputs"][1]["path"] = json!("docs/café.md");
    let mut extra = m["outputs"][1].clone();
    extra["id"] = json!("other");
    extra["path"] = json!("docs/cafe\u{301}.md");
    m["outputs"].as_array_mut().unwrap().push(extra);
    put(&host, MANIFEST, &m);
    fails_unchanged(&host, "alias");
}

#[cfg(target_os = "macos")]
#[test]
fn distinct_unicode_paths_remain_supported_without_rewriting_registration() {
    let host = fixture();
    let mut m = value(&host, MANIFEST);
    m["outputs"][1]["path"] = json!("文档/café.md");
    let mut extra = m["outputs"][1].clone();
    extra["id"] = json!("other");
    extra["path"] = json!("文档/cafè.md");
    m["outputs"].as_array_mut().unwrap().push(extra);
    put(&host, MANIFEST, &m);
    let plan = host.read(MANIFEST);
    generate(&host.root).unwrap();
    assert!(host.root.join("文档/café.md").is_file());
    assert!(host.root.join("文档/cafè.md").is_file());
    assert_eq!(host.read(MANIFEST), plan);
    assert!(generate(&host.root).unwrap().is_empty());
}
