//! Independent expectations for explicit policy, source validity and projection safety.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../instructions/src/rule_selection.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_instructions::rule_selection as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[path = "../examples/release_observation.rs"]
mod release_observation;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/release_tool.rs"]
mod release_tool;

#[cfg(not(verus_keep_ghost))]
#[path = "../../../.chrono-harness/build_release.rs"]
mod release_build;

pub fn release_launcher() -> &'static str {
    include_str!("../../../.chrono-harness/build-release.sh")
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_observes_the_same_binary_and_stops_at_each_failed_command() {
    use std::ffi::OsStr;
    let launcher = release_launcher();
    assert!(launcher.contains("platform=$1\ndist=$2\n"));
    assert!(launcher.ends_with(concat!(
        "rustc --edition=2024 \"$(dirname \"$0\")/build_release.rs\" -o \"$launcher/build\"\n",
        "\"$launcher/build\" \"$0\" \"$platform\" \"$dist\"\n",
    )));
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for fail in 0..=7 {
        let mut calls = vec![];
        let result = release_build::build(
            OsStr::new("build-release.sh"),
            OsStr::new("linux-x86_64"),
            OsStr::new("dist with spaces"),
            Some("target dir".into()),
            Some(root.into()),
            |command, capture| {
                let mut args = vec![command.get_program().to_string_lossy().into_owned()];
                args.extend(command.get_args().map(|a| a.to_string_lossy().into_owned()));
                let step = calls.len();
                assert_eq!(capture, step == 4);
                calls.push(args);
                if fail == step {
                    return Err(37);
                }
                if step == 2 {
                    std::fs::create_dir_all(root.join("guide/.chrono-harness")).unwrap();
                }
                if step == 3 {
                    assert_eq!(
                        std::fs::read(root.join("guide/CLAUDE.md")).unwrap(),
                        b"Local setup.\n"
                    );
                    assert_eq!(
                        std::fs::read(root.join("guide/.chrono-harness/rules.json")).unwrap(),
                        b"{\"mode\":\"off\"}\n"
                    );
                }
                Ok(if capture {
                    b"CLAUDE.md\n".to_vec()
                } else {
                    vec![]
                })
            },
        );
        assert_eq!(result, if fail == 7 { Ok(()) } else { Err(37) });
        assert_eq!(calls.len(), (fail + 1).min(7));
        let binary = "target dir/release/chrono-instructions";
        let host = root.join("guide");
        let host = host.to_str().unwrap();
        let guide = format!("{host}/AGENTS.md");
        let config = format!("{host}/.chrono-harness");
        let expected = vec![
            vec![
                "cargo",
                "build",
                "--release",
                "--locked",
                "--manifest-path",
                "crates/instructions/Cargo.toml",
            ],
            vec![binary, "--help"],
            vec!["mkdir", "-p", &config],
            vec![binary, "sync-rules", "--host-root", host],
            vec!["readlink", &guide],
            vec![
                "cargo",
                "run",
                "--quiet",
                "--locked",
                "--release",
                "--manifest-path",
                "crates/instructions-tests/Cargo.toml",
                "--example",
                "release_observation",
                "--",
                "CLAUDE.md",
                &guide,
            ],
            vec![
                "cp",
                binary,
                "dist with spaces/chrono-instructions-linux-x86_64",
            ],
        ];
        assert_eq!(calls, expected[..calls.len()]);
    }
}

verus! {
#[cfg(verus_keep_ghost)]
fn release_forwards_the_first_failed_observation(bytes: Vec<u8>) {
    use policy::release_build::{Stage, child_result, execute, exit_code, link_len, spawn_error};
    let fail = execute(|stage: Stage| -> (r: Result<(), u8>)
        ensures match stage {
            Stage::Read => r == Err(37u8),
            Stage::Observe => r == Err(38u8),
            _ => r == Ok(()),
        },
    {
        match stage {
            Stage::Read => Err(37u8),
            Stage::Observe => Err(38u8),
            _ => Ok(()),
        }
    });
    assert(fail == Err::<(), u8>(37u8));
    let status = exit_code(fail);
    assert(status == 37);
    let missing = spawn_error(true);
    let denied = spawn_error(false);
    assert(missing == 127 && denied == 126);
    let signal = child_result(None, Some(15), Vec::new());
    assert(signal == Err::<Vec<u8>, u8>(143u8));
    let ok = child_result(Some(0), None, bytes);
    assert(ok == Ok::<Vec<u8>, u8>(bytes));
    let n = link_len(&[255u8, 10, 13, 10, 10]);
    assert(n == 3);
}

#[cfg(verus_keep_ghost)]
fn only_complete_distinct_options_reach_the_selected_host() {
    use policy::host_paths::{CommandRoute, Options, Generation, generation, InitOption::*};
    let first = Options::empty().insert(Locale, 4u8, false);
    assert(first.is_some());
    let host = first.unwrap().insert(Host, 1u8, false);
    assert(host.is_some());
    let ctx = host.unwrap().insert(Context, 3u8, false);
    assert(ctx.is_some());
    let complete = ctx.unwrap().insert(Method, 2u8, false);
    assert(complete.is_some());
    let call = generation(CommandRoute::Init, complete, false);
    assert(call == Generation::Init(1u8, Some(2u8), Some(3u8), Some(4u8)));
    let duplicate = Options::empty().insert(Host, 1u8, false);
    let repeated = duplicate.unwrap().insert(Host, 1u8, false);
    let rejected = generation(CommandRoute::Generate, repeated, false);
    assert(rejected is Usage);
    let missing = generation(CommandRoute::Init, Some(Options::<u8>::empty()), false);
    assert(missing is Usage);
    let host_only = Options::empty().insert(Host, 8u8, false);
    let dangling = generation(CommandRoute::Init, host_only, true);
    assert(dangling is Usage);
    let host_only = Options::empty().insert(Host, 8u8, false);
    let generate = generation(CommandRoute::Generate, host_only, false);
    assert(generate == Generation::Generate(8u8));
}

#[cfg(verus_keep_ghost)]
fn business_results_separate_data_failure_and_usage(text: String, error: String, usage: String) {
    use policy::host_paths::CliOutput;
    let ok = CliOutput::command(Ok(text));
    let failed = CliOutput::command(Err(error));
    let malformed = CliOutput::usage(usage);
    assert(ok.exit_code == 0 && ok.stdout == text && ok.stderr@.len() == 0);
    assert(failed.exit_code == 1 && failed.stdout@.len() == 0 && failed.stderr == error);
    assert(malformed.exit_code == 2 && malformed.stdout@.len() == 0 && malformed.stderr == usage);
}

#[cfg(verus_keep_ghost)]
fn replacement_and_trace_keep_the_same_host_bytes(bytes: &[u8], block: &[u8],
    start: usize, end: usize)
    requires 0 < start < end < bytes.len(),
{
    use policy::{GuideEdit, splice, inherit::guide_trace};
    let projected = splice(bytes, block, GuideEdit::Replace(start, end));
    let changed = projected.unwrap();
    let (state, ranges) = guide_trace(Some(bytes.len()), changed.old_span, false);
    assert(state@ == "stale"@);
    assert(ranges@ == seq![(0usize, start), (end, bytes.len())]);
    assert(changed.bytes@ == bytes@.subrange(0, start as int)
        + block@ + bytes@.subrange(end as int, bytes@.len() as int));
    let donor = guide_trace(None, changed.old_span, true);
    assert(donor.0@ == "missing"@ && donor.1@.len() == 0);
}

#[cfg(verus_keep_ghost)]
fn both_regular_guides_require_comparison_and_only_a_missing_link_is_staged(a: u8, b: u8) {
    use policy::host_paths::{guide_sources, stage_roots};
    let pair = guide_sources(Some(&a), Some(&b));
    let donor = guide_sources(None, Some(&b));
    assert(pair == (Some(&a), Some(&b), false));
    assert(donor == (Some(&b), None, true));
    let mut changes = Vec::new();
    let added = stage_roots(&mut changes, 1u8, Some(2u8));
    let kept = stage_roots(&mut changes, 3u8, None);
    assert(!added && kept && changes@ == seq![1u8, 2u8, 3u8]);
}

#[cfg(verus_keep_ghost)]
fn feed_delivery_uses_first_match_and_never_accepts_failed_stdout() {
    use policy::inherit::{feed_locale, first, response};
    let rows = [false, true, true];
    let identity = |x: &bool| -> (v: bool) ensures v == *x, { *x };
    let hit = first(&rows, identity);
    let none = first(&rows, |_: &bool| -> (v: bool) ensures !v, { false });
    assert(hit == Some(1usize)) by {
        if hit.is_none() || hit.unwrap() > 1 {
            assert(identity.ensures((&rows@[1],), false));
        }
    }
    assert(none == None);
    let default = feed_locale(None);
    let english = feed_locale(Some(Some("en")));
    let invalid = feed_locale(Some(None));
    assert(default matches Some((_, f)) && f@ == "rules.json"@);
    assert(english matches Some((_, f)) && f@ == "rules.en.json"@);
    assert(invalid.is_none());
    let bad = response(false, 42u8, || -> (e: u8) ensures e == 9, { 9u8 });
    let ok = response(true, 42u8, || 9u8);
    assert(bad == Err::<u8,u8>(9) && ok == Ok::<u8,u8>(42));
}

#[cfg(verus_keep_ghost)]
fn even_an_omitted_row_cannot_repeat(id: &String)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), encode_utf8(id@).len() > 0,
{
    use policy::inherit::{Input, admit, invalid};
    let text = [97u8];
    let rows = [Input { id, trimmed: &text, listed: None },
                Input { id, trimmed: &text, listed: None }];
    let result = admit(&policy::Mode::Only, &rows);
    assert(rows@.take(0).map(|_, r: Input| r.id@) =~= Seq::<Seq<char>>::empty());
    assert(rows@.take(1).map(|_, r: Input| r.id@) =~= seq![id@]);
    assert(seq![id@][0] == id@);
    assert(seq![id@].contains(id@));
    assert(seq![id@].to_set().contains(id@));
    assert(!invalid(rows@, 0));
    assert(invalid(rows@, 1));
    if let Ok(flags) = &result { assert(flags@[1] == false); }
    assert(result == Err::<Vec<bool>,usize>(1));
}

#[cfg(verus_keep_ghost)]
fn only_missing_selection_defaults_to_all() {
    use policy::inherit::{Selection, host_directory, optional, subscriber};
    let invalid_host = host_directory(false);
    assert(invalid_host.is_err());
    let missing = optional(Err::<u8, u8>(2), |e: &u8| -> (r: bool)
        ensures r == (*e == 2), { *e == 2 });
    let denied = optional(Err::<u8, u8>(3), |e: &u8| -> (r: bool)
        ensures r == (*e == 2), { *e == 2 });
    assert(missing == Ok::<Option<u8>, u8>(None) && denied == Err::<Option<u8>, u8>(3));
    let default = Selection::decode(None::<u8>, |_| Err(7u8));
    let invalid = Selection::decode(Some(17u8), |b: u8| -> (r: Result<Selection, u8>)
        ensures r == Err::<Selection, u8>(b), { Err(b) });
    assert(default matches Ok(Selection::All { exclude }) && exclude@.is_empty());
    assert(invalid == Err::<Selection, u8>(17));
    let local = subscriber(true, || -> (r: Result<u8, String>)
        ensures r == Ok::<u8, String>(3), { Ok(3u8) });
    assert(local.is_err());
}

#[cfg(verus_keep_ghost)]
fn policy_keeps_the_actual_allow_and_exclude_sets(
    include: std::collections::BTreeSet<String>, exclude: std::collections::BTreeSet<String>,
) {
    use policy::inherit::Selection;
    use policy::Mode;
    let only = Selection::Only { include };
    let all = Selection::All { exclude };
    let off = Selection::Off;
    let allowed = only.policy();
    let excluded = all.policy();
    let disabled = off.policy();
    assert(allowed == (Mode::Only, Some(&include)));
    assert(excluded == (Mode::All, Some(&exclude)));
    assert(disabled == (Mode::Off, None));
}

#[cfg(verus_keep_ghost)]
fn catalog_and_option_boundaries() {
    use policy::{catalog::*, host_paths::*};
    let bad = valid_id(&[97u8,47,98]);
    let ok = valid_id(&[65u8,45,97]);
    let duplicate = owned_projection(true, true, 3);
    let ambiguous = accept_value(true, false);
    let target_missing = valid_alias(true, false);
    let disabled = option_kind(false, "--methodology");
    let enabled = option_kind(true, "--methodology");
    let overlap = distinct_sources(&[1u8], &[2u8], &[1u8]);
    assert(!overlap);
    assert(!bad && ok && !duplicate && !ambiguous && !target_missing);
    assert(disabled is Invalid && enabled is Method);
}


#[cfg(verus_keep_ghost)]
fn catalog_admission_requires_the_declared_schema_and_skill_limits(
    producer: &[u8], renderer: &[u8], other: &[u8], name: &[u8],
)
    requires name@.len() > 63,
{
    use policy::catalog::{catalog_schema, manifest_schema, skill_description, skill_name, skill_position};
    let valid = catalog_schema(1);
    let unsupported = catalog_schema(2);
    let wrong_schema = manifest_schema(1, producer, renderer, renderer);
    let checked_renderer = manifest_schema(2, "chrono-instructions".as_bytes(), renderer, other);
    let too_long = skill_name(name);
    let short = [97u8];
    let adjacent = [97u8, 45u8, 45u8, 98u8];
    let valid_name = skill_name(&short);
    let doubled = skill_name(&adjacent);
    let valid_description = skill_description(true, 1024, false);
    let long_description = skill_description(true, 1025, false);
    let tagged_description = skill_description(true, 1, true);
    assert(valid && !unsupported && !wrong_schema);
    assert(checked_renderer == (renderer@ == other@));
    assert(skill_position(short@, 0));
    assert(!skill_position(adjacent@, 2));
    assert(!too_long && valid_name && !doubled);
    assert(valid_description && !long_description && !tagged_description);
}

#[cfg(verus_keep_ghost)]
fn dependency_cycle_wins_before_seen_and_missing() {
    use policy::catalog::{Dependency, dependency};
    let cycle = dependency::<u8>(true, true, None);
    let seen = dependency::<u8>(false, true, None);
    let missing = dependency::<u8>(false, false, None);
    let open = dependency(false, false, Some(3u8));
    assert(cycle is Cycle && seen is Visited && missing is Missing);
    assert(open == Dependency::Open(3u8));
}

#[cfg(verus_keep_ghost)]
fn successful_walk_has_each_root_and_only_its_prerequisites<'a>(
    input: &std::collections::BTreeMap<&'a String, &'a policy::catalog::Atom>,
    roots: &[&'a String],
    allowed: Set<Seq<char>>,
)
    requires vstd::laws_cmp::obeys_cmp::<&String>(),
        vstd::std_specs::btree::btree_map_inv(input),
        forall|key: Seq<char>| input.deep_view().contains_key(key) ==> (#[trigger] input.deep_view()[key]).id@ == key,
        policy::catalog::closed(input.deep_view(), allowed), roots.deep_view().to_set().subset_of(allowed),
{
    if let Ok(order) = policy::catalog::walk(input, roots) {
        proof {
            let ids = order@.map(|_i, atom: &policy::catalog::Atom| atom.id@);
            assert(ids.no_duplicates());
            assert(roots.deep_view().to_set().subset_of(ids.to_set()));
            assert(ids.to_set().subset_of(allowed));
            assert forall|i: int, j: int| 0 <= i < order@.len()
                && 0 <= j < order@[i].requires@.len() implies
                ids.take(i).to_set().contains(#[trigger] order@[i].requires@[j]@) by {
                assert(policy::catalog::has_dependencies(input.deep_view(), ids.take(i).to_set(), ids[i]));
                // The graph is indexed by the ID of its actual atom.
                assert(input.deep_view().contains_key(ids[i]));
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
fn heading_depth_reserves_one_level_for_an_output_title() {
    use policy::catalog::{rendered_depth, section_depth};
    let first = section_depth(0, 1);
    let skipped = section_depth(0, 2);
    let sixth = section_depth(5, 6);
    let seventh = section_depth(6, 7);
    let untitled = rendered_depth(6, false);
    let titled = rendered_depth(6, true);
    assert(first == Some(1u8) && skipped.is_none() && sixth == Some(6u8) && seventh.is_none());
    assert(untitled == Some(6u8) && titled.is_none());
}
#[cfg(verus_keep_ghost)]
fn path_spelling_checks_every_component_and_preserves_only_parents() {
    use policy::host_paths::{canonical_path, parent_parts};
    let doc = [100u8];
    let dot = [46u8,46u8];
    let rows = [doc.as_slice(), dot.as_slice(), doc.as_slice()];
    let ok = canonical_path(false, false, false, &[doc.as_slice()]);
    let bad = canonical_path(false, false, false, &rows);
    let partial = parent_parts(&rows);
    assert(ok && !bad);
    assert(partial.len() == 2 && partial@[1]@ == dot@);
}


#[cfg(verus_keep_ghost)]
fn registered_path_errors_prioritize_spelling_then_reserved_then_source(path: &[u8], source: bool) {
    use policy::host_paths::{registered_path,PathUse};
    let invalid = registered_path(path, false, source);
    assert(invalid is NonCanonical);
    let output = registered_path(path, true, false);
    let input = registered_path(path, true, true);
    assert((output is Reserved) ==> (input is Reserved));
    assert((input is Allowed) ==> (output is Allowed));
    assert((input is ExternalSource) ==> (output is Allowed));
}

#[cfg(verus_keep_ghost)]
fn component_boundaries_and_source_roots(prefix: &[u8], path: &[u8], boundary: usize)
    requires
        boundary == prefix.len(), boundary < path.len(),
        path@.subrange(0, boundary as int) == prefix@,
{
    use policy::host_paths::{directory_relation, canonical_component};
    let empty: [u8; 0] = [];
    let dot: [u8; 1] = [46];
    let double: [u8; 2] = [46,46];
    let triple: [u8; 3] = [46,46,46];
    let unnamed = canonical_component(&empty);
    let current = canonical_component(&dot);
    let parent = canonical_component(&double);
    let named = canonical_component(&triple);
    assert(!unnamed && !current && !parent && named);
    let (exact, related) = directory_relation(path, prefix);
    assert(!exact);
    assert(related == (path@[boundary as int] == 47u8));
    let (same, child) = directory_relation(prefix, prefix);
    assert(same && !child);
}

#[cfg(verus_keep_ghost)]
fn emitted_text_preserves_first_notice_and_both_bodies(
    first_id: &[u8], first: &[u8], second_id: &[u8], second: &[u8], notice: &[u8],
) {
    let mut out = Vec::new();
    policy::inherit::append_rule(&mut out, notice, first_id, first);
    assert(out@ =~= notice@ + seq![10u8, 10u8, 35u8, 35u8, 32u8] + first_id@ + seq![10u8, 10u8] + first@ + seq![10u8]);
    policy::inherit::append_rule(&mut out, notice, second_id, second);
    assert(out@ =~= notice@ + seq![10u8, 10u8, 35u8, 35u8, 32u8] + first_id@ + seq![10u8, 10u8] + first@
        + seq![10u8, 10u8, 35u8, 35u8, 32u8] + second_id@ + seq![10u8, 10u8] + second@ + seq![10u8]);
}

#[cfg(verus_keep_ghost)]
fn layout_emits_exact_bodies_in_order<'a>(
    first: &'a String, second: &'a String, first_text: &'a str, second_text: &'a str,
    ids: &'a [String],
)
    requires first@ != second@, ids@.len() == 2, ids@[0]@ == second@, ids@[1]@ == first@,
        vstd::laws_cmp::obeys_cmp::<&String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq::group_seq_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    use policy::catalog::{Body, place_section};
    proof { policy::catalog::string_key_equality(); }
    let mut available = std::collections::BTreeMap::new();
    proof {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(available);
        assert(available.deep_view().dom() =~= Set::<Seq<char>>::empty());
    }
    let first_body = Body { id: first, text: first_text };
    let second_body = Body { id: second, text: second_text };
    available.insert(first, first_body);
    available.insert(second, second_body);
    let ghost full = available.deep_view();
    let mut ordered = Vec::new();
    let result = place_section(&mut available, &mut ordered, ids);
    assert(result is Ok);
    proof {
        assert(ids@.map(|_i, id: String| id@) =~= seq![second@, first@]);
        assert(full.dom() =~= set![first@, second@]);
        assert(available.deep_view().dom() =~= Set::<Seq<char>>::empty());
    }
    assert(ordered@ == seq![second_body, first_body]);
}

#[cfg(verus_keep_ghost)]
fn layout_stops_at_the_first_missing_placement<'a>(ids: &'a [String], body: policy::catalog::Body<'a>)
    requires ids@.len() >= 2, ids@[0]@ == body.id@, ids@[1]@ != body.id@,
        vstd::laws_cmp::obeys_cmp::<&String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    use policy::catalog::place_section;
    proof { policy::catalog::string_key_equality(); }
    let mut available = std::collections::BTreeMap::new();
    proof {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(available);
        assert(available.deep_view().dom() =~= Set::<Seq<char>>::empty());
    }
    available.insert(body.id, body);
    let mut ordered = Vec::new();
    let result = place_section(&mut available, &mut ordered, ids);
    assert(result == Err::<(), &String>(&ids@[1]));
    assert(ordered@ == seq![body]);
}

#[cfg(verus_keep_ghost)]
fn empty_and_nonempty_bodies_keep_their_original_bytes<'a>(
    id: &'a String, empty: &'a str, text: &'a str,
)
    requires empty@.len() == 0, text@.len() > 0,
{
    use policy::catalog::{Body, record_body};
    let mut order = Vec::new();
    let original = Body { id, text };
    record_body(&mut order, Body { id, text: empty });
    record_body(&mut order, original);
    record_body(&mut order, Body { id, text: empty });
    assert(order@ == seq![original]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_accepts_the_expected_observations_only() {
    let accepted = release_observation::accepts(true, true);
    assert(accepted);
    let refused_1 = release_observation::accepts(false, true);
    assert(!refused_1);
    let refused_2 = release_observation::accepts(true, false);
    assert(!refused_2);
}


#[cfg(verus_keep_ghost)]
broadcast proof fn byte_membership(keys: Set<u8>, key: u8)
    ensures #[trigger] policy::catalog_admission::contains_key(keys, key) == keys.contains(key),
{
    if keys.contains(key) {
        use vstd::std_specs::cmp::OrdSpec;
        assert(key.cmp_spec(&key) is Equal);
    }
}

/// The role that first claimed a name can never be displaced by the next role.
fn registered_role_collision() {
    broadcast use byte_membership;
    use policy::catalog_admission::{claim_path, PathRole};
    let mut names = std::collections::BTreeSet::<u8>::new();
    let first = claim_path(&mut names, 1, PathRole::Control);
    assert(first is Ok);
    let control = claim_path(&mut names, 1, PathRole::Control);
    assert(control == Err::<(),&str>("source/control/alias overlap"));
    let input = claim_path(&mut names, 1, PathRole::Source);
    assert(input == Err::<(),&str>("source/control overlap"));
    let output = claim_path(&mut names, 1, PathRole::Output);
    assert(output == Err::<(),&str>("source/output/alias overlap"));
}

fn folded_name_or_file_identity(current: &String, old: &String, allow_same: bool) {
    use policy::catalog_admission::alias_conflict;
    let fresh = alias_conflict(None, current, allow_same);
    assert(fresh is None);
    let existing = alias_conflict(Some(old), current, allow_same);
    assert(existing == (if allow_same && current@ == old@ { None } else { Some(old) }));
}

fn first_sorted_candidate_can_only_be_a_descendant_at_a_separator(path: &[u8], other: &[u8]) {
    let yes = policy::catalog_admission::descendant_path(path,other);
    proof {
        if other.len() > path.len() {
            let prefix = other@.subrange(0, path.len() as int);
            assert((prefix =~= path@) == (forall|i:int| 0 <= i < path.len() ==> #[trigger] path@[i] == other@[i]));
        }
    }
    assert(yes == (other.len() > path.len() && other@[path.len() as int] == 47u8 &&
        forall|i:int| 0 <= i < path.len() ==> #[trigger] path@[i] == other@[i]));
}

fn existing_registration_always_supplies_its_original_value(manifest: u64, input: Option<u64>) {
    use policy::catalog_admission::{registration, Registration};
    let choice = registration(Some(manifest), input);
    assert(choice == Registration::<u64, u64>::Retained(manifest));
}

fn missing_registration_requires_and_preserves_the_explicit_input(input: u64) {
    use policy::catalog_admission::{registration, Registration};
    let missing = registration::<u64, u64>(None, None);
    assert(missing is Missing);
    let choice = registration::<u64, u64>(None, Some(input));
    assert(choice == Registration::<u64, u64>::Initialize(input));
}

fn explicit_overrides_require_an_actual_registered_byte_match(selected: &[u8], saved: &[u8]) {
    use policy::catalog_admission::accepts_override;
    let inherited = accepts_override(None, None);
    let missing = accepts_override(Some(selected), None);
    let observed = accepts_override(Some(selected), Some(saved));
    assert(inherited && !missing);
    assert(observed == (selected@ == saved@));
}

fn missing_second_root_preserves_every_primary_byte(primary: Vec<u8>) {
    let ghost expected = primary@;
    let published = policy::consolidate_guides(primary, None);
    assert(published.is_ok() && published.unwrap()@ == expected);
}

fn both_root_guides_must_agree_on_the_actual_bytes(primary: Vec<u8>, other: &[u8]) {
    let ghost expected = primary@;
    let published = policy::consolidate_guides(primary, Some(other));
    assert(expected == other@ ==> published.is_ok() && published.unwrap()@ == expected);
    assert(expected != other@ ==> published.is_err());
}

fn expect(value: bool)
    requires value,
{ if !value { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn host_guide_edits_only_the_declared_standalone_lines() {
    use policy::{GuideEdit, guide_edit};
    // Two-character delimiters represent the positions found in the host's bytes.
    let bytes = [120u8,10u8,60u8,98u8,13u8,10u8,113u8,10u8,60u8,101u8,13u8,10u8,121u8];
    let edit = guide_edit(&bytes, 2, &[2], &[8], 2, 2);
    match edit {
        GuideEdit::Replace(start, end) => expect(start == 2 && end == 10),
        _ => expect(false),
    }
    let empty = guide_edit(&[], 0, &[], &[], 2, 2);
    expect(matches!(empty, GuideEdit::Append(false)));
    let append = guide_edit(&[120u8], 0, &[], &[], 2, 2);
    expect(matches!(append, GuideEdit::Append(true)));
    let duplicate = guide_edit(&bytes, 3, &[2, 8], &[8], 2, 2);
    expect(matches!(duplicate, GuideEdit::Malformed));
    let reversed = guide_edit(&bytes, 2, &[8], &[2], 2, 2);
    expect(matches!(reversed, GuideEdit::InvalidLine));
    let inline = guide_edit(&bytes, 2, &[3], &[8], 1, 2);
    expect(matches!(inline, GuideEdit::InvalidLine));
    let eof = guide_edit(&[60u8,10u8,62u8], 2, &[0], &[2], 1, 1);
    expect(matches!(eof, GuideEdit::Replace(0, 3)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn catalog_admission_preserves_unique_names_and_first_errors() {
    broadcast use byte_membership;
    use policy::catalog_admission::*;
    use std::collections::{BTreeMap, BTreeSet};
    let mut ids = BTreeSet::new();
    let mut paths = BTreeSet::new();
    let first = output(&mut ids,&mut paths,1u8,2u8,1); expect(first.is_ok());
    let duplicate = output(&mut ids,&mut paths,1u8,2u8,0);
    expect(matches!(duplicate,Err(OutputError::DuplicateId)));
    let path = output(&mut ids,&mut paths,3u8,2u8,0);
    expect(matches!(path,Err(OutputError::DuplicatePath)));
    let empty = output(&mut ids,&mut paths,4u8,9u8,0);
    expect(matches!(empty,Err(OutputError::EmptyRoots)));
    let root = root_output(true,"CLAUDE.md".as_bytes()); expect(matches!(root,Ok(true)));
    let reserved = root_output(false,"CLAUDE.md".as_bytes()); expect(reserved.is_err());
    let missing = finish_roots(0); expect(missing.is_err());
    let one = finish_roots(1); expect(one.is_ok());
    let two = finish_roots(2); expect(two.is_err());
    let mut locales = BTreeSet::new();
    let good = locale(&mut locales,1u8,false,false); expect(good.is_ok());
    let repeated = locale(&mut locales,1u8,true,true); expect(matches!(repeated,Err(LocaleError::Duplicate)));
    let bad_frame = locale(&mut locales,2u8,true,false); expect(matches!(bad_frame,Err(LocaleError::EmptyFrame)));
    let mut atoms: BTreeMap<u8,u8> = BTreeMap::new();
    let new = register_atom(&mut atoms,1,20); expect(new);
    let known = register_atom(&mut atoms,1,30); expect(!known);
    let mut variants = BTreeSet::new();
    let unpublished = variant(&locales,&mut variants,3); expect(matches!(unpublished,Err(VariantError::Unregistered)));
    let declared = variant(&locales,&mut variants,1); expect(declared.is_ok());
    let duplicate_variant = variant(&locales,&mut variants,1); expect(matches!(duplicate_variant,Err(VariantError::Duplicate)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn upstream_rows_preserve_mode_and_identity() {
    use policy::{Mode,Row};
    expect(policy::needs_feed(&Mode::All,0));
    expect(policy::needs_feed(&Mode::Only,1));
    expect(!policy::needs_feed(&Mode::Only,0));
    expect(!policy::needs_feed(&Mode::Off,1));
    let id: &[u8] = &[1,2]; let other: &[u8] = &[1,3]; let body: &[u8] = &[4];
    expect(policy::schema(id,id)); expect(!policy::schema(id,other));
    expect(matches!(policy::row(&Mode::All,id,body,None,None),Row::Publish));
    expect(matches!(policy::row(&Mode::All,id,body,Some(id),None),Row::Omit));
    expect(matches!(policy::row(&Mode::All,id,body,Some(other),Some(other)),Row::Publish));
    expect(matches!(policy::row(&Mode::Only,id,body,None,None),Row::Omit));
    expect(matches!(policy::row(&Mode::Only,id,body,Some(id),None),Row::Publish));
    expect(matches!(policy::row(&Mode::Off,id,body,Some(id),None),Row::Omit));
    expect(matches!(policy::row(&Mode::Only,id,body,None,Some(id)),Row::Invalid));
    expect(matches!(policy::row(&Mode::All,&[],body,None,None),Row::Invalid));
    expect(matches!(policy::row(&Mode::All,id,&[],None,None),Row::Invalid));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delimiter_at_any_offset_prevents_publication() {
    let marker: &[u8] = &[1,2];
    let leading: &[u8] = &[1,2,9];
    let middle: &[u8] = &[9,1,2,9];
    let trailing: &[u8] = &[9,1,2];
    let safe: &[u8] = &[9,1,3,9];
    proof {
        assert(policy::prefix_at(leading@,marker@,0));
        assert(policy::prefix_at(middle@,marker@,1));
        assert(policy::prefix_at(trailing@,marker@,1));
        assert forall|i:int| !#[trigger] policy::prefix_at(safe@,marker@,i) by {
            if policy::prefix_at(safe@,marker@,i) {
                assert(0 <= i <= 2);
                assert(safe@[i + 0] == marker@[0]);
                assert(safe@[i + 1] == marker@[1]);
                if i == 0 {} else if i == 1 {} else { assert(i == 2); }
            }
        }
    }
    expect(!policy::safe_projection(leading,marker));
    expect(!policy::safe_projection(middle,marker));
    expect(!policy::safe_projection(trailing,marker));
    expect(policy::safe_projection(safe,marker));
    expect(policy::safe_projection(&[],marker));
}
}

// The native root checks this version string against the actual --version process output.
#[cfg(verus_keep_ghost)]
#[path = "generation.rs"]
mod generation;

#[cfg(verus_keep_ghost)]
mod atomic;

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_process_preserves_failures_and_observes_exact_link_bytes() {
    use std::{
        fs,
        io::Write,
        os::unix::fs::symlink,
        process::{Command, Stdio},
    };
    for (case, code, stderr) in [
        ("code", 37, "compile failed\n"),
        ("signal", 143, "terminated\n"),
        ("missing", 127, "cargo: "),
        ("denied", 126, "cargo: "),
        (
            "target",
            1,
            "compile\nentry: line 7: CARGO_TARGET_DIR: unbound variable\n",
        ),
        (
            "temp",
            1,
            "compile\nhelp\nentry: line 9: RUNNER_TEMP: unbound variable\n",
        ),
        (
            "rules",
            1,
            "compile\nhelp\nmkdir\nentry: line 11: tmp/guide/.chrono-harness/rules.json: ",
        ),
        (
            "local",
            1,
            "compile\nhelp\nmkdir\nentry: line 12: tmp/guide/CLAUDE.md: ",
        ),
        (
            "ok",
            0,
            "compile\nhelp\nmkdir\nsync\nreadlink\nobserve\ncopy\n",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let tool = env!("CARGO_BIN_EXE_release_tool");
        fs::create_dir_all(root.join("target dir/release")).unwrap();
        for name in [
            "target dir/release/chrono-instructions",
            "mkdir",
            "readlink",
            "cp",
        ] {
            symlink(tool, root.join(name)).unwrap();
        }
        match case {
            "missing" => (),
            "denied" => fs::write(root.join("cargo"), b"").unwrap(),
            _ => symlink(tool, root.join("cargo")).unwrap(),
        }
        if case == "rules" {
            fs::create_dir_all(root.join("tmp/guide/.chrono-harness/rules.json")).unwrap();
        }
        if case == "local" {
            fs::create_dir_all(root.join("tmp/guide/CLAUDE.md")).unwrap();
        }
        let mut build = Command::new(env!("CARGO_BIN_EXE_build_release"));
        build
            .env_clear()
            .current_dir(root)
            .env("PATH", root)
            .env("REPLY", case)
            .args(["entry", "macos-aarch64", "dist dir"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if case != "target" {
            build.env("CARGO_TARGET_DIR", "target dir");
        }
        if case != "temp" {
            build.env("RUNNER_TEMP", "tmp");
        }
        let mut child = build.spawn().unwrap();
        let started = !matches!(case, "missing" | "denied");
        if started {
            child.stdin.take().unwrap().write_all(b"input").unwrap();
        }
        let output = child.wait_with_output().unwrap();
        let error = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(code), "{case}: {error}");
        assert_eq!(
            output.stdout,
            if started { &b"compiled\n"[..] } else { &[] },
            "{case}"
        );
        if matches!(case, "missing" | "denied" | "rules" | "local") {
            let detail = error
                .strip_prefix(stderr)
                .unwrap_or_else(|| panic!("{case}: {error}"));
            assert_eq!(detail.lines().count(), 1, "{case}: {error}");
            assert!(!detail.trim().is_empty());
        } else {
            assert_eq!(error, stderr, "{case}");
        }
        if case == "rules" {
            assert!(!root.join("tmp/guide/CLAUDE.md").exists());
        }
        if case == "local" {
            assert_eq!(
                fs::read(root.join("tmp/guide/.chrono-harness/rules.json")).unwrap(),
                b"{\"mode\":\"off\"}\n"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_removes_only_the_full_trailing_lf_suffix() {
    for (bytes, prefix) in [
        (&b""[..], &b""[..]),
        (b"\n\n", b""),
        (b"x\n\n", b"x"),
        (b"\xff\n\r\n\n", b"\xff\n\r"),
        (b"name ", b"name "),
    ] {
        assert_eq!(&bytes[..release_build::link_len(bytes)], prefix);
    }
}
