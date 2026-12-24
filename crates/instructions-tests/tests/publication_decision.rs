//! 与 IO 实现独立的恢复、释放边界预期；同源 Verus 和 Rust 均执行。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../instructions/src/publication_decision.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_instructions::publication_decision as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../../instructions/examples/publish_rules.rs"]
mod publish_rules;
#[cfg(verus_keep_ghost)]
use policy::publish_rules;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/publication_git.rs"]
mod publication_git;

#[path = "../../../.chrono-harness/ci/host_adapters.rs"]
mod host_adapters;

verus! {
#[cfg(verus_keep_ghost)]
fn command_errors_preserve_the_phase_and_original_exit(business: u8, cause: u32, logged: u8) {
    use policy::cli_entry::command_exit;
    use policy::runtime_log::StartupError;
    let write = |code: u8| -> (r: (u8,bool)) ensures r == (code, true), { (code, true) };
    let reported = command_exit::<u8,u32,_>(Err(StartupError::Reported), write);
    assert(reported == (2u8, None));
    let config = command_exit(Err(StartupError::Transport(cause)), write);
    assert(config == (2u8, Some(("E_LOG_CONFIG", cause, None))));
    let transport = command_exit(Ok((business, Err(cause))), write);
    assert(transport == (2u8, Some(("E_LOG_WRITE", cause, Some(business)))));
    let complete = command_exit::<u8,u32,_>(Ok((business, Ok(logged))), write);
    assert(complete == (logged, None));
    let lost = command_exit(Ok((business, Err(cause))),
        |code:u8| -> (r:(u8,bool)) ensures r == (code,false), { (code,false) });
    assert(lost == (1u8, None));
}

#[cfg(verus_keep_ghost)]
fn empty_transaction_rechecks_and_directory_only_work_stages(first: u8, later: u8) {
    use policy::transaction::transact;
    let check = |v: u8| -> (r: Result<(), u8>) ensures r == Err::<(),u8>(v), { Err(v) };
    let stage = |_: Vec<u8>, _: Vec<u8>, _: u8| -> (r: Result<Vec<u8>, u8>)
        ensures r == Err::<Vec<u8>,u8>(later), { Err(later) };
    let empty = transact(Vec::new(), Vec::new(), first, check, stage);
    assert(empty == Err::<Vec<u8>,u8>(first));
    let dirs = transact(Vec::new(), vec![7u8], first, check, stage);
    assert(dirs == Err::<Vec<u8>,u8>(later));
}

#[cfg(verus_keep_ghost)]
fn lost_stage_and_cleanup_failures_keep_the_initial_error(first: u8, later: u8) {
    use policy::transaction::{bound_stage, finish_stage, settle_install, Outcome, StageError};
    let missing = bound_stage((1, 2), Err(first), || later);
    assert(missing == Err::<(),u8>(first));
    let changed = bound_stage((1, 2), Ok((true, 1, 3)),
        || -> (e:u8) ensures e == later, { later });
    let rollback = settle_install(Err(first), |committed: bool| -> (r: Result<u8, u8>)
        ensures r == if committed { Err::<u8,u8>(later) } else { Ok(7u8) },
        { if committed { Err(later) } else { Ok(7) } });
    let lost = finish_stage(Ok(rollback), changed, || Ok(()));
    assert(lost == Err::<(), StageError<u8,u8>>(StageError::RolledBack(first, 7u8, Some(later))));
    let held = finish_stage(Ok(Outcome::<u8,u8>::Preserve(Some(first), later)), Ok(()), || Err(first));
    assert(held == Err::<(),StageError<u8,u8>>(StageError::Preserve(Some(first), later, None)));
    let failed = finish_stage(Err::<Outcome<u8,u8>,u8>(first), Ok(()),
        || -> (r: Result<(),u8>) ensures r == Err::<(),u8>(later), { Err(later) });
    assert(failed == Err::<(),StageError<u8,u8>>(StageError::Preparation(first, Some(later))));
}

#[cfg(verus_keep_ghost)]
fn staged_bytes_count_all_rows_and_a_replaced_original() {
    use policy::transaction::*;
    let original = Snapshot { bytes: vec![8u8,9u8], mode: 0, identity: String::new() };
    let changes = vec![
        FileChange::new(1u8, None, vec![4u8,5u8]),
        FileChange::alias(2u8, Some(original), false).unwrap(),
    ];
    let enough = fits(&changes,4);
    let short = fits(&changes,3);
    proof { reveal_with_fuel(staging_cost, 4); }
    assert(enough && !short);
}

#[cfg(verus_keep_ghost)]
fn a_missing_binding_must_not_fall_back_to_an_unrelated_directory(obj: &policy::transaction::Object) {
    use policy::transaction::*;
    let dirs = [2u8,8u8];
    let absent = |x: &u8| -> (yes:bool) ensures yes == (*x == 5u8), { *x == 5 };
    let missing = parent_binding(None, &dirs, absent);
    assert(missing matches Err(msg) && msg == "unbound publication parent");
    let same = |x: &u8| -> (yes:bool) ensures yes == (*x == 8u8), { *x == 8 };
    let existing = parent_binding(Some(obj), &dirs, same);
    assert(existing matches Ok(ParentBinding::Original(o)) && o == obj);
    assert(!same.ensures((&dirs@[1],),false));
    let planned = parent_binding(None, &dirs, same);
    assert(planned matches Ok(ParentBinding::Created(row)) && *row == 8u8);
    let skipped = parent_snapshot(&dirs, same, || Err::<u8,u8>(9u8));
    assert(skipped == Ok::<Option<u8>,u8>(None));
}

#[cfg(verus_keep_ghost)]
fn a_direct_child_has_no_parent_below_the_host() {
    use policy::transaction::ancestors;
    let shallow = [7u8];
    let deep = [7u8,6u8,5u8];
    let direct = ancestors(&shallow);
    let nested = ancestors(&deep);
    assert(direct.len() == 0);
    assert(nested@ == seq![6u8, 5u8]);
}

#[cfg(verus_keep_ghost)]
fn a_later_error_cannot_replace_the_first_rejected_output() {
    use policy::transaction::{map_rows, mapped, rejected};
    let rows = vec![5u8, 9u8, 2u8];
    let read = |i: usize, x: u8| -> (r: Result<u8,u8>)
        ensures r == if i == 0 { Ok(x) } else { Err(x) },
    { if i == 0 { Ok(x) } else { Err(x) } };
    let result = map_rows(rows, read);
    assert forall|prefix: Seq<u8>| #[trigger] mapped(rows@, &read, prefix) implies
        prefix.len() <= 1 by {
        assert forall|j:int| 0 <= j < prefix.len() implies #[trigger] prefix[j] == rows@[j] && j == 0 by {
            assert(read.ensures((j as usize, rows@[j]), Ok::<u8,u8>(prefix[j])));
        }
        if prefix.len() > 1 { assert(prefix[1] == rows@[1]); }
    }
    assert forall|e: u8| #[trigger] rejected(rows@, &read, e) implies e == 9u8 by {}
    assert(result == Err::<Vec<u8>,u8>(9u8));
}

#[cfg(verus_keep_ghost)]
fn registration_follows_all_changes_and_is_not_reencoded_for_an_existing_host() {
    use policy::transaction::finish_changes;
    let fresh = finish_changes(vec![1u8, 2u8], vec![3u8, 4u8], true,
        || -> (r: Result<u8,u8>) ensures r == Ok::<u8,u8>(5u8), { Ok(5) });
    assert(fresh matches Ok(all) && all@ == seq![1u8, 2u8, 3u8, 4u8, 5u8]);
    let kept = finish_changes(vec![1u8], vec![3u8], false, || Err::<u8,u8>(7));
    assert(kept matches Ok(all) && all@ == seq![1u8, 3u8]);
}

#[cfg(verus_keep_ghost)]
fn skipping_an_unchanged_guide_never_skips_the_alias_or_reorders_writes(
    guide: policy::transaction::FileChange<u8>, extra: policy::transaction::FileChange<u8>,
)
    requires policy::transaction::same_bytes(guide), policy::transaction::same_bytes(extra),
{
    use policy::transaction::{FileChange, partition, selected_changes};
    let link = FileChange::alias(1u8, None, false).unwrap();
    let doc = FileChange::new(2u8, None, Vec::new());
    let (writes, kept) = partition(vec![guide,link,extra,doc]);
    proof { reveal_with_fuel(selected_changes, 5); }
    assert(writes@ =~= seq![link, doc]);
    assert(kept@ =~= seq![guide, extra]);
}

#[cfg(verus_keep_ghost)]
fn a_retained_destination_fails_before_the_alias() {
    use policy::transaction::*;
    let read = |_: usize, v: u8| -> (r: Result<u8,u8>) ensures r == Ok::<u8,u8>(v), { Ok(v) };
    let keep = |_: usize, v: u8| -> (r: Result<u8,u8>) ensures r == Err::<u8,u8>(v), { Err(v) };
    let input = vec![1u8];
    let kept = vec![2u8];
    let result = bind_groups(input, kept, true, read, keep,
        || -> (r: Result<u8,u8>) ensures r == Err::<u8,u8>(3u8), { Err(3) });
    assert forall|a: Seq<u8>| #[trigger] mapped(kept@, &keep, a) implies a.len() == 0 by {
        assert forall|j:int| 0 <= j < a.len() implies #[trigger] kept@[j] != 2u8 by {
            assert(keep.ensures((j as usize, kept@[j]), Ok::<u8,u8>(a[j])));
        }
        assert(kept@[0] == 2u8);
    }
    assert forall|e: u8| !#[trigger] rejected(input@, &read, e) by {}
    assert forall|e: u8| #[trigger] rejected(kept@, &keep, e) implies e == 2u8 by {}
    assert(result == Err::<(Vec<u8>,Vec<u8>,Option<u8>),u8>(2u8));
}

#[cfg(verus_keep_ghost)]
fn a_registered_input_fails_before_the_retained_and_external_groups() {
    use policy::transaction::*;
    let check = |_: bool, _: usize, row: &u8| -> (r: Result<(),u8>)
        ensures r == Err::<(),u8>(*row), { Err(*row) };
    let inputs = [1u8];
    let result = recheck(&inputs, &[2u8], &[3u8], check, check);
    assert(!installed_prefix(&inputs, false, &check, 1)) by {
        if installed_prefix(&inputs, false, &check, 1) {
            assert forall|j:int| 0 <= j < 1 implies #[trigger] inputs@[j] != 1u8 by {
                assert(check.ensures((false, j as usize, &inputs@[j]), Ok::<(),u8>(())));
            }
            assert(inputs@[0] == 1u8);
        }
    }
    assert(result == Err::<(),u8>(1u8));
}

#[cfg(verus_keep_ghost)]
fn replacing_a_regular_guide_with_an_alias_needs_the_original_bytes(before: policy::transaction::Snapshot)
    requires before.bytes@.len() > 0,
{
    use policy::transaction::{After, FileChange};
    let length = before.bytes.len() as u64;
    let kept = FileChange::alias(1u8, None, true);
    assert(kept.is_none());
    let alias = FileChange::alias(1u8, Some(before), false).unwrap();
    let skipped = alias.unchanged();
    let short = alias.reserve_bytes(length - 1);
    let exact = alias.reserve_bytes(length);
    assert(!skipped && short.is_none() && exact == Some(0u64));
    let fresh = FileChange::new(2u8, None, Vec::new());
    let donor = FileChange::regular(3u8, None, Vec::new(), Some(0o640));
    assert(fresh.after matches After::Regular(_, m) && m == 0o600);
    assert(donor.after matches After::Regular(_, m) && m == 0o640);
}

#[cfg(verus_keep_ghost)]
fn subscriber_binds_the_digest_or_both_absences(bytes: [u8; 32]) {
    use policy::transaction::sync_inputs;
    let (saved, absent) = sync_inputs(1u8, 2u8, Some(bytes));
    let (empty, both) = sync_inputs(1u8, 2u8, None);
    assert(saved@.dom() == set![1u8] && saved@[1u8] == bytes);
    assert(absent@.dom() == set![2u8] && absent@[2u8].is_none());
    assert(empty@.dom().is_empty() && both@.dom() == set![1u8, 2u8]);
    assert(both@[1u8].is_none() && both@[2u8].is_none());
}

#[cfg(verus_keep_ghost)]
fn only_directories_can_skip_the_second_stamp(initial: policy::transaction::Stamp,
    changed: policy::transaction::Stamp, error: u8, id: &str, other: &str)
    requires initial != changed, vstd::utf8::encode_utf8(id@) != vstd::utf8::encode_utf8(other@),
{
    use policy::transaction::{stable_read, Stamp};
    let directory = stable_read(id, id, initial, true, || Err(error));
    let lost = stable_read(id, other, initial, true, || Err(error));
    let file = stable_read(id, id, initial, false,
        || -> (r: Result<Stamp, u8>) ensures r == Ok::<Stamp, u8>(initial), { Ok(initial) });
    let drift = stable_read(id, id, initial, false,
        || -> (r: Result<Stamp, u8>) ensures r == Ok::<Stamp, u8>(changed), { Ok(changed) });
    let unreadable = stable_read(id, id, initial, false,
        || -> (r: Result<Stamp, u8>) ensures r == Err::<Stamp, u8>(error), { Err(error) });
    let replaced = stable_read(id, other, initial, false, || Err(error));
    assert(directory == Ok::<bool, u8>(true) && lost == Ok::<bool, u8>(false));
    assert(file == Ok::<bool, u8>(true) && drift == Ok::<bool, u8>(false));
    assert(unreadable == Err::<bool, u8>(error) && replaced == Ok::<bool, u8>(false));
}

#[cfg(verus_keep_ghost)]
fn retained_files_exclude_aliases_and_special_mode_bits() {
    use policy::transaction::*;
    let ordinary = regular_input(true, 1);
    let linked = regular_input(true, 2);
    let alias = regular_input(false, 1);
    let permissions = retained_mode(0o107641);
    assert(ordinary.is_ok() && linked.is_err() && alias.is_err());
    assert((0o107641u32 & 0o777u32) == 0o641u32) by (bit_vector);
    assert(permissions == 0o641);
}

#[cfg(verus_keep_ghost)]
fn staged_limits_and_repair_outcomes() {
    use policy::transaction::*;
    let exact = reserve(10, 4, 6);
    let overflow = reserve(u64::MAX, u64::MAX, 1);
    let changed = install_mode(true, false, true);
    let lost = install_mode(false, true, false);
    let create = install_mode(false, true, true);
    let keep = undo(false, false, true);
    let restore = undo(true, true, false);
    let remove = undo(false, false, false);
    let prior = prior_state(false, false, true);
    assert(exact == Some(0u64) && overflow.is_none());
    assert(changed.is_none() && lost.is_none() && create == Some(false));
    assert(keep is RetainParent && restore is RenameBackup && remove is RemoveDirectory);
    assert(!prior);
}

#[cfg(verus_keep_ghost)]
fn installation_distinguishes_drift_from_unreadable_staging(expected: &policy::transaction::Object,
    changed: policy::transaction::Object, first: u8, later: u8)
    requires changed.mode != expected.mode,
{
    use policy::transaction::*;
    let bad = installation(Ok(Some(changed)), Some(expected), expected, || Err(later));
    let lost = installation(Err(first), None, expected, || Err(later));
    let unreadable = installation(Ok(None), None, expected,
        || -> (r: Result<Option<Object>, u8>) ensures r == Err::<Option<Object>, u8>(later), { Err(later) });
    let missing = installation(Ok(None), None, expected,
        || -> (r: Result<Option<Object>, u8>) ensures r == Ok::<Option<Object>, u8>(None), { Ok(None) });
    let wrong_type = original_parent(false, expected, || Err(later));
    assert(bad == Ok::<Option<bool>, u8>(None));
    assert(lost == Err::<Option<bool>, u8>(first));
    assert(unreadable == Err::<Option<bool>, u8>(later));
    assert(missing == Ok::<Option<bool>, u8>(None));
    assert(wrong_type == Ok::<bool, u8>(false));
}

#[cfg(verus_keep_ghost)]
fn replacement_requires_the_original_recovery_copy(old: &policy::transaction::Object,
    saved: &policy::transaction::Object, changed: policy::transaction::Object, error: u8)
    requires old.bytes.is_some(), saved.bytes == old.bytes, saved.mode == old.mode,
        changed.mode != saved.mode,
{
    use policy::transaction::*;
    let replace = Ok::<Option<bool>, u8>(Some(true));
    let create = backed_installation(Ok(Some(false)), None, None, || Err(error));
    let unprepared = backed_installation(replace, Some(old), None, || Err(error));
    let mismatched = backed_installation(replace, Some(old), Some(&changed), || Err(error));
    let missing = backed_installation(replace, Some(old), Some(saved),
        || -> (r: Result<Option<Object>, u8>) ensures r == Ok::<Option<Object>, u8>(None), { Ok(None) });
    let unreadable = backed_installation(replace, Some(old), Some(saved),
        || -> (r: Result<Option<Object>, u8>) ensures r == Err::<Option<Object>, u8>(error), { Err(error) });
    let drift = backed_installation(replace, Some(old), Some(saved),
        || -> (r: Result<Option<Object>, u8>) ensures r == Ok::<Option<Object>, u8>(Some(changed)), { Ok(Some(changed)) });
    assert(create == Ok::<Option<bool>, u8>(Some(false)));
    assert(unprepared == Ok::<Option<bool>, u8>(None) && mismatched == unprepared);
    assert(missing == unprepared && drift == unprepared);
    assert(unreadable == Err::<Option<bool>, u8>(error));
}

#[cfg(verus_keep_ghost)]
fn matching_copy_allows_only_a_planned_replacement(old: &policy::transaction::Object,
    saved: &policy::transaction::Object, actual: policy::transaction::Object, error: u8)
    requires old.bytes.is_some(), saved.bytes == old.bytes, saved.mode == old.mode, actual == *saved,
{
    use policy::transaction::*;
    let first = backed_installation(Err(error), None, None, || Ok(None));
    let skipped = backed_installation(Ok(None), None, None, || Err(error));
    let ready = backed_installation(Ok(Some(true)), Some(old), Some(saved),
        || -> (r: Result<Option<Object>, u8>) ensures r == Ok::<Option<Object>, u8>(Some(actual)), { Ok(Some(actual)) });
    assert(first == Err::<Option<bool>, u8>(error) && skipped == Ok::<Option<bool>, u8>(None));
    assert(ready == Ok::<Option<bool>, u8>(Some(true)));
}

#[cfg(verus_keep_ghost)]
fn binding_errors_before_and_after_publication_are_distinct(first: u8, last: u8) {
    use policy::transaction::install_plan;
    let none: [u8; 0] = [];
    let visit = |_file: bool, _index: usize, _value: &u8| -> Result<(), u8> { Ok(()) };
    let before = install_plan(&none, &none, Err(first), || Err(last), visit);
    let after = install_plan(&none, &none, Ok(()),
        || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(last), { Err(last) }, visit);
    assert(before == Err::<(), u8>(first));
    assert(after == Err::<(), u8>(last));
}

#[cfg(verus_keep_ghost)]
fn interrupted_file_recovery_keeps_the_publication_and_the_backup(path: u32, error: u8) {
    use policy::transaction::*;
    let empty = Settlement { published: Vec::new(), unrestored: Vec::new(), recovery: Vec::new() };
    let file = record(empty, true, true, path, Some((path, Some(1u8), error)));
    let parent = record(file, false, true, 0, None);
    let missing = record(parent, true, false, 0, None);
    assert(missing.published@ == seq![path]);
    assert(missing.unrestored@ == seq![path]);
    assert(missing.recovery@ == seq![1u8, error]);
}

#[cfg(verus_keep_ghost)]
fn recovery_keeps_observation_failures_and_both_original_errors(first: u8, later: u8) {
    use policy::transaction::*;
    let missing = decide_repair(false, true, false, true, Ok::<bool, u8>(false), false);
    let unreadable = decide_repair(true, true, false, true, Err(later), true);
    let fresh = decide_repair(false, false, true, true, Ok::<bool, u8>(false), false);
    assert(missing matches Ok(policy::Repair::Preserve));
    assert(unreadable == Err::<policy::Repair, u8>(later));
    assert(fresh matches Ok(policy::Repair::Restore));
    let failed = outcome::<u8, u8>(Err(first), Err(later));
    assert(failed == Outcome::<u8, u8>::Preserve(Some(first), later));
    let committed = outcome::<u8, u8>(Ok(()), Err(later));
    assert(committed == Outcome::<u8, u8>::Preserve(None, later));
}

#[cfg(verus_keep_ghost)]
fn commit_observation_matches_only_the_complete_original_identity(
    identity: &[u8], other: &[u8], digest: &[u8; 32], changed: &[u8; 32],
) {
    use policy::transaction::same_observation;
    let expected = (identity, 0o644u32, Some(digest));
    let exact = same_observation(expected, expected);
    let mode_drift = same_observation((identity, 0o600, Some(digest)), expected);
    let no_bytes = same_observation((identity, 0o644, None), expected);
    let identity_check = same_observation((other, 0o644, Some(digest)), expected);
    let contents_check = same_observation((identity, 0o644, Some(changed)), expected);
    assert(exact && !mode_drift && !no_bytes);
    assert(identity_check == (identity@ == other@));
    assert(contents_check == (digest@ == changed@));
}

#[cfg(verus_keep_ghost)]
fn publication_requires_a_checkout_and_a_positive_diff(first: u8, later: u8) {
    use publish_rules::{Change, checkout, submit};
    let git = |c: Change| -> (r: Result<(), u8>)
        ensures r == if c is Fetch { Err::<(), u8>(first) }
            else if c is Commit { Err(later) } else { Ok(()) },
    { match c { Change::Fetch => Err(first), Change::Commit => Err(later), _ => Ok(()) } };
    let stale = checkout(false, || Err(later), &git);
    assert(stale == Ok::<bool, u8>(false));
    let failed = checkout(true, || -> (r: Result<bool, u8>)
        ensures r == Ok::<bool, u8>(true), { Ok(true) }, &git);
    assert(failed == Err::<bool, u8>(first));
    let stopped = submit(failed, &git, || Err(later), || Err(later));
    assert(stopped == Err::<(), u8>(first));
    let fresh = checkout(true, || -> (r: Result<bool, u8>)
        ensures r == Ok::<bool, u8>(false), { Ok(false) }, &git);
    assert(fresh == Ok::<bool, u8>(true));
    let stage = || -> (r: Result<(), u8>) ensures r == Ok::<(), u8>(()), { Ok(()) };
    let clean = submit(fresh, &git, stage, || -> (r: Result<bool, u8>)
        ensures r == Ok::<bool, u8>(false), { Ok(false) });
    assert(clean == Ok::<(), u8>(()));
    let changed = submit(fresh, &git, stage, || -> (r: Result<bool, u8>)
        ensures r == Ok::<bool, u8>(true), { Ok(true) });
    assert(changed == Err::<(), u8>(later));
}

#[cfg(verus_keep_ghost)]
fn publication_retains_the_failed_locale_and_first_bad_write(code: u8, first: u8, later: u8) {
    use publish_rules::{Asset, Package, prepare, rendered, write_package};
    let failed = rendered(code, 2u8, first);
    if code != 0 { assert(failed == Err::<u8, u8>(first)); }
    let inputs = prepare(|item: Asset| -> (r: Result<u8, u8>)
        ensures r == if item is Chinese { Ok::<u8, u8>(1u8) }
            else if item is English { Err(first) } else { Err(later) },
    { match item { Asset::Chinese => Ok(1), Asset::English => Err(first), _ => Err(later) } });
    assert(inputs matches Err(e) && e == first);
    let p = Package { chinese: 1u8, english: 2u8, attribution: 3u8, license: 4u8 };
    let writes = write_package(p, |item: Asset, data: u8| -> (r: Result<(), u8>)
        ensures r == if (item is Chinese && data == 1) || (item is English && data == 2) {
            Ok::<(), u8>(())
        } else if item is Attribution && data == 3 { Err(first) } else { Err(later) },
    {
        match item {
            Asset::Chinese if data == 1 => Ok(()),
            Asset::English if data == 2 => Ok(()),
            Asset::Attribution if data == 3 => Err(first),
            _ => Err(later),
        }
    });
    assert(writes == Err::<(), u8>(first));
}

#[cfg(verus_keep_ghost)]
fn hosted_publication_follows_observed_refs_and_diff(current: bool, existing: bool, code: i32) {
    let base = publish_rules::publication_base(current, existing);
    if !current { assert(base is Stale); }
    else if existing { assert(base is Existing); }
    else { assert(base is First); }
    let change = publish_rules::staged_change(code);
    if code == 0 { assert(change == Some(false)); }
    else if code == 1 { assert(change == Some(true)); }
    else { assert(change == None::<bool>); }
}

#[cfg(verus_keep_ghost)]
fn changed_digest_at_any_byte_rejects(before: &[u8; 32], after: &[u8; 32], at: usize)
    requires at < 32, before@[at as int] != after@[at as int],
{
    let accepted = policy::transaction::same_digest(Some(before), Some(after));
    assert(!accepted);
}

#[cfg(verus_keep_ghost)]
fn equal_and_absent_digests(bytes: &[u8; 32]) {
    let identical = policy::transaction::same_digest(Some(bytes), Some(bytes));
    assert(identical);
    let both_absent = policy::transaction::same_digest(None, None);
    assert(both_absent);
    let missing_right = policy::transaction::same_digest(Some(bytes), None);
    assert(!missing_right);
    let missing_left = policy::transaction::same_digest(None, Some(bytes));
    assert(!missing_left);
}

#[cfg(verus_keep_ghost)]
fn registered_inputs_and_aliases_require_the_expected_digest(
    object: policy::transaction::Object, digest: &[u8; 32], other: &[u8; 32],
)
    requires object.bytes matches Some(bytes) && bytes@ == digest@, other@ != digest@,
{
    use policy::transaction::*;
    let ordinary = literal_alias(false, &object, digest);
    let alias = literal_alias(true, &object, digest);
    let wrong_name = literal_alias(true, &object, other);
    assert(!ordinary && alias && !wrong_name);
    let missing = registered_object(None, digest);
    let ok = registered_object(Some(object), digest);
    assert(missing == Err::<Object, &str>("registered input disappeared"));
    assert(ok == Ok::<Object, &str>(object));
}

#[cfg(verus_keep_ghost)]
fn changed_or_unreadable_bindings_cannot_pass(
    object: policy::transaction::Object, digest: &[u8; 32], error: u8,
)
    requires !(object.bytes matches Some(bytes) && bytes@ == digest@),
{
    use policy::transaction::*;
    let absent = check_object::<u8>(Ok(None), None);
    let lost = check_object::<u8>(Ok(None), Some(&object));
    let unreadable = check_object(Err(error), None);
    let changed = registered_object(Some(object), digest);
    assert(absent == Ok::<bool, u8>(true) && lost == Ok::<bool, u8>(false));
    assert(unreadable == Err::<bool, u8>(error));
    assert(changed == Err::<Object, &str>("registered input changed during preparation"));
}

#[cfg(verus_keep_ghost)]
fn external_bindings_reject_a_redirect_even_for_the_same_file(
    expected: &policy::transaction::ExternalInput, current: &policy::transaction::ExternalInput,
)
    requires current.resolved@ != expected.resolved@,
{
    use policy::transaction::external_matches;
    let exact = external_matches(expected, expected);
    let redirected = external_matches(current, expected);
    assert(exact && !redirected);
}

// Bind both entry points and the actual input to required_consumers.
pub fn native_recipe() -> (&'static str, &'static str, &'static str) {
    (include_str!("../../../check.sh"),
     include_str!("../../../.chrono-harness/ci/native.sh"),
     include_str!("../../../.chrono-harness/ci/native-check.json"))
}

#[cfg(verus_keep_ghost)]
fn exact_native_result(lines: &[&[u8]], expected: &[u8], at: usize)
    requires at < lines.len(), lines@[at as int]@ == expected@,
{
    let present = policy::required_consumers::has_line(lines, expected);
    assert(present);
}

#[cfg(verus_keep_ghost)]
fn absent_native_result(lines: &[&[u8]], expected: &[u8])
    requires forall|j: int| 0 <= j < lines.len() ==> lines@[j]@ != expected@,
{
    let present = policy::required_consumers::has_line(lines, expected);
    assert(!present);
}

#[cfg(verus_keep_ghost)]
fn required_names_stop_at_the_first_gap(name: String) {
    use policy::required_consumers::{Coverage, coverage};
    let none = coverage(&[], &[]);
    assert(none is Empty);
    let invalid = coverage(&[], &[None, Some(name.clone())]);
    assert(invalid is InvalidName);
    let names = [Some(name), None];
    let missing = coverage(&[], &names);
    assert(missing matches Coverage::Missing(n) && n@ == name@);
}

#[cfg(verus_keep_ghost)]
fn abnormal_git_status_is_never_a_change() {
    let lost = publish_rules::git_code(None);
    let result = publish_rules::staged_change(lost);
    assert(lost == -1 && result.is_none());
    let failed = publish_rules::git_code(Some(37));
    assert(failed == 37);
}

fn expect_true(actual: bool)
    requires actual,
{
    if !actual { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn failing_output_takes_priority_over_every_cli_or_log_result(business: u8, error: Option<u64>) {
    let (exit, message) = policy::finish_cli(false, error, business);
    assert(exit == 1 && message.is_none());
}

#[cfg(verus_keep_ghost)]
fn written_output_preserves_the_business_exit_or_original_logging_error(business: u8, id: u64) {
    let (ok, untouched) = policy::finish_cli::<u64>(true, None, business);
    assert(ok == business && untouched.is_none());
    let (failed, original) = policy::finish_cli(true, Some(id), business);
    assert(failed == 2 && original == Some(id));
}

#[cfg(verus_keep_ghost)]
fn startup_keeps_lookup_build_and_child_errors(first: u64, second: u64) {
    use policy::runtime_log::{configured, dispatch_session};
    let denied = configured(Err::<u8, u64>(first),
        |_: &u64| -> (r: bool) ensures !r, { false },
        || -> (r: Result<u8, u64>) ensures r.is_ok(), { Ok(1) });
    assert(denied == Err::<Option<u8>, u64>(first));
    let absent = configured(Err::<u8, u64>(first),
        |_: &u64| -> (r: bool) ensures r, { true },
        || -> (r: Result<u8, u64>) ensures r.is_ok(), { Ok(1) });
    let direct = dispatch_session(absent,
        || -> (r: Result<u8, u64>) ensures r == Ok::<u8, u64>(7), { Ok(7) },
        |_: u8| -> (r: Result<u8, u64>) ensures r.is_err(), { Err(first) });
    assert(direct == Ok::<u8, u64>(7));
    let bad = configured(Ok::<u8, u64>(0),
        |_: &u64| -> (r: bool) ensures r, { true },
        || -> (r: Result<u8, u64>) ensures r == Err::<u8, u64>(first), { Err(first) });
    let rejected = dispatch_session(bad,
        || -> (r: Result<u8, u64>) ensures r.is_ok(), { Ok(0) },
        |_: u8| -> (r: Result<u8, u64>) ensures r.is_ok(), { Ok(1) });
    assert(rejected == Err::<u8, u64>(first));
    let selected = configured(Ok::<u8, u64>(0),
        |_: &u64| -> (r: bool) ensures r, { true },
        || -> (r: Result<u8, u64>) ensures r == Ok::<u8, u64>(2), { Ok(2) });
    let failed = dispatch_session(selected,
        || -> (r: Result<u8, u64>) ensures r.is_ok(), { Ok(0) },
        |c: u8| -> (r: Result<u8, u64>) ensures c == 2 ==> r == Err::<u8, u64>(second),
            { Err(second) });
    assert(failed == Err::<u8, u64>(second));
}

#[cfg(verus_keep_ghost)]
fn logging_frames_retain_the_exit_and_the_first_failed_write(code: u8, failure: u64) {
    use policy::runtime_log::{ready_frame, send_frames, write_streams};
    proof { reveal_strlit(""); reveal_strlit("log"); }
    let bad = ready_frame(&[125u8], |_: &[u8]| -> (v: Result<bool, u64>)
        ensures v == Ok::<bool, u64>(true), { Ok(true) });
    assert(bad == Ok::<bool, u64>(false));
    let malformed = ready_frame(&[123u8, 10u8], |_: &[u8]| -> (v: Result<bool, u64>)
        ensures v == Err::<bool, u64>(failure), { Err(failure) });
    assert(malformed == Err::<bool, u64>(failure));
    let silent = send_frames(0u8, "", code,
        |_: u8, _: &str| -> (v: Result<u8, u64>)
            ensures v == Err::<u8, u64>(failure), { Err(failure) },
        |w: u8, n: u8| -> (v: Result<(), u64>)
            ensures v.is_ok() == (w == 0 && n == code),
            { if w == 0 && n == code { Ok(()) } else { Err(failure) } });
    assert(silent.is_ok());
    let failed = send_frames(0u8, "log", code,
        |_: u8, _: &str| -> (v: Result<u8, u64>)
            ensures v == Err::<u8, u64>(failure), { Err(failure) },
        |_: u8, _: u8| -> (v: Result<(), u64>) ensures v.is_ok(), { Ok(()) });
    assert(failed == Err::<(), u64>(failure));
    let terminal = send_frames(0u8, "log", code,
        |_: u8, _: &str| -> (v: Result<u8, u64>)
            ensures v == Ok::<u8, u64>(1u8), { Ok(1) },
        |w: u8, n: u8| -> (v: Result<(), u64>)
            ensures v == if w == 1 && n == code { Err::<(), u64>(failure) } else { Ok(()) },
            { if w == 1 && n == code { Err(failure) } else { Ok(()) } });
    assert(terminal == Err::<(), u64>(failure));
    let failed_stderr = write_streams(b"o", b"e",
        |_: &[u8]| -> (v: bool) ensures v, { true },
        |_: &[u8]| -> (v: bool) ensures !v, { false });
    assert(!failed_stderr);
}

#[cfg(verus_keep_ghost)]
fn failed_logging_keeps_the_first_error_and_reports_only_the_owners_code(
    business: u8, first: u64, second: u64,
) {
    use policy::runtime_log::{Delivery, Startup, finish_session, startup_failure};
    let handled = startup_failure(first, Ok(Some(2)));
    assert(handled == Startup::<u64>::Reported);
    let start = startup_failure(first, Ok(None));
    assert(start == Startup::Rejected(None, first));
    let lost = startup_failure(first, Err(second));
    assert(lost == Startup::WaitFailed(second));
    let both = finish_session(business, Err(first),
        || -> (r: Result<Option<i32>, u64>) ensures r == Err::<Option<i32>, u64>(second),
        { Err(second) });
    assert(both == Err::<u8, Delivery<u64>>(Delivery::Transport(first)));
    let wait_only = finish_session(business, Ok(()),
        || -> (r: Result<Option<i32>, u64>) ensures r == Err::<Option<i32>, u64>(second),
        { Err(second) });
    assert(wait_only == Err::<u8, Delivery<u64>>(Delivery::Transport(second)));
    let signal = finish_session(business, Ok(()),
        || -> (r: Result<Option<i32>, u64>) ensures r == Ok::<Option<i32>, u64>(None),
        { Ok(None) });
    assert(signal == Err::<u8, Delivery<u64>>(Delivery::Unexpected(None)));
}

#[cfg(verus_keep_ghost)]
fn completed_diagnostics_session_preserves_business_or_reports_logging_failure(business: u8, other: i32) {
    let ok = policy::runtime_log::session_exit(business, Some(business as i32));
    assert(ok == Some(business));
    let failed = policy::runtime_log::session_exit(business, Some(2));
    assert(failed == Some(2u8));
    let signal = policy::runtime_log::session_exit(business, None);
    assert(signal.is_none());
    let unexpected = policy::runtime_log::session_exit(business, Some(other));
    if other != business as i32 && other != 2 { assert(unexpected.is_none()); }
}

#[cfg(verus_keep_ghost)]
fn command_stream_failure_has_precedence_and_success_retains_the_real_outcome(business: u8, status: u8, error: u64) {
    let transport = policy::cli_entry::stream_result(true, Err(error), business);
    assert(transport == (2u8, Some(error)));
    let lost = policy::cli_entry::stream_result(false, Err(error), business);
    assert(lost == (1u8, None::<u64>));
    let exact = policy::cli_entry::stream_result::<u64>(true, Ok(status), business);
    assert(exact == (status,None::<u64>));
    let write = policy::cli_entry::stream_result::<u64>(false, Ok(status), business);
    assert(write == (1u8,None::<u64>));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn rollback_only_replaces_the_exact_installed_object() {
    let untouched = policy::repair(true, false, false, false);
    let fresh = policy::repair(false, true, true, false);
    let lost_original = policy::repair(false, true, false, false);
    let drift = policy::repair(false, false, true, false);
    let missing = policy::repair(false, false, false, false);
    expect_true(matches!(untouched, policy::Repair::Leave));
    expect_true(matches!(fresh, policy::Repair::Restore));
    expect_true(matches!(lost_original, policy::Repair::Preserve));
    expect_true(matches!(drift, policy::Repair::Preserve));
    expect_true(matches!(missing, policy::Repair::Preserve));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn immutable_commit_never_rolls_back_and_requires_installed_identity() {
    let installed = policy::repair(false, true, true, true);
    let original = policy::repair(true, false, true, true);
    let missing = policy::repair(false, false, false, true);
    expect_true(matches!(installed, policy::Repair::Leave));
    expect_true(matches!(original, policy::Repair::Preserve));
    expect_true(matches!(missing, policy::Repair::Preserve));
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[should_panic]
fn expectations_have_a_real_failure_branch() { expect_true(false); }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_prepares_both_locales_before_checkout_and_writes_each_exact_asset() {
    use chrono_instructions::CliOutput;
    use publish_rules::{GitResult, run};
    use std::{
        cell::Cell,
        env::VarError,
        ffi::OsStr,
        io,
        process::{ExitCode, Termination},
    };

    let sequence = [
        "publish-rules",
        "publish-rules --locale en",
        "docs/licenses/methodology-attribution.md",
        "docs/licenses/trureturing-Apache-2.0.txt",
        "ls-remote",
        "ls-remote",
        "switch",
        "rules.json",
        "rules.en.json",
        "methodology-attribution.md",
        "trureturing-Apache-2.0.txt",
        "add",
        "diff",
        "-c",
        "push",
    ];
    for stop in [
        None,
        Some(0),
        Some(1),
        Some(2),
        Some(3),
        Some(7),
        Some(8),
        Some(9),
        Some(10),
        Some(14),
    ] {
        let offset = Cell::new(0);
        let visit = |op: &str| {
            let i = offset.get();
            assert_eq!(op, sequence[i]);
            offset.set(i + 1);
            if Some(i) == stop {
                Err(io::Error::other(op.to_owned()))
            } else {
                Ok(i)
            }
        };
        let result = run(
            Ok("checked".into()),
            |args| {
                let command = match args {
                    [op] if op == OsStr::new("publish-rules") => "publish-rules",
                    [op, flag, lang]
                        if op == OsStr::new("publish-rules")
                            && flag == OsStr::new("--locale")
                            && lang == OsStr::new("en") =>
                    {
                        "publish-rules --locale en"
                    }
                    _ => panic!("unexpected arguments {args:?}"),
                };
                match visit(command) {
                    Ok(i) => CliOutput {
                        exit_code: 0,
                        stdout: ["中", "EN"][i].into(),
                        stderr: String::new(),
                    },
                    Err(e) => CliOutput {
                        exit_code: 7,
                        stdout: "unused".into(),
                        stderr: e.to_string(),
                    },
                }
            },
            |path| Ok(vec![0xff, visit(path.to_str().unwrap())? as u8]),
            |args| {
                let i = visit(args[0])?;
                Ok(GitResult {
                    code: i32::from(args[0] == "diff"),
                    stdout: if i == 4 {
                        "checked".into()
                    } else {
                        String::new()
                    },
                })
            },
            |path, data| {
                let bytes: &[u8] = match path {
                    "rules.json" => "中".as_bytes(),
                    "rules.en.json" => b"EN",
                    "methodology-attribution.md" => &[0xff, 2],
                    "trureturing-Apache-2.0.txt" => &[0xff, 3],
                    _ => panic!("unexpected output {path}"),
                };
                assert_eq!(data, bytes);
                visit(path)?;
                Ok(())
            },
        );
        if let Some(i) = stop {
            assert_eq!(offset.get(), i + 1);
            assert_eq!(result.unwrap_err().to_string(), sequence[i]);
        } else {
            assert_eq!(offset.get(), sequence.len());
            assert_eq!(result.report(), ExitCode::SUCCESS);
        }
    }
    let missing = run(
        Err(VarError::NotPresent),
        |_| panic!("generated without source"),
        |_| panic!("read without source"),
        |_| panic!("invoked Git without source"),
        |_, _| panic!("wrote without source"),
    );
    assert!(missing.as_ref().unwrap_err().is::<VarError>());
    assert_eq!(missing.report(), ExitCode::FAILURE);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_aborts_on_the_first_failed_git_or_staging_operation() {
    use publish_rules::{GitResult, publish};
    use std::{cell::RefCell, io};

    for existing in [false, true] {
        let mut expected = vec!["ls-remote", "ls-remote"];
        if existing {
            expected.push("fetch");
        }
        expected.extend(["switch", "stage", "add", "diff", "-c", "push"]);
        for stop in 0..expected.len() {
            for transport in [false, true] {
                let calls = RefCell::new(Vec::new());
                let visit = |op: &str| {
                    let mut calls = calls.borrow_mut();
                    calls.push(op.to_string());
                    calls.len() == stop + 1
                };
                let error = publish(
                    "checked",
                    |args| {
                        if visit(args[0]) {
                            if transport {
                                return Err(io::Error::other("transport"));
                            }
                            return Ok(GitResult {
                                code: 73,
                                stdout: "checked".into(),
                            });
                        }
                        let stdout = match args {
                            ["ls-remote", "origin", "refs/heads/dev"] => "checked",
                            ["ls-remote", "--heads", ..] if existing => "published",
                            _ => "",
                        };
                        Ok(GitResult {
                            code: i32::from(args[0] == "diff"),
                            stdout: stdout.into(),
                        })
                    },
                    || {
                        if visit("stage") {
                            return Err(io::Error::other("stage"));
                        }
                        Ok(())
                    },
                )
                .unwrap_err();
                let reason = match expected[stop] {
                    "stage" => "stage",
                    _ if transport => "transport",
                    _ => "git exited with 73",
                };
                assert_eq!(error.to_string(), reason);
                assert_eq!(&*calls.borrow(), &expected[..=stop]);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checked_rule_publication_does_not_push_stale_unchanged_or_failed_data() {
    use publish_rules::{GitResult, publish};
    // Each invocation supplies the actual command boundary. The test never runs Git.
    for (dev, existing, diff, stages, pushes, ok) in [
        ("newer", true, 1, false, false, true),
        ("checked", false, 1, true, true, true),
        ("checked", true, 1, true, true, true),
        ("checked", true, 0, true, false, true),
        ("checked", true, 128, true, false, false),
    ] {
        let calls = std::cell::RefCell::new(Vec::new());
        let mut staged = false;
        let result = publish(
            "checked",
            |args| {
                calls.borrow_mut().push(args.to_vec().join(" "));
                let (code, stdout) = match args {
                    ["ls-remote", "origin", "refs/heads/dev"] => {
                        (0, format!("{dev}\trefs/heads/dev\n"))
                    }
                    [
                        "ls-remote",
                        "--heads",
                        "origin",
                        "refs/heads/published-rules",
                    ] => (
                        0,
                        if existing {
                            "base\trefs/heads/published-rules\n"
                        } else {
                            ""
                        }
                        .into(),
                    ),
                    ["diff", "--cached", "--quiet"] => (diff, String::new()),
                    _ => (0, String::new()),
                };
                Ok(GitResult { code, stdout })
            },
            || {
                staged = true;
                Ok(())
            },
        );
        assert_eq!(result.is_ok(), ok);
        assert_eq!(staged, stages);
        let mut expected = vec!["ls-remote origin refs/heads/dev"];
        if stages {
            expected.push("ls-remote --heads origin refs/heads/published-rules");
            if existing {
                expected.extend([
                    "fetch --no-tags --depth=1 origin refs/heads/published-rules",
                    "switch --detach FETCH_HEAD",
                ]);
            } else {
                expected.push("switch --orphan published-rules");
            }
            expected.extend([
                "add -- rules.json methodology-attribution.md trureturing-Apache-2.0.txt rules.en.json",
                "diff --cached --quiet",
            ]);
            if pushes {
                expected.extend(["-c user.name=github-actions -c user.email=41898282+github-actions[bot]@users.noreply.github.com commit -m Publish rules from checked", "push origin HEAD:refs/heads/published-rules"]);
            }
        }
        assert_eq!(calls.into_inner(), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../../instructions/examples/required_consumers.rs"]
mod required_consumers;

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_recipe_requires_actual_success_for_each_registered_consumer() {
    let (entry, inner, declaration) = native_recipe();
    assert!(entry.contains("component-check-v1"));
    assert!(inner.contains("component-check-inner-v1"));
    let request: serde_json::Value = serde_json::from_str(declaration).unwrap();
    assert_eq!(request["product"], "crates/instructions/Cargo.toml");
    assert_eq!(request["inner"]["path"], ".chrono-harness/ci/native.sh");
    assert_eq!(request["dependencies"]["format_each"], true);
    let names: Vec<_> = request["consumers"]["required"]
        .as_array()
        .unwrap()
        .iter()
        .map(|name| name.as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        [
            "atomic::late_extra_output_failure_rolls_back_nested_directories_and_prior_outputs",
            "guide_and_feed_share_the_exact_resolved_projection",
            "a_deep_catalog_uses_the_same_order_on_a_small_thread_stack",
            "atomic::graph_integrity_includes_unselected_atoms_and_diagnoses_chains",
            "atomic::layout_rejects_invalid_placement_locale_and_depth_before_any_writes",
            "atomic::invalid_skill_metadata_and_format_bindings_fail_without_writes",
            "input_drift_before_commit_rolls_back_without_touching_the_external_edit",
            "signed_identity_survives_account_switches_and_rejects_forgery_and_relocation",
            "raw_event_reader_checks_every_captured_identity",
            "live_rule_selection_follows_upstream_and_preserves_local_work",
            "root_guides_follow_published_selection_without_losing_host_text",
            "registered_guide_and_catalog_failures_preserve_the_entire_host",
            "catalog_admission_preserves_unique_names_and_first_errors",
            "cli_runtime_uses_the_selected_host_and_public_diagnostics_command",
            "public_log_session_preserves_command_streams_and_joins_every_started_process",
        ]
    );
    let receipts: Vec<_> = names
        .iter()
        .map(|name| format!("test {name} ... ok"))
        .collect();
    for (i, row) in receipts.iter().enumerate() {
        let lines: Vec<_> = receipts.iter().map(|s| s.as_bytes()).collect();
        assert!(required_consumers::has_line(&lines, row.as_bytes()));
        let mut missing = lines;
        missing[i] = b"test other ... ok";
        assert!(!required_consumers::has_line(&missing, row.as_bytes()));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn consumer_process_checks_every_name_in_argument_order() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt, process::Command};
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("native output");
    let check = |args: &[&OsStr], expected: Option<&str>| {
        let output = Command::new(env!("CARGO_BIN_EXE_required_consumers"))
            .env_clear()
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap();
        assert!(output.stdout.is_empty());
        let error = String::from_utf8(output.stderr).unwrap();
        assert_eq!(
            output.status.code(),
            Some(i32::from(expected.is_some())),
            "{args:?} {error}"
        );
        match expected {
            None => assert!(error.is_empty()),
            Some(message) => assert!(error.contains(message), "{args:?} {error}"),
        }
    };
    let file = log.as_os_str();
    let a = OsStr::new("first");
    let b = OsStr::new("second");
    let bad = OsStr::from_bytes(&[0xff]);
    let missing = "E_VERUS_COVERAGE: missing passed test second";
    check(&[], Some("expected libtest output path"));
    check(&[file], Some("NotFound"));
    std::fs::write(
        &log,
        b"test first ... ok\ntest second ... ignored\ntest second ... ok \n",
    )
    .unwrap();
    check(&[file], Some("expected named consumers"));
    check(&[file, a, b], Some(missing));
    check(&[file, b, bad], Some(missing));
    check(&[file, a, bad, b], Some("non-UTF-8 test name"));
    std::fs::write(&log, b"\xff\ntest second ... ok\ntest first ... ok").unwrap();
    check(&[file, a, b, a], None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_process_reports_source_and_git_failures_before_checkout() {
    use std::{fs, os::unix::fs::symlink, process::Command};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    symlink(env!("CARGO_BIN_EXE_publication_git"), root.join("git")).unwrap();
    for (reply, error) in [
        ("missing", Some("NotPresent")),
        ("signal", Some("git exited with -1")),
        ("failed", Some("git exited with 37")),
        ("invalid", Some("FromUtf8Error")),
        ("stale", None),
    ] {
        let host = root.join(reply);
        let licenses = host.join("docs/licenses");
        fs::create_dir_all(&licenses).unwrap();
        fs::write(licenses.join("methodology-attribution.md"), b"source").unwrap();
        fs::write(licenses.join("trureturing-Apache-2.0.txt"), b"license").unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_publish_rules"));
        command
            .env_clear()
            .env("PATH", root)
            .env("REPLY", reply)
            .current_dir(&host);
        if reply != "missing" {
            command.env("SOURCE_SHA", "checked");
        }
        let output = command.output().unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(
            output.status.code(),
            Some(i32::from(error.is_some())),
            "{reply}: {stderr}"
        );
        assert!(output.stdout.is_empty());
        assert_eq!(
            host.join("observed").exists(),
            reply != "missing",
            "{stderr}"
        );
        assert_eq!(stderr.contains("fixture: observed dev"), reply != "missing");
        if let Some(message) = error {
            assert!(stderr.contains(message), "{reply}: {stderr}");
        } else {
            assert_eq!(stderr, "fixture: observed dev\n");
        }
        assert!(!host.join("rules.json").exists());
    }
}
