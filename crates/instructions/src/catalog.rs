#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_set_inv};

verus! {
pub open spec fn id_byte(b: u8) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 45 || b == 46 || b == 95
}

pub(crate) fn valid_id(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() > 0 && forall|i:int| 0 <= i < bytes.len() ==> id_byte(#[trigger] bytes@[i])),
{
    for i in 0..bytes.len()
        invariant forall|j:int| 0 <= j < i ==> id_byte(#[trigger] bytes@[j]),
    {
        let b = bytes[i];
        if !(b >= 48 && b <= 57 || b >= 65 && b <= 90 || b >= 97 && b <= 122
             || b == 45 || b == 46 || b == 95) {
            assert(!id_byte(bytes@[i as int]));
            return false;
        }
    }
    bytes.len() != 0
}

pub(crate) fn line_allowed(empty: bool, control: bool) -> (ok: bool)
    ensures ok == (!empty && !control),
{ !empty && !control }

pub(crate) fn owned_projection(begin: bool, end: bool, count: usize) -> (ok: bool)
    ensures ok == (begin && end && count == 2),
{ begin && end && count == 2 }

pub(crate) fn layout_allowed(fresh: bool, sections: usize) -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => fresh && sections > 0,
        Err(message) => (!fresh && message@ == "duplicate layout"@)
            || (fresh && sections == 0 && message@ == "no sections"@),
    },
{
    if !fresh { Err("duplicate layout") }
    else if sections == 0 { Err("no sections") }
    else { Ok(()) }
}

pub(crate) fn skill_path(filename: bool, parent: bool) -> (ok: bool)
    ensures ok == (filename && parent),
{ filename && parent }


// Indexes compare their keys by text. The selected values preserve the entire original atom or body.
#[cfg(verus_keep_ghost)]
impl DeepView for Atom {
    type V = Atom;
    open spec fn deep_view(&self) -> Atom { *self }
}

#[cfg(verus_keep_ghost)]
impl<'a> DeepView for Body<'a> {
    type V = Body<'a>;
    open spec fn deep_view(&self) -> Body<'a> { *self }
}

pub(crate) proof fn string_key_equality()
    requires vstd::laws_cmp::obeys_cmp::<&String>(),
    ensures vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
{
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
}

pub(crate) fn catalog_schema(version: u32) -> (accepted: bool)
    ensures accepted == (version == 1),
{
    version == 1
}

pub(crate) fn manifest_schema(
    version: u32, producer: &[u8], renderer: &[u8], expected_renderer: &[u8],
) -> (accepted: bool)
    ensures accepted == (version == 2
        && producer@ == encode_utf8("chrono-instructions"@)
        && renderer@ == expected_renderer@),
{
    version == 2 && super::verified_bytes::equal(producer, "chrono-instructions".as_bytes())
        && super::verified_bytes::equal(renderer, expected_renderer)
}

pub(crate) open spec fn skill_character(byte: u8) -> bool {
    97 <= byte <= 122 || 48 <= byte <= 57 || byte == 45
}

pub(crate) open spec fn skill_position(name: Seq<u8>, i: int) -> bool {
    skill_character(name[i]) && (i == 0 || name[i - 1] != 45 || name[i] != 45)
}

pub(crate) fn skill_name(name: &[u8]) -> (accepted: bool)
    ensures accepted == (0 < name@.len() <= 63
        && name@[0] != 45 && name@[name@.len() - 1] != 45
        && forall|i: int| 0 <= i < name@.len() ==> #[trigger] skill_position(name@, i)),
{
    // ASCII ranges for a-z, 0-9, and hyphen.
    if name.is_empty() || name.len() > 63 || name[0] == 45 || name[name.len() - 1] == 45 {
        return false;
    }
    let mut i = 0;
    while i < name.len()
        invariant i <= name@.len(), 0 < name@.len() <= 63,
            name@[0] != 45, name@[name@.len() - 1] != 45,
            forall|j: int| 0 <= j < i ==> #[trigger] skill_position(name@, j),
        decreases name.len() - i,
    {
        let byte = name[i];
        if !(97 <= byte && byte <= 122 || 48 <= byte && byte <= 57 || byte == 45)
            || (i > 0 && name[i - 1] == 45 && byte == 45)
        {
            assert(!skill_position(name@, i as int));
            return false;
        }
        assert(skill_position(name@, i as int));
        i += 1;
    }
    true
}

pub(crate) fn skill_description(single_line: bool, length: usize, has_angle: bool) -> (accepted: bool)
    ensures accepted == (single_line && length <= 1024 && !has_angle),
{
    single_line && length <= 1024 && !has_angle
}

pub(crate) fn section_depth(previous: u8, depth: u8) -> (accepted: bool)
    ensures accepted == (1 <= depth <= 6 && depth as int <= previous as int + 1),
{
    1 <= depth && depth <= 6 && (depth as u16) <= previous as u16 + 1
}

pub(crate) fn rendered_depth(depth: u8, has_title: bool) -> (effective: Option<u8>)
    ensures match effective {
        Some(heading) => heading as int == depth as int + (if has_title { 1int } else { 0int })
            && heading <= 6,
        None => depth as int + (if has_title { 1int } else { 0int }) > 6,
    },
{
    let effective = depth as u16 + if has_title { 1u16 } else { 0u16 };
    if effective <= 6 { Some(effective as u8) } else { None }
}

pub(crate) enum Dependency<T> {
    Cycle,
    Visited,
    Missing,
    Open(T),
}

pub(crate) fn dependency<T>(active: bool, visited: bool, entry: Option<T>)
    -> (step: Dependency<T>)
    ensures step == if active { Dependency::Cycle }
        else if visited { Dependency::Visited }
        else { match entry { Some(atom) => Dependency::Open(atom), None => Dependency::Missing } },
{
    if active {
        return Dependency::Cycle;
    }
    if visited {
        return Dependency::Visited;
    }
    match entry {
        Some(atom) => Dependency::Open(atom),
        None => Dependency::Missing,
    }
}

pub(crate) enum WalkError<'a> {
    Cycle(&'a String, Vec<&'a String>),
    Missing(&'a String, Vec<&'a String>),
}

#[derive(Clone, Copy)]
struct Frame<'a> {
    id: &'a String,
    atom: &'a Atom,
    next: usize,
}

// Each active frame contributes its unread edges and one step to close it.
spec fn remaining(stack: Seq<Frame>) -> int
    decreases stack.len(),
{
    if stack.len() == 0 { 0 } else {
        remaining(stack.drop_last()) + stack.last().atom.requires@.len() - stack.last().next + 1
    }
}

proof fn nonnegative_remaining(stack: Seq<Frame>)
    requires forall|i: int| 0 <= i < stack.len() ==> #[trigger] stack[i].next <= stack[i].atom.requires@.len(),
    ensures 0 <= remaining(stack),
    decreases stack.len(),
{
    if stack.len() > 0 {
        assert forall|i: int| 0 <= i < stack.drop_last().len() implies
            #[trigger] stack.drop_last()[i].next <= stack.drop_last()[i].atom.requires@.len() by {
            assert(stack.drop_last()[i] == stack[i]);
        }
        nonnegative_remaining(stack.drop_last());
        assert(stack.last() == stack[stack.len() - 1]);
    }
}

pub(crate) open spec fn has_dependencies(atoms: Map<Seq<char>, Atom>, included: Set<Seq<char>>, id: Seq<char>) -> bool {
    atoms.contains_key(id)
        && forall|position: int| 0 <= position < atoms[id].requires@.len() ==>
            included.contains(#[trigger] atoms[id].requires@[position]@)
}

pub(crate) open spec fn closed(atoms: Map<Seq<char>, Atom>, included: Set<Seq<char>>) -> bool {
    forall|id: Seq<char>| included.contains(id) ==> #[trigger] has_dependencies(atoms, included, id)
}

fn error_path<'a>(stack: &[Frame<'a>]) -> (path: Vec<&'a String>)
    ensures path@ == stack@.map(|_i, frame: Frame<'a>| frame.id),
{
    let mut path = Vec::new();
    let mut i = 0;
    while i < stack.len()
        invariant i <= stack@.len(), path@.len() == i,
            forall|j: int| 0 <= j < i ==> path@[j] == stack@[j].id,
        decreases stack.len() - i,
    {
        path.push(stack[i].id);
        i += 1;
    }
    path
}

/// Depth-first postorder in root and requirement order. The active path lives on the heap.
pub(crate) fn walk<'a>(atoms: &BTreeMap<&'a String, &'a Atom>, roots: &[&'a String])
    -> (result: Result<Vec<&'a Atom>, WalkError<'a>>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(atoms),
        forall|id: Seq<char>| atoms.deep_view().contains_key(id) ==> (#[trigger] atoms.deep_view()[id]).id@ == id,
    ensures match result {
        Ok(order) => {
            let ids = order@.map(|_i, atom: &Atom| atom.id@);
            &&& ids.no_duplicates()
            &&& roots.deep_view().to_set().subset_of(ids.to_set())
            &&& forall|i: int| 0 <= i < order@.len() ==> {
                &&& atoms.deep_view().contains_pair(ids[i], *(#[trigger] order@[i]))
                &&& has_dependencies(atoms.deep_view(), ids.take(i).to_set(), ids[i])
            }
            &&& forall|candidate: Set<Seq<char>>| roots.deep_view().to_set().subset_of(candidate)
                && #[trigger] closed(atoms.deep_view(), candidate) ==> ids.to_set().subset_of(candidate)
        },
        Err(WalkError::Cycle(id, path)) => path.deep_view().contains(id@),
        Err(WalkError::Missing(id, path)) => !atoms.deep_view().contains_key(id@) && !path.deep_view().contains(id@),
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq::group_seq_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    proof { string_key_equality(); }
    let mut root = 0;
    let mut stack: Vec<Frame> = Vec::new();
    let mut active: BTreeSet<&String> = BTreeSet::new();
    let mut seen: BTreeSet<&String> = BTreeSet::new();
    let mut order: Vec<&Atom> = Vec::new();
    while root < roots.len() || !stack.is_empty()
        invariant
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            btree_map_inv(atoms), btree_set_inv(&active), btree_set_inv(&seen),
            root <= roots@.len(),
            0 <= remaining(stack@),
            forall|id: Seq<char>| atoms.deep_view().contains_key(id) ==> (#[trigger] atoms.deep_view()[id]).id@ == id,
            seen.deep_view().subset_of(atoms.deep_view().dom()),
            active.deep_view().subset_of(seen.deep_view()),
            active.deep_view() == stack@.map(|_i, frame: Frame| frame.id@).to_set(),
            stack@.map(|_i, frame: Frame| frame.id@).no_duplicates(),
            forall|i: int| 0 <= i < stack@.len() ==> {
                let frame = #[trigger] stack@[i];
                &&& atoms.deep_view().contains_pair(frame.id@, *frame.atom)
                &&& frame.next <= frame.atom.requires@.len()
                &&& forall|j: int| 0 <= j < frame.next ==> {
                    let required = (#[trigger] frame.atom.requires@[j])@;
                    if j + 1 == frame.next && i + 1 < stack@.len() {
                        required == stack@[i + 1].id@
                    } else {
                        seen.deep_view().difference(active.deep_view()).contains(required)
                    }
                }
                &&& (i + 1 < stack@.len() ==> frame.next > 0)
            },
            roots.deep_view().take(root as int).to_set().subset_of(seen.deep_view()),
            ({
                let ids = order@.map(|_i, atom: &Atom| atom.id@);
                &&& ids.no_duplicates()
                &&& ids.to_set() == seen.deep_view().difference(active.deep_view())
                &&& forall|i: int| 0 <= i < order@.len() ==> {
                    &&& atoms.deep_view().contains_pair(ids[i], *(#[trigger] order@[i]))
                    &&& has_dependencies(atoms.deep_view(), ids.take(i).to_set(), ids[i])
                }
            }),
            forall|candidate: Set<Seq<char>>| roots.deep_view().to_set().subset_of(candidate)
                && #[trigger] closed(atoms.deep_view(), candidate) ==> seen.deep_view().subset_of(candidate),
        decreases atoms.deep_view().dom().difference(seen.deep_view()).len(),
            roots@.len() as int - root + remaining(stack@),
    {
        let ghost old_stack = stack@;
        let ghost old_seen = seen.deep_view();
        let ghost old_active = active.deep_view();
        let ghost old_order = order@;
        let ghost old_root = root;
        let ghost old_frames = old_stack.map(|_i, entry: Frame| entry.id@);
        let ghost parent = if old_stack.len() == 0 { None } else { Some(old_stack.last()) };
        let id;
        if stack.is_empty() {
            id = roots[root];
            root += 1;
        } else {
            let top = stack.len() - 1;
            let frame = stack[top];
            if frame.next == frame.atom.requires.len() {
                stack.pop();
                active.remove(&frame.id);
                order.push(frame.atom);
                proof {
                    assert(stack@ =~= old_stack.drop_last());
                    let previous = old_order.map(|_i, atom: &Atom| atom.id@);
                    let ids = order@.map(|_i, atom: &Atom| atom.id@);
                    assert(ids =~= previous.push(frame.id@));
                    let frames = stack@.map(|_i, entry: Frame| entry.id@);
                    assert(old_frames =~= frames.push(frame.id@));
                    assert(frames =~= old_frames.drop_last());
                    assert(frames.no_duplicates()) by {
                        assert forall|i: int, j: int| 0 <= i < j < frames.len()
                            implies frames[i] != frames[j] by {
                            assert(old_frames[i] == frames[i] && old_frames[j] == frames[j]);
                        }
                    }
                    assert(active.deep_view() == old_active.remove(frame.id@));
                    assert forall|i: int| 0 <= i < frames.len() implies frames[i] != frame.id@ by {
                        assert(old_stack.map(|_i, entry: Frame| entry.id@)[i] == frames[i]);
                        assert(old_stack.map(|_i, entry: Frame| entry.id@).last() == frame.id@);
                    }
                    assert(!frames.contains(frame.id@));
                    frames.lemma_push_to_set_commute(frame.id@);
                    previous.lemma_push_to_set_commute(frame.id@);
                    assert(active.deep_view() =~= frames.to_set());
                    assert(old_active.contains(frame.id@));
                    assert(seen.deep_view().contains(frame.id@));
                    assert(previous.to_set() == old_seen.difference(old_active));
                    assert(!previous.to_set().contains(frame.id@));
                    assert(ids.no_duplicates());
                    assert(ids.to_set() =~= seen.deep_view().difference(active.deep_view())) by {
                        assert forall|key: Seq<char>| ids.to_set().contains(key)
                            <==> seen.deep_view().difference(active.deep_view()).contains(key) by {
                            assert(ids.to_set().contains(key) == (previous.to_set().contains(key) || key == frame.id@));
                        }
                    }
                    assert(remaining(old_stack) == remaining(stack@) + 1);
                    assert forall|i: int| 0 <= i < stack@.len() implies
                        #[trigger] stack@[i].next <= stack@[i].atom.requires@.len() by {
                        assert(stack@[i] == old_stack[i]);
                    }
                    nonnegative_remaining(stack@);
                    assert forall|i: int| 0 <= i < order@.len() implies
                        atoms.deep_view().contains_pair(ids[i], *(#[trigger] order@[i]))
                            && has_dependencies(atoms.deep_view(), ids.take(i).to_set(), ids[i]) by {
                        if i < old_order.len() {
                            assert(ids.take(i) =~= previous.take(i));
                        } else {
                            assert(ids.take(i) =~= previous);
                            assert forall|j: int| 0 <= j < frame.atom.requires@.len() implies
                                previous.to_set().contains(#[trigger] frame.atom.requires@[j]@) by {
                                // Completed children precede their caller.
                            }
                        }
                    }
                }
                continue;
            }
            id = &frame.atom.requires[frame.next];
            stack.pop();
            stack.push(Frame { next: frame.next + 1, ..frame });
            proof {
                assert(stack@.drop_last() =~= old_stack.drop_last());
                assert(remaining(stack@) == remaining(old_stack) - 1);
            }
        }
        let ghost advanced = stack@;
        proof {
            assert(advanced.map(|_i, frame: Frame| frame.id@) =~= old_frames);
            assert forall|i: int| 0 <= i < advanced.len() implies
                #[trigger] advanced[i].next <= advanced[i].atom.requires@.len() by {
                if i + 1 < advanced.len() { assert(advanced[i] == old_stack[i]); }
            }
            nonnegative_remaining(advanced);
        }
        let in_path = active.contains(&id);
        let visited = seen.contains(&id);
        let entry = atoms.get(&id);
        assert(in_path == active.deep_view().contains(id@));
        assert(visited == seen.deep_view().contains(id@));
        assert(entry.is_some() == atoms.deep_view().contains_key(id@));
        match dependency(in_path, visited, entry) {
            Dependency::Cycle => {
                let path = error_path(&stack);
                assert(path.deep_view() =~= old_frames);
                assert(path.deep_view().to_set().contains(id@));
                return Err(WalkError::Cycle(id, path));
            },
            Dependency::Visited => {},
            Dependency::Missing => return Err(WalkError::Missing(id, error_path(&stack))),
            Dependency::Open(atom) => {
                proof {
                    assert(atoms.deep_view().contains_pair(id@, **atom));
                    atoms.deep_view().dom().lemma_set_insert_diff_decreases(seen.deep_view(), id@);
                }
                active.insert(id);
                seen.insert(id);
                stack.push(Frame { id, atom: *atom, next: 0 });
                proof {
                    let frames = stack@.map(|_i, entry: Frame| entry.id@);
                    assert(frames =~= old_frames.push(id@));
                    old_frames.lemma_push_to_set_commute(id@);
                    assert(!old_frames.contains(id@));
                    assert(frames.no_duplicates());
                    assert(stack@.drop_last() =~= advanced);
                    assert(remaining(stack@) == remaining(advanced) + atom.requires@.len() + 1);
                    assert forall|candidate: Set<Seq<char>>| roots.deep_view().to_set().subset_of(candidate)
                        && #[trigger] closed(atoms.deep_view(), candidate) implies seen.deep_view().subset_of(candidate) by {
                        assert(old_seen.subset_of(candidate));
                        if let Some(frame) = parent {
                            assert(old_frames.last() == frame.id@);
                            assert(old_frames.contains(frame.id@));
                            assert(old_active.contains(frame.id@));
                            assert(old_seen.contains(frame.id@));
                            assert(has_dependencies(atoms.deep_view(), candidate, frame.id@));
                            assert(candidate.contains(frame.atom.requires@[frame.next as int]@));
                        } else {
                            assert(roots.deep_view()[old_root as int] == id@);
                            assert(roots.deep_view().to_set().contains(id@));
                        }
                        assert(candidate.contains(id@));
                        assert(seen.deep_view() == old_seen.insert(id@));
                    }
                }
            }
        }
    }
    proof {
        assert(roots.deep_view().take(root as int) =~= roots.deep_view());
        assert(active.deep_view() =~= Set::<Seq<char>>::empty());
    }
    Ok(order)
}

/// Resolve a requested layout before considering dependency order.
pub(crate) fn layout_for<'a>(id: Option<&'a String>, layouts: &[Layout])
    -> (choice: Result<Option<usize>, &'a String>)
    ensures match choice {
        Ok(None) => id is None,
        Ok(Some(i)) => id is Some && i < layouts@.len()
            && encode_utf8(layouts@[i as int].id@) == encode_utf8(id.unwrap()@)
            && forall|j:int| 0 <= j < i ==> encode_utf8(layouts@[j].id@) != encode_utf8(id.unwrap()@),
        Err(missing) => id == Some(missing) && forall|j:int| 0 <= j < layouts@.len() ==>
            encode_utf8(layouts@[j].id@) != encode_utf8(missing@),
    },
{
    let Some(requested) = id else { return Ok(None); };
    let mut i = 0;
    while i < layouts.len()
        invariant id == Some(requested), i <= layouts@.len(),
            forall|j:int| 0 <= j < i ==> encode_utf8(layouts@[j].id@) != encode_utf8(requested@),
        decreases layouts.len() - i,
    {
        if super::verified_bytes::equal(layouts[i].id.as_str().as_bytes(), requested.as_str().as_bytes()) {
            return Ok(Some(i));
        }
        i += 1;
    }
    Err(requested)
}

#[cfg_attr(not(verus_keep_ghost), derive(Serialize))]
#[derive(Clone, Copy)]
pub(crate) struct Body<'a> {
    pub id: &'a String,
    pub text: &'a str,
}

/// Preserve each selected body exactly. A zero-length variant contributes no body.
pub(crate) fn record_body<'a>(bodies: &mut Vec<Body<'a>>, body: Body<'a>)
    ensures final(bodies)@ == if body.text@.len() == 0 { old(bodies)@ } else { old(bodies)@.push(body) },
{
    if !body.text.is_empty() {
        bodies.push(body);
    }
}

/// A section appends the resolved body of each placement, in declaration order.
pub(crate) fn place_section<'a>(
    available: &mut BTreeMap<&'a String, Body<'a>>,
    ordered: &mut Vec<Body<'a>>,
    ids: &'a [String],
) -> (out: Result<(), &'a String>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(old(available)),
    ensures btree_map_inv(final(available)),
        final(ordered)@.take(old(ordered)@.len() as int) == old(ordered)@,
        ({
            let count = final(ordered)@.len() - old(ordered)@.len();
            let resolved = ids@.take(count).map(|_i, id: String| id@).to_set();
            &&& 0 <= count <= ids@.len()
            &&& forall|i: int| 0 <= i < count ==> {
                let key = (#[trigger] ids@[i])@;
                old(available).deep_view().contains_key(key)
                    && final(ordered)@[old(ordered)@.len() + i] == old(available).deep_view()[key]
            }
            &&& final(available).deep_view() == old(available).deep_view().remove_keys(resolved)
            &&& match out {
                Ok(()) => count == ids@.len(),
                Err(id) => count < ids@.len() && id == &ids@[count]
                    && !final(available).deep_view().contains_key(id@),
            }
        }),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq::group_seq_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    broadcast use vstd::set::group_set_lemmas;
    proof { string_key_equality(); }
    let ghost initial = available.deep_view();
    let ghost previous = ordered@;
    let mut i = 0;
    while i < ids.len()
        invariant
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            btree_map_inv(available),
            initial == old(available).deep_view(), previous == old(ordered)@,
            i <= ids@.len(),
            ordered@.len() == previous.len() + i,
            ordered@.take(previous.len() as int) == previous,
            forall|j: int| 0 <= j < i ==> {
                let key = (#[trigger] ids@[j])@;
                initial.contains_key(key) && ordered@[previous.len() + j] == initial[key]
            },
            available.deep_view() == initial.remove_keys(ids@.take(i as int).map(|_i, id: String| id@).to_set()),
        decreases ids.len() - i,
    {
        let id = &ids[i];
        let ghost before = available.deep_view();
        match available.remove(&id) {
            Some(body) => {
                assert(before.contains_pair(id@, body));
                ordered.push(body);
            }
            None => {
                assert(!before.contains_key(id@));
                assert(available.deep_view() =~= before);
                return Err(id);
            }
        }
        proof {
            let prefix = ids@.take(i as int).map(|_i, id: String| id@);
            let next = ids@.take(i + 1).map(|_i, id: String| id@);
            assert(next =~= prefix.push(id@));
            prefix.lemma_push_to_set_commute(id@);
            assert(available.deep_view() =~= initial.remove_keys(next.to_set()));
        }
        i += 1;
    }
    Ok(())
}

}

#[cfg(not(verus_keep_ghost))]
use crate::rule_selection::catalog_admission::{self, LocaleError, OutputError, VariantError};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
pub(super) const DEFAULT_CATALOG: &str = include_str!("../../../assets/instructions/catalog.json");
#[cfg(not(verus_keep_ghost))]
pub(super) const DEFAULT_MANIFEST: &str =
    include_str!("../../../assets/instructions/default-manifest.json");
#[cfg(not(verus_keep_ghost))]
pub(super) const RENDER: &str = "atomic-rules/relative-alias/v3";

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Manifest {
    pub schema_version: u32,
    pub producer: String,
    pub render: String,
    pub catalog: String,
    pub host_context: String,
    pub outputs: Vec<Output>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Output {
    pub id: String,
    pub path: String,
    #[cfg(not(verus_keep_ghost))]
    pub format: Format,
    pub locale: String,
    pub roots: Vec<String>,
    #[cfg_attr(
        not(verus_keep_ghost),
        serde(default, skip_serializing_if = "Option::is_none")
    )]
    pub layout: Option<String>,
    #[cfg_attr(
        not(verus_keep_ghost),
        serde(default, skip_serializing_if = "Option::is_none")
    )]
    pub title: Option<String>,
    #[cfg(not(verus_keep_ghost))]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub skill: Option<Skill>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum Format {
    RootGuide,
    Markdown,
    Skill,
}
#[cfg(not(verus_keep_ghost))]
impl Format {
    // verus-boundary 7e3fb9cefe087e9aa615e9ded8a7ad53e5dcd9d0f439902626b3b0635373e43a Encode the Serde format name for the output marker.
    fn label(self) -> &'static str {
        match self {
            Self::RootGuide => "root-guide",
            Self::Markdown => "markdown",
            Self::Skill => "skill",
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Skill {
    pub name: String,
    pub description: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Catalog {
    pub schema_version: u32,
    pub locales: Vec<Locale>,
    pub atoms: Vec<Atom>,
    #[cfg_attr(
        not(verus_keep_ghost),
        serde(default, skip_serializing_if = "Vec::is_empty")
    )]
    pub layouts: Vec<Layout>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Layout {
    pub id: String,
    pub sections: Vec<Section>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Section {
    pub depth: u8,
    pub titles: Vec<Title>,
    pub atoms: Vec<String>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Title {
    pub locale: String,
    pub text: String,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Locale {
    pub id: String,
    pub root_frame: String,
    pub projection_notice: String,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Atom {
    pub id: String,
    pub requires: Vec<String>,
    pub variants: Vec<Variant>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Variant {
    pub locale: String,
    pub source: Content,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(
    not(verus_keep_ghost),
    serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)
)]
pub(crate) enum Content {
    Inline { text: String },
    File { path: String },
}

verus! {
/// Catalog identities and translation keys share the same exact lookup.
/// Validation diagnoses duplicates separately, before composition.
pub(crate) trait CatalogKey {
    spec fn name(&self) -> Seq<char>;
    fn key(&self) -> (s: &String)
        ensures s@ == self.name();
}

impl CatalogKey for Locale {
    open spec fn name(&self) -> Seq<char> { self.id@ }
    fn key(&self) -> (s: &String) ensures s == &self.id, { &self.id }
}

impl CatalogKey for Atom {
    open spec fn name(&self) -> Seq<char> { self.id@ }
    fn key(&self) -> (s: &String) ensures s == &self.id, { &self.id }
}

impl CatalogKey for Variant {
    open spec fn name(&self) -> Seq<char> { self.locale@ }
    fn key(&self) -> (s: &String) ensures s == &self.locale, { &self.locale }
}

impl CatalogKey for Title {
    open spec fn name(&self) -> Seq<char> { self.locale@ }
    fn key(&self) -> (s: &String) ensures s == &self.locale, { &self.locale }
}

pub(crate) open spec fn selected<T: CatalogKey>(rows: Seq<T>, key: Seq<char>, out: Option<&T>) -> bool {
    match out {
        Some(r) => exists|i:int| 0 <= i < rows.len() && r == &rows[i]
            && #[trigger] rows[i].name() == key
            && forall|j:int| 0 <= j < i ==> #[trigger] rows[j].name() != key,
        None => forall|i:int| 0 <= i < rows.len() ==> #[trigger] rows[i].name() != key,
    }
}

pub(crate) fn named<'a, T: CatalogKey>(rows: &'a [T], key: &str) -> (out: Option<&'a T>)
    ensures selected(rows@, key@, out),
{
    let same_key = |item: &T| -> (hit: bool)
        ensures hit == (item.name() == key@),
    { item.key().as_str() == key };
    let index = super::inherit::first(rows, same_key);
    let n = match index { Some(i) => i, None => rows.len() };
    assert forall|j:int| 0 <= j < n implies #[trigger] rows@[j].name() != key@ by {
        assert(same_key.ensures((&rows@[j],), false));
    }
    match index {
        Some(i) => {
            assert(rows@[i as int].name() == key@);
            Some(&rows[i])
        }
        None => None,
    }
}

/// Count a shared filename once, including files from unselected atoms and languages.
pub(crate) open spec fn variant_paths(rows: Seq<Variant>, n: int, before: Set<Seq<char>>)
    -> Set<Seq<char>>
    decreases n,
{
    if n <= 0 { before } else {
        let prefix = variant_paths(rows, n-1, before);
        match rows[n-1].source {
            Content::File { path } => prefix.insert(path@),
            Content::Inline { .. } => prefix,
        }
    }
}

pub(crate) open spec fn declared(atoms: Seq<Atom>, n: int) -> Set<Seq<char>>
    decreases n,
{
    if n <= 0 { Set::empty() } else {
        let variants = atoms[n-1].variants@;
        variant_paths(variants, variants.len() as int, declared(atoms, n-1))
    }
}

impl Catalog {
    pub(crate) fn file_inputs(&self) -> (paths: BTreeSet<&String>)
        requires vstd::laws_cmp::obeys_cmp::<&String>(),
        ensures btree_set_inv(&paths),
            paths.deep_view() == declared(self.atoms@, self.atoms.len() as int),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        proof { string_key_equality(); }
        let mut paths: BTreeSet<&String> = BTreeSet::new();
        for i in 0..self.atoms.len()
            invariant vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
                btree_set_inv(&paths), paths.deep_view() == declared(self.atoms@, i as int),
        {
            let variants = &self.atoms[i].variants;
            let ghost before = paths.deep_view();
            for j in 0..variants.len()
                invariant vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
                    btree_set_inv(&paths), paths.deep_view() == variant_paths(variants@, j as int, before),
            {
                if let Content::File { path } = &variants[j].source {
                    paths.insert(path);
                }
                assert(paths.deep_view() == variant_paths(variants@, j+1, before));
            }
            assert(paths.deep_view() == declared(self.atoms@, i+1));
        }
        paths
    }

    pub(crate) fn method_path(&self, output: &Output) -> (out: Option<&String>)
        ensures if output.roots.len() != 1 { out.is_none() } else {
            exists|a: Option<&Atom>| #[trigger] selected(self.atoms@, output.roots@[0]@, a) &&
                match a {
                    Some(atom) if atom.requires.len() == 0 =>
                        exists|v: Option<&Variant>| #[trigger] selected(atom.variants@, output.locale@, v) &&
                            out == match v {
                                Some(row) => match row.source {
                                    Content::File { path } => Some(&path),
                                    Content::Inline { .. } => None,
                                },
                                None => None,
                            },
                    _ => out.is_none(),
                }
        },
    {
        if output.roots.len() != 1 { return None; }
        let Some(atom) = named(&self.atoms, output.roots[0].as_str()) else { return None; };
        if !atom.requires.is_empty() { return None; }
        let Some(v) = named(&atom.variants, output.locale.as_str()) else { return None; };
        match &v.source {
            Content::File { path } => Some(path),
            Content::Inline { .. } => None,
        }
    }

    /// An explicit methodology replaces all built-in bodies and layouts.
    pub(crate) fn for_method(mut self, locale: &str, path: &str) -> (out: Option<Self>)
        ensures match out {
            None => selected(self.locales@, locale@, None),
            Some(c) => {
                &&& exists|i:int| 0 <= i < self.locales.len() && (#[trigger] self.locales@[i]).id@ == locale@
                &&& c.schema_version == self.schema_version && c.locales == self.locales
                &&& c.layouts.len() == 0 && c.atoms.len() == 1
                &&& c.atoms@[0].id@ == "legacy.method"@ && c.atoms@[0].requires.len() == 0
                &&& c.atoms@[0].variants.len() == 1 && c.atoms@[0].variants@[0].locale@ == locale@
                &&& c.atoms@[0].variants@[0].source matches Content::File { path: p } && p@ == path@
            }
        },
    {
        let Some(_) = named(&self.locales, locale) else { return None; };
        let variant = Variant { locale: locale.to_string(), source: Content::File { path: path.to_string() } };
        self.atoms = vec![Atom {
            id: "legacy.method".to_string(), requires: Vec::new(), variants: vec![variant],
        }];
        self.layouts = Vec::new();
        Some(self)
    }
}

/// Keep the file decoder and the content diagnostic at the native boundary.
pub(crate) enum BodyError<'a> {
    Missing(&'a String),
    File(String),
    Invalid(&'a String, String),
}

#[verifier::prophetic]
pub(crate) open spec fn decoded<'a, F: Fn(&'a String) -> Result<&'a str, String>>(
    v: &'a Variant, read: &F, raw: Result<&'a str, String>,
) -> bool {
    match v.source {
        Content::File { path } => read.ensures((&path,), raw),
        Content::Inline { text } => raw matches Ok(t) && t@ == text@,
    }
}

#[verifier::prophetic]
pub(crate) open spec fn row_result<'a, F: Fn(&'a String) -> Result<&'a str, String>,
    C: Fn(&str) -> Result<(), String>>(atom: &'a Atom, locale: Seq<char>, read: &F, check: &C,
    result: Result<&'a str, BodyError<'a>>) -> bool
{
    exists|variant: Option<&Variant>| #[trigger] selected(atom.variants@, locale, variant)
        && match variant {
            None => result == Err::<&str, BodyError>(BodyError::Missing(&atom.id)),
            Some(v) => match result {
                Ok(t) => decoded(v, read, Ok(t)) && check.ensures((t,), Ok::<(), String>(())),
                Err(BodyError::File(e)) => decoded(v, read, Err(e)),
                Err(BodyError::Invalid(id, e)) => id == &atom.id && exists|t: &str|
                    #[trigger] decoded(v, read, Ok(t)) && check.ensures((t,), Err::<(), String>(e)),
                Err(BodyError::Missing(_)) => false,
            },
        }
}

fn load_body<'a, F: Fn(&'a String) -> Result<&'a str, String>, C: Fn(&str) -> Result<(), String>>(
    atom: &'a Atom, locale: &str, read: &F, check: &C,
) -> (out: Result<&'a str, BodyError<'a>>)
    requires forall|path: &String| read.requires((path,)), forall|text: &str| check.requires((text,)),
    ensures row_result(atom, locale@, read, check, out),
{
    let variant = named(&atom.variants, locale);
    let Some(v) = variant else { return Err(BodyError::Missing(&atom.id)); };
    let raw = match &v.source {
        Content::Inline { text } => Ok(text.as_str()),
        Content::File { path } => read(path),
    };
    assert(selected(atom.variants@, locale@, Some(v)));
    assert(decoded(v, read, raw));
    match raw {
        Err(e) => {
            assert(row_result(atom, locale@, read, check, Err(BodyError::File(e))));
            Err(BodyError::File(e))
        }
        Ok(text) => {
            assert(decoded(v, read, Ok(text)));
            let valid = check(text);
            assert(check.ensures((text,), valid));
            match valid {
                Ok(_unit) => {
                    assert(_unit == ());
                    assert(valid == Ok::<(), String>(_unit));
                    assert(check.ensures((text,), Ok::<(), String>(())));
                    Ok(text)
                }
                Err(e) => {
                    assert(check.ensures((text,), Err::<(), String>(e)));
                    assert(row_result(atom, locale@, read, check, Err(BodyError::Invalid(&atom.id, e))));
                    Err(BodyError::Invalid(&atom.id, e))
                }
            }
        }
    }
}

pub(crate) open spec fn appended<'a>(prior: Seq<Body<'a>>, id: &'a String, text: &'a str)
    -> Seq<Body<'a>>
{
    if text@.len() == 0 { prior } else { prior.push(Body { id, text }) }
}

#[verifier::prophetic]
pub(crate) open spec fn rendered<'a, F: Fn(&'a String) -> Result<&'a str, String>,
    C: Fn(&str) -> Result<(), String>>(order: Seq<&'a Atom>, locale: Seq<char>, read: &F,
    check: &C, n: int, bodies: Seq<Body<'a>>) -> bool
    decreases n,
{
    if n <= 0 { bodies.len() == 0 } else {
        let atom = order[n-1];
        exists|text: &str, prior: Seq<Body<'a>>|
            row_result(atom, locale, read, check, Ok(text)) &&
            rendered(order, locale, read, check, n-1, prior) &&
            bodies == #[trigger] appended(prior, &atom.id, text)
    }
}

/// No later failure may mask a missing translation, file error or invalid earlier body.
pub(crate) fn resolve_bodies<'a, F: Fn(&'a String) -> Result<&'a str, String>,
    C: Fn(&str) -> Result<(), String>>(order: &[&'a Atom], locale: &str, read: F, check: C)
    -> (out: Result<Vec<Body<'a>>, BodyError<'a>>)
    requires forall|path: &String| read.requires((path,)), forall|text: &str| check.requires((text,)),
    ensures match out {
        Ok(bodies) => rendered(order@, locale@, &read, &check, order.len() as int, bodies@),
        Err(e) => exists|i:int, prefix: Seq<Body<'a>>| 0 <= i < order.len()
            && #[trigger] rendered(order@, locale@, &read, &check, i, prefix)
            && row_result(order@[i], locale@, &read, &check, Err(e)),
    },
{
    let mut bodies = Vec::new();
    for i in 0..order.len()
        invariant
            forall|path: &String| read.requires((path,)), forall|text: &str| check.requires((text,)),
            rendered(order@, locale@, &read, &check, i as int, bodies@),
    {
        let atom = order[i];
        let text = load_body(atom, locale, &read, &check)?;
        let ghost prior = bodies@;
        assert(row_result(atom, locale@, &read, &check, Ok(text)));
        assert(rendered(order@, locale@, &read, &check, i as int, prior));
        record_body(&mut bodies, Body { id: &atom.id, text });
        assert(bodies@ == appended(prior, &atom.id, text));
        proof { reveal_with_fuel(rendered, 3); assert(atom == order@[(i+1)-1]); }
        assert(rendered(order@, locale@, &read, &check, i+1, bodies@));
    }
    Ok(bodies)
}

impl Output {
    /// Use only for the embedded root when creating a new host.
    pub(crate) fn bind_locale(&mut self, locale: &str, method: bool)
        ensures final(self).locale@ == locale@,
            final(self).id == old(self).id && final(self).path == old(self).path,
            final(self).title == if method || old(self).locale@ != locale@ { None } else { old(self).title },
            final(self).layout == if method { None } else { old(self).layout },
            if method { final(self).roots.len() == 1 && final(self).roots@[0]@ == "legacy.method"@ }
                else { final(self).roots == old(self).roots },
    {
        if method || self.locale.as_str() != locale { self.title = None; }
        self.locale = locale.to_string();
        if method {
            self.roots = vec!["legacy.method".to_string()];
            self.layout = None;
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4f255e27e27034c5ce666756646a967b04d0d2e84471d811db236f6817ac5f4c Deserialize generic host values through Serde.
pub(super) fn parse<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    serde_json::from_slice(bytes).map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d0fabcc448cd96f46322d9dc87fb8c37ce1c0aea4a17b2d15a957000f1b39c60 Serialize a host value with the catalog's JSON formatting.
pub(super) fn bytes<T: Serialize>(value: &T) -> Result<Vec<u8>, String> {
    let mut result = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    result.push(b'\n');
    Ok(result)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 46eadd57ccb5b979a698780467ed5bbcb2bc6a7ca1758267989893fc81868838 Map valid_id to a formatted host error.
fn identity(s: &str) -> Result<(), String> {
    if !valid_id(s.as_bytes()) {
        return Err(format!(
            "invalid identity {s:?}; use ASCII letters, digits, '.', '_' or '-'"
        ));
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8762c48cdde284963d4c2fc0e617ab8dec95364092cda4d6b643ee487162d9d8 Pass Unicode whitespace, control and separator observations to line_allowed.
fn single_line(s: &str) -> bool {
    line_allowed(
        s.trim().is_empty(),
        s.chars()
            .any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}')),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7407fc44bb8dfc2e72d93c85b4349ee579a9e4864bf88b350b5e0f25d0e7392f Convert safe_projection rejection into a reserved-marker diagnostic.
pub(super) fn content_valid(s: &str) -> Result<(), String> {
    if !crate::rule_selection::safe_projection(s.as_bytes(), b"<!-- chrono-instructions") {
        return Err("content contains reserved marker prefix <!-- chrono-instructions".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
impl Skill {
    // verus-boundary a1c5962f73733ec36b44013764e2fdded187c315ea2bd4189c4e0dc7f2465bdb Observe Unicode text and map skill_name and skill_description failures to diagnostics.
    fn validate(&self) -> Result<(), String> {
        let name = &self.name;
        if !skill_name(name.as_bytes()) {
            return Err(format!("invalid skill name {name:?}"));
        }
        if !skill_description(
            single_line(&self.description),
            self.description.chars().count(),
            self.description.contains(['<', '>']),
        ) {
            return Err("skill description must be nonempty, single-line, <=1024 characters, without controls or angle brackets".into());
        }
        Ok(())
    }
    // verus-boundary 54ddca986fcbf4fab263902f63dd668784b77612d7d49c3806aa84f9b5424e79 Encode skill metadata as JSON-quoted YAML scalars.
    fn header(&self) -> String {
        // JSON quoted strings are YAML double-quoted scalars. Controls are rejected.
        format!(
            "---\nname: {}\ndescription: {}\n---\n",
            serde_json::to_string(&self.name).unwrap(),
            serde_json::to_string(&self.description).unwrap()
        )
    }
}
#[cfg(not(verus_keep_ghost))]
impl Manifest {
    // verus-boundary 0e3dd56754ac71516f455ab213ab0b20f42bd3ffcb6e7004f51565b2a39bd316 Read Serde output records for manifest_schema, output, skill_path, root_output and finish_roots.
    pub fn validate(&self) -> Result<(), String> {
        if !manifest_schema(
            self.schema_version,
            self.producer.as_bytes(),
            self.render.as_bytes(),
            RENDER.as_bytes(),
        ) {
            return Err("unsupported registration: expected schema 2 / chrono-instructions / atomic-rules/relative-alias/v3".into());
        }
        let mut ids = BTreeSet::new();
        let mut paths = BTreeSet::new();
        let mut roots = 0;
        for output in &self.outputs {
            identity(&output.id)?;
            catalog_admission::output(
                &mut ids,
                &mut paths,
                &output.id,
                &output.path,
                output.roots.len(),
            )
            .map_err(|e| match e {
                OutputError::DuplicateId => format!("duplicate output ID {}", output.id),
                OutputError::DuplicatePath => format!("duplicate output path {}", output.path),
                OutputError::EmptyRoots => format!("output {}: roots must not be empty", output.id),
            })?;
            if let Some(title) = &output.title {
                if !single_line(title) {
                    return Err(format!(
                        "output {}: title must be nonempty single-line text",
                        output.id
                    ));
                }
                content_valid(title)?;
            }
            match (&output.format, &output.skill) {
                (Format::Skill, Some(skill)) => {
                    skill
                        .validate()
                        .map_err(|e| format!("output {}: {e}", output.id))?;
                    let path = Path::new(&output.path);
                    if !skill_path(
                        path.file_name().and_then(|s| s.to_str()) == Some("SKILL.md"),
                        path.parent()
                            .and_then(|p| p.file_name())
                            .and_then(|s| s.to_str())
                            == Some(&skill.name),
                    ) {
                        return Err(format!(
                            "output {}: skill path must end in {}/SKILL.md",
                            output.id, skill.name
                        ));
                    }
                }
                (Format::Skill, None) => {
                    return Err(format!("output {}: missing skill metadata", output.id));
                }
                (_, Some(_)) => {
                    return Err(format!(
                        "output {}: only skill format accepts skill metadata",
                        output.id
                    ));
                }
                _ => {}
            }
            roots += usize::from(catalog_admission::root_output(
                output.format == Format::RootGuide,
                output.path.as_bytes(),
            )?);
        }
        catalog_admission::finish_roots(roots).map_err(str::to_owned)
    }
    // verus-boundary 9999be70f8fc2662d3c859b589daadacb727a2fab103f077be6498edf2a40495 Borrow the root record from a validated host manifest.
    pub fn root(&self) -> &Output {
        self.outputs
            .iter()
            .find(|o| o.format == Format::RootGuide)
            .unwrap()
    }
}
#[cfg(not(verus_keep_ghost))]
impl Catalog {
    // verus-boundary 3ddfd4560f6ad5feb4de3504ba53c56d433eefd31274477dab7644c7e3e0e093 Traverse Serde rows using locale, variant, register_atom, walk, layout_allowed and section_depth.
    pub fn validate(&self) -> Result<(), String> {
        if !catalog_schema(self.schema_version) {
            return Err("unsupported catalog schema_version (expected 1)".into());
        }
        let mut locales = BTreeSet::new();
        for locale in &self.locales {
            identity(&locale.id)?;
            catalog_admission::locale(
                &mut locales,
                &locale.id,
                locale.root_frame.trim().is_empty(),
                locale.projection_notice.trim().is_empty(),
            )
            .map_err(|e| match e {
                LocaleError::Duplicate => format!("duplicate locale {}", locale.id),
                LocaleError::EmptyFrame => format!("locale {}: empty frame/notice", locale.id),
            })?;
            content_valid(&locale.root_frame)?;
            content_valid(&locale.projection_notice)?;
        }
        let mut atoms = BTreeMap::new();
        for atom in &self.atoms {
            identity(&atom.id)?;
            if !catalog_admission::register_atom(&mut atoms, &atom.id, atom) {
                return Err(format!("duplicate atom {}", atom.id));
            }
            let mut variants = BTreeSet::new();
            for variant in &atom.variants {
                catalog_admission::variant(&locales, &mut variants, &variant.locale).map_err(
                    |e| match e {
                        VariantError::Unregistered => {
                            format!("atom {}: unregistered locale {}", atom.id, variant.locale)
                        }
                        VariantError::Duplicate => {
                            format!("atom {}: duplicate variant {}", atom.id, variant.locale)
                        }
                    },
                )?;
            }
        }
        let roots: Vec<_> = self.atoms.iter().map(|atom| &atom.id).collect();
        walk(&atoms, &roots).map_err(WalkError::diagnostic)?;
        let mut layouts = BTreeSet::new();
        for layout in &self.layouts {
            identity(&layout.id)?;
            layout_allowed(layouts.insert(&layout.id), layout.sections.len()).map_err(
                |reason| {
                    if reason == "duplicate layout" {
                        format!("{reason} {}", layout.id)
                    } else {
                        format!("layout {}: {reason}", layout.id)
                    }
                },
            )?;
            let mut previous_depth = 0;
            let mut placed = BTreeSet::new();
            for (index, section) in layout.sections.iter().enumerate() {
                let at = format!("layout {} section {}", layout.id, index + 1);
                if !section_depth(previous_depth, section.depth) {
                    return Err(format!(
                        "{at}: depth must be 1..6, start at 1 and increase by at most 1"
                    ));
                }
                previous_depth = section.depth;
                let mut titles = BTreeSet::new();
                for title in &section.titles {
                    catalog_admission::variant(&locales, &mut titles, &title.locale).map_err(
                        |error| match error {
                            VariantError::Unregistered => {
                                format!("{at}: unregistered title locale {}", title.locale)
                            }
                            VariantError::Duplicate => {
                                format!("{at}: duplicate title locale {}", title.locale)
                            }
                        },
                    )?;
                    if !single_line(&title.text) {
                        return Err(format!("{at}: title must be nonempty single-line text"));
                    }
                    content_valid(&title.text).map_err(|e| format!("{at}: {e}"))?;
                }
                for id in &section.atoms {
                    if !atoms.contains_key(&id) {
                        return Err(format!("{at}: unknown atom {id}"));
                    }
                    if !placed.insert(id) {
                        return Err(format!("{at}: duplicate placement {id}"));
                    }
                }
            }
        }
        Ok(())
    }
    // verus-boundary 26025b507ee6f49ba554b342f696f896e8671c79921852678ac5e5726587a839 Supply registered UTF-8 files and diagnostics to resolve_bodies, then render the named layout and titles.
    pub fn compose<'a>(
        &'a self,
        output: &'a Output,
        files: &'a BTreeMap<String, Vec<u8>>,
    ) -> Result<Composition<'a>, String> {
        let locale = named(&self.locales, &output.locale).ok_or_else(|| {
            format!(
                "output {}: unregistered locale {}",
                output.id, output.locale
            )
        })?;
        let atoms = self.atoms.iter().map(|atom| (&atom.id, atom)).collect();
        let roots: Vec<_> = output.roots.iter().collect();
        let order = walk(&atoms, &roots)
            .map_err(|error| format!("output {}: {}", output.id, error.diagnostic()))?;
        let mut bodies = resolve_bodies(
            &order,
            &output.locale,
            |path| {
                std::str::from_utf8(
                    files
                        .get(path)
                        .ok_or_else(|| format!("missing registered file input {path}"))?,
                )
                .map_err(|e| e.to_string())
            },
            content_valid,
        )
        .map_err(|e| match e {
            BodyError::Missing(id) => format!(
                "output {}: atom {} missing selected locale {}",
                output.id, id, output.locale
            ),
            BodyError::File(e) => e,
            BodyError::Invalid(id, e) => format!(
                "output {} / atom {} / locale {}: {e}",
                output.id, id, output.locale
            ),
        })?;
        if let Some(id) = &output.layout {
            let at = format!("output {} layout {id}", output.id);
            let layout = layout_for(Some(id), &self.layouts)
                .ok()
                .flatten()
                .map(|index| &self.layouts[index])
                .ok_or_else(|| format!("output {}: unknown layout {id}", output.id))?;
            let mut available = bodies.drain(..).map(|body| (body.id, body)).collect();
            let mut arranged = Vec::new();
            for (index, section) in layout.sections.iter().enumerate() {
                let Some(depth) = rendered_depth(section.depth, output.title.is_some()) else {
                    return Err(format!(
                        "{at} section {}: depth exceeds 6 with output title",
                        index + 1
                    ));
                };
                let title = named(&section.titles, &output.locale).ok_or_else(|| {
                    format!(
                        "{at} section {}: missing selected locale {}",
                        index + 1,
                        output.locale
                    )
                })?;
                arranged.push(format!("{} {}", "#".repeat(depth.into()), title.text));
                let start = bodies.len();
                place_section(&mut available, &mut bodies, &section.atoms).map_err(|atom| {
                    format!("{at}: atom {atom} is outside the selected nonempty body closure")
                })?;
                arranged.extend(bodies[start..].iter().map(|body| body.text.to_owned()));
            }
            if !available.is_empty() {
                let missing = available.keys().map(|id| id.as_str()).collect::<Vec<_>>();
                return Err(format!(
                    "{at}: missing placement for {}",
                    missing.join(", ")
                ));
            }
            return Ok(Composition {
                markdown: arranged.join("\n\n"),
                locale,
                bodies,
            });
        }
        let markdown = bodies
            .iter()
            .map(|body| body.text)
            .collect::<Vec<_>>()
            .join("\n\n");
        Ok(Composition {
            markdown,
            locale,
            bodies,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Composition<'a> {
    pub markdown: String,
    pub locale: &'a Locale,
    pub bodies: Vec<Body<'a>>,
}

#[cfg(not(verus_keep_ghost))]
impl WalkError<'_> {
    // verus-boundary 4070d7707534e32b5dc5829f037eb6ba572614576ed7a66d8282de92e0da5f96 Render a dependency walk failure as its path diagnostic.
    fn diagnostic(self) -> String {
        match self {
            Self::Cycle(id, path) => {
                let mut chain: Vec<_> = path.into_iter().map(String::as_str).collect();
                chain.push(id.as_str());
                format!("dependency cycle: {}", chain.join(" -> "))
            }
            Self::Missing(id, path) => {
                let chain: Vec<_> = path.into_iter().map(String::as_str).collect();
                format!(
                    "unresolved atom {id}; dependency chain: {}",
                    chain.join(" -> ")
                )
            }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Output {
    // verus-boundary 22141f9aa1ce73ae609285a25866d0623f9f20bd820b85d83a940fc932ea3ccb Format the owned output marker using registered fields.
    fn marker(&self, edge: &str) -> String {
        format!(
            "<!-- chrono-instructions:output producer=chrono-instructions id={} format={} {edge} -->",
            self.id,
            self.format.label()
        )
    }
    // verus-boundary 78d5b18941d7dd11309f74a1efed858a5ae5da31c85f3a18d9b64198f908d70b Format optional Markdown title and body.
    pub fn title_body(&self, body: &str) -> String {
        match &self.title {
            Some(title) => format!("# {title}\n\n{body}"),
            None => body.into(),
        }
    }
    // verus-boundary 6d1c22cf858b989a8c2040ce33e08b83a82523c3a3bf9194ae842158295e626b Assemble UTF-8 projection bytes including the optional YAML header.
    pub fn projection(&self, notice: &str, body: &str) -> Vec<u8> {
        format!(
            "{}{}\n{}\n\n{}\n{}\n",
            self.skill.as_ref().map_or(String::new(), Skill::header),
            self.marker("begin"),
            notice,
            self.title_body(body),
            self.marker("end")
        )
        .into_bytes()
    }
    // verus-boundary 46f2fa208892b35fbf58a99fbee68ac4ebd38fbc0c00b68ab9733b8836ca2bea Decode the UTF-8 and JSON scalar header and pass marker observations to owned_projection.
    pub fn check_owned(&self, bytes: &[u8]) -> Result<(), String> {
        let failure = || {
            format!(
                "output {} ({}): unowned or malformed projection envelope; preserve the existing file and resolve ownership explicitly",
                self.id, self.path
            )
        };
        let text = std::str::from_utf8(bytes).map_err(|_| failure())?;
        let body = if self.format == Format::Skill {
            // Accept only the producer's scalar frontmatter shape, retaining YAML at byte zero.
            let mut lines = text.splitn(5, '\n');
            if lines.next() != Some("---") {
                return Err(failure());
            }
            let name = lines
                .next()
                .and_then(|s| s.strip_prefix("name: "))
                .ok_or_else(failure)?;
            let description = lines
                .next()
                .and_then(|s| s.strip_prefix("description: "))
                .ok_or_else(failure)?;
            let _: String = serde_json::from_str(name).map_err(|_| failure())?;
            let _: String = serde_json::from_str(description).map_err(|_| failure())?;
            if lines.next() != Some("---") {
                return Err(failure());
            }
            lines.next().ok_or_else(failure)?
        } else {
            text
        };
        if !owned_projection(
            body.starts_with(&format!("{}\n", self.marker("begin"))),
            body.ends_with(&format!("\n{}\n", self.marker("end"))),
            text.matches("<!-- chrono-instructions").count(),
        ) {
            return Err(failure());
        }
        Ok(())
    }
}
