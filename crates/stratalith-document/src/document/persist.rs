use super::{Document, Writer, emit, walk};
#[cfg(verus_keep_ghost)]
use crate::{
    field::capacity_error,
    restore_model::{Plan, describes, storable},
    restore_save::{advance, finish, live, start, tracks},
    wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*src),
    ensures
        storable(*src) && r.is_err() ==> capacity_error(r.unwrap_err()),
        r.is_ok() ==> forall|plan: Plan, raw: Seq<u8>|
            #[trigger] describes(*src, plan, raw) ==> r.unwrap()@ == prefix@ + raw,
))]
pub(crate) fn write(src: &Document, prefix: &[u8]) -> Result<Vec<u8>, &'static str> {
    let mut output = Writer::try_from_prefix(prefix)?;
    emit::write_count(&mut output, src.blocks.len())?;
    let mut pending = Vec::new();
    walk::descend(&mut pending, src.blocks.as_slice());
    let mut used = 0u32;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pending@ =~= src.blocks@.reverse());
        start(*src, prefix@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sound(*src),
            live(*src, pending@),
            tracks(*src, prefix@, pending@, output.bytes(), used as int),
        decreases u32::MAX - used,
    ))]
    while !pending.is_empty() {
        if used == u32::MAX {
            #[cfg(verus_keep_ghost)]
            proof! {
                if storable(*src) {
                    crate::restore_route::exists_plan(*src);
                    let (plan, raw) = choose|plan: Plan, raw: Seq<u8>|
                        #[trigger] describes(*src, plan, raw);
                    crate::restore_walk::start(*src, plan, raw);
                    assert(false);
                }
            }
            return Err("Too many document nodes");
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev = pending@;
            let ghost before = output.bytes();
            assert(src.arena.nodes@.contains_key(prev[prev.len() - 1].0));
        }
        let node = walk::pop_live(&src.arena, &mut pending).expect("linked document node");
        emit::write_node(&mut output, &node.kind, node.children.len())?;
        walk::descend(&mut pending, node.children.as_slice());
        #[cfg(verus_keep_ghost)]
        proof! { advance(*src, prefix@, prev, before, used as int); }
        used += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { finish(*src, prefix@, pending@, output.bytes(), used as int); }
    Ok(output.into_bytes())
}
