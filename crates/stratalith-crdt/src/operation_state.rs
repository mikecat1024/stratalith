use crate::OperationId;
use std::collections::BTreeMap;

#[derive(Debug)]
pub struct ConflictingOperationState;

#[derive(PartialEq)]
#[cfg_attr(test, derive(Clone, Copy))]
pub(super) enum OperationState {
    Active,
    Undone,
}

struct Switch {
    version: (u64, OperationId),
    state: OperationState,
}

#[derive(Default)]
pub(super) struct OperationStates {
    latest: BTreeMap<OperationId, Switch>,
}

impl OperationStates {
    pub(super) fn is_active(&self, target: OperationId) -> bool {
        self.latest
            .get(&target)
            .is_none_or(|switch| switch.state == OperationState::Active)
    }

    pub(super) fn apply(
        &mut self,
        target: OperationId,
        clock: u64,
        switch: OperationId,
        state: OperationState,
    ) -> Result<(), ConflictingOperationState> {
        let version = (clock, switch);
        if let Some(current) = self.latest.get(&target) {
            if version == current.version && state != current.state {
                return Err(ConflictingOperationState);
            }
            if version <= current.version {
                return Ok(());
            }
        }
        self.latest.insert(target, Switch { version, state });
        Ok(())
    }
}
