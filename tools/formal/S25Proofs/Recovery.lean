prelude
import S25Core.Recovery

namespace S25

/-- Every input of a composed Recovery transaction spends one of the named coins with the
    descriptor's lock as its sequence number, that lock is in `CHN-4`'s canonical form, and the
    version is 2. -/
@[req "CHN-4"]
theorem recoverySequenceMatchesLock (lock : Nat) (coins : List Outpoint) (outputs : List Output)
    (tx : UnsignedTx) (composed : recoveryTransaction lock coins outputs = some tx) :
    tx.version = 2 ∧ (∀ input ∈ tx.inputs, input.sequence = lock) ∧
      Figures.canonicalLock lock = true ∧
      tx.inputs.map (·.point) = coins ∧ tx.inputs ≠ [] ∧ tx.outputs = outputs := by
  unfold recoveryTransaction at composed
  split at composed
  · next guarded =>
    simp only [recoveryLock, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at guarded
    obtain ⟨⟨locked, some⟩, _⟩ := guarded
    cases composed
    refine ⟨rfl, ?_, locked, ?_, ?_, rfl⟩
    · intro input member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      rfl
    · simp only [List.map_map]
      exact List.map_id' coins
    · simpa using some
  · cases composed

end S25
