prelude
import S25Core.Escape

namespace S25

/-- Every lineage proof stays within the `STO-7` ancestor cap, and a complete one
    within its edge cap. -/
theorem lineageWalkBounded (s : NodeState) (bounds : LineageBounds) (fuel : Nat)
    (queue : List CheckedTx) (seen : List Digest) (found : Lineage)
    (within : found.ancestors.length ≤ bounds.ancestors)
    (edges : found.complete = true → found.edges ≤ bounds.edges) :
    let l := s.lineageWalk bounds fuel queue seen found
    l.ancestors.length ≤ bounds.ancestors ∧ (l.complete = true → l.edges ≤ bounds.edges) := by
  induction fuel generalizing queue seen found with
  | zero =>
    cases queue with
    | nil => exact ⟨within, edges⟩
    | cons _ _ => exact ⟨within, fun h => nomatch h⟩
  | succ fuel ih =>
    cases queue with
    | nil => exact ⟨within, edges⟩
    | cons item rest =>
      simp only [NodeState.lineageWalk]
      split
      · exact ⟨within, fun h => nomatch h⟩
      · rename_i room
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, Nat.not_lt] at room
        apply ih
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · intro _
          exact room.2

@[req "STO-7"]
theorem lineageBounded (s : NodeState) (bounds : LineageBounds) (member : CheckedTx) :
    (s.lineage bounds member).ancestors.length ≤ bounds.ancestors ∧
      ((s.lineage bounds member).complete = true → (s.lineage bounds member).edges ≤ bounds.edges) := by
  unfold NodeState.lineage
  simp only
  split
  · rename_i stopped
    exact ⟨Nat.zero_le _, fun h => by simp_all⟩
  · rename_i ready
    apply lineageWalkBounded
    · exact Nat.zero_le _
    · intro _
      simpa using ready

/-- The records the sweep keeps when the target's walk is incomplete: every
    selected record the retirement mask leaves countable. -/
def NodeState.unmasked (s : NodeState) (f : CheckedTx) : Bool :=
  !(s.retainedHistory.retiredEnvelopes.contains f.envelope &&
    !s.effectJournal.rows.any (fun row => row.member.envelope == f.envelope))

/-- An incomplete target walk supplies no exclusion: every unmasked selected
    record stays counted. -/
@[req "DUR-22"]
theorem countableIncomplete (s : NodeState) (bounds : LineageBounds) (c : CheckedTx) (lc : Lineage)
    (selected : List CheckedTx) (incomplete : lc.complete = false) :
    s.countable bounds c lc selected = selected.filter s.unmasked := by
  unfold NodeState.countable
  simp only [incomplete, Bool.false_and, Bool.false_eq_true, if_false]
  suffices fold : ∀ (kept : List CheckedTx) (budget : Nat),
      (selected.foldl (fun (acc : List CheckedTx × Nat) f =>
        if s.retainedHistory.retiredEnvelopes.contains f.envelope &&
            !s.effectJournal.rows.any (fun row => row.member.envelope == f.envelope) then acc
        else (acc.1 ++ [f], acc.2 - lc.edges * (s.lineage bounds f).edges)) (kept, budget)).1 =
        kept ++ selected.filter s.unmasked by
    simpa using fold [] bounds.comparisons
  induction selected with
  | nil => intro kept _; simp
  | cons f rest ih =>
    intro kept budget
    simp only [List.foldl_cons, List.filter_cons, NodeState.unmasked]
    split
    · rename_i masked
      simp only [masked, Bool.not_true, Bool.false_eq_true, if_false]
      exact ih kept budget
    · rename_i open_
      simp only [Bool.not_eq_true] at open_
      simp only [open_, Bool.not_false, if_true]
      rw [ih]
      simp

/-- `H_e` is empty for an incomplete walk, so it excludes no live output. -/
@[req "DUR-22"]
theorem consumedIncomplete (l : Lineage) (v : ChainView) (incomplete : l.complete = false) :
    l.consumed v = [] := by
  simp [Lineage.consumed, incomplete]

/-- The production check uses the normative `STO-7` limits. -/
@[req "STO-7"]
theorem protectedValueNormative (s : NodeState) (c : CheckedTx) (v : ChainView) :
    s.protectedValue c v = s.protectedValueWith ⟨256, 16384, 1000000⟩ c v := rfl

end S25
