prelude
import S25Proofs.Authority

namespace S25

def LedgerBound (cfg : Config) (s : NodeState) : Prop :=
  ledgerOutflow s.hotLedger ≤ cfg.policy.hotMaxWindow

theorem commitLedgerBound (cfg : Config) (s : NodeState) (result : Transition Effect)
    (bounded : LedgerBound cfg s) :
    LedgerBound cfg (Node.commitLedger cfg s result).state := by
  unfold Node.commitLedger
  split
  · rename_i limit
    have bound := result.state.ledger.bound
    rw [limit] at bound
    exact bound
  · exact bounded

theorem failedRelayKeepsLedger (s : NodeState) (env : StepEnv) (effects : List Effect) :
    (s.retainFailedRelay env effects).ledger = s.ledger := by
  simp only [NodeState.retainFailedRelay]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem stepLedgerBound (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (bounded : LedgerBound cfg s) : LedgerBound cfg (Node.step cfg s env action).state := by
  unfold LedgerBound
  delta Node.step Node.stepWith Node.commitLatches
  simp only [NodeState.hotLedger, failedRelayKeepsLedger]
  exact commitLedgerBound cfg s _ bounded

def Federation.LedgerBound (cfg : FederationConfig) (world : Federation) : Prop :=
  ∀ node ∈ world.states, ledgerOutflow node.2.hotLedger ≤ cfg.policy.hotMaxWindow

theorem lookupLedgerBound (cfg : FederationConfig) (world : Federation) (node : NodeId) (s : NodeState)
    (worldBound : world.LedgerBound cfg) (found : world.lookup node = some s) :
    ledgerOutflow s.hotLedger ≤ cfg.policy.hotMaxWindow := by
  unfold Federation.lookup at found
  cases chosen : world.states.find? (fun p => p.1 == node) with
  | none => simp [chosen] at found
  | some p =>
    have mem := List.mem_of_find?_eq_some chosen
    simp [chosen] at found
    exact found ▸ worldBound _ mem

theorem applyNodeLedgerBound (cfg : FederationConfig) (world : Federation) (node : NodeId)
    (env : StepEnv) (action : Action) (worldBound : world.LedgerBound cfg) :
    (world.applyNode cfg node env action).LedgerBound cfg := by
  cases findCfg : cfg.nodes.find? (fun c => c.member.node == node) with
  | none => simpa [Federation.applyNode, findCfg] using worldBound
  | some localCfg =>
    cases findNode : world.lookup node with
    | none => simpa [Federation.applyNode, findCfg, findNode] using worldBound
    | some s =>
      intro p mem
      simp [Federation.applyNode, Federation.collect, findCfg, findNode] at mem
      obtain ⟨oldNode, oldState, wasMember, image⟩ := mem
      rw [← image]
      split
      · have configuration := cfg.sealed localCfg (List.mem_of_find?_eq_some findCfg)
        have before : LedgerBound localCfg s := by
          unfold LedgerBound
          rw [configuration]
          exact lookupLedgerBound cfg world node s worldBound findNode
        have after := stepLedgerBound localCfg s env action before
        simpa [LedgerBound, configuration] using after
      · exact worldBound _ wasMember

theorem federationLedgerBound (cfg : FederationConfig) (world : Federation)
    (action : FederationAction) (worldBound : world.LedgerBound cfg) :
    (world.step cfg action).LedgerBound cfg := by
  cases action with
  | attempt n env a => exact applyNodeLedgerBound cfg world n env a worldBound
  | deliver index header token env =>
    simp only [Federation.step]
    split
    · exact worldBound
    · exact applyNodeLedgerBound cfg _ _ _ _ worldBound
  | extract key =>
    simp only [Federation.step]
    split <;> exact worldBound

theorem foldLedgerBound (cfg : FederationConfig) (world : Federation)
    (trace : List FederationAction) (worldBound : world.LedgerBound cfg) :
    (trace.foldl (Federation.step cfg) world).LedgerBound cfg := by
  induction trace generalizing world with
  | nil => exact worldBound
  | cons action rest ih => exact ih _ (federationLedgerBound cfg world action worldBound)

theorem runLedgerBound (cfg : FederationConfig) (trace : List FederationAction) :
    (Federation.run cfg trace).LedgerBound cfg := by
  apply foldLedgerBound
  intro row mem
  obtain ⟨node, _, rfl⟩ := List.mem_map.mp mem
  exact Nat.zero_le _

def includedCharge (rows : List Reservation) (window now : Nat) (member : Digest × Nat) : Bool :=
  rows.any (fun row => trailingCharge window now member.1 row && row.outflow == member.2)

theorem sumExcludesOne (rows : List Reservation) (row : Reservation) (member : row ∈ rows) :
    ledgerOutflow (rows.filter (fun r => r.member != row.member)) + row.outflow ≤ ledgerOutflow rows := by
  induction rows with
  | nil => contradiction
  | cons h rest ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst h
      have bound := filteredOutflowLe rest (fun r => r.member != row.member)
      simp [ledgerOutflow] at bound ⊢
      omega
    · have bound := ih tail
      by_cases eq : h.member = row.member <;> simp [ledgerOutflow, eq] at bound ⊢ <;> omega

theorem chargeByOtherId (rows : List Reservation) (window now : Nat)
    (member : Digest × Nat) (removed : Digest) (other : member.1 ≠ removed) :
    includedCharge (rows.filter (fun r => r.member != removed)) window now member =
      includedCharge rows window now member := by
  apply Bool.eq_iff_iff.mpr
  simp only [includedCharge, List.any_eq_true, List.mem_filter, trailingCharge, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, ⟨mem, _⟩, facts⟩
    exact ⟨row, mem, facts⟩
  · rintro ⟨row, mem, facts⟩
    refine ⟨row, ⟨mem, ?_⟩, facts⟩
    have rowId : row.member = member.1 := facts.1.1.1
    simp [rowId, other]

theorem localCountedChargesBound (cohort : List (Digest × Nat)) (distinct : (cohort.map Prod.fst).Nodup)
    (rows : List Reservation) (window now : Nat) :
    (cohort.map (fun member => if includedCharge rows window now member then member.2 else 0)).sum ≤
      ledgerOutflow rows := by
  induction cohort generalizing rows with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨distinctFirst, distinctRest⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons, List.sum_cons]
    cases counted : includedCharge rows window now first
    · simpa [counted] using ih distinctRest rows
    · let deduct := rows.filter (fun r => r.member != first.1)
      have same (p : Digest × Nat) (mem : p ∈ rest) :
          includedCharge deduct window now p = includedCharge rows window now p := by
        apply chargeByOtherId
        intro eq
        exact distinctFirst (eq ▸ List.mem_map_of_mem (f := Prod.fst) mem)
      have equal : rest.map (fun p => if includedCharge deduct window now p then p.2 else 0) =
          rest.map (fun p => if includedCharge rows window now p then p.2 else 0) :=
        List.map_congr_left (fun p mem => by rw [same p mem])
      have restBound := ih distinctRest deduct
      rw [equal] at restBound
      simp only [includedCharge, List.any_eq_true, trailingCharge, Bool.and_eq_true, beq_iff_eq] at counted
      obtain ⟨row, mem, ⟨⟨⟨id, _⟩, _⟩, value⟩⟩ := counted
      have bounded := sumExcludesOne rows row mem
      simp only [id, value] at bounded
      dsimp [deduct] at restBound
      simp only [if_true]
      omega

@[req "POL-20"]
theorem law5 (cfg : FederationConfig) : Law5 cfg := by
  intro trace honest cohort clock q world _ distinct _ _ supported
  apply composedHotBoundFromLocalAccounting cfg trace honest cohort clock q supported
  intro node _
  change (cohort.map (fun member =>
    if chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node member then
      member.2 else 0)).sum ≤ cfg.policy.hotMaxWindow
  unfold chargedAt
  cases found : (Federation.run cfg trace).lookup node with
  | none =>
    simp [sumConstant]
  | some s =>
    have accounted := localCountedChargesBound cohort distinct s.hotLedger cfg.policy.hotWindow (clock node)
    have bound := lookupLedgerBound cfg _ node s (runLedgerBound cfg trace) found
    apply Nat.le_trans _ bound
    simpa [found, includedCharge] using accounted

/-- The coefficient of L5 for a federation of `2t − 1` nodes of which `compromised < t` are not
honest, when every cohort member is charged at `t − compromised` honest nodes. -/
@[req "POL-20"]
theorem hotCoefficient (cfg : FederationConfig) (trace : List FederationAction) (honest : List NodeId)
    (cohort : List (Digest × Nat)) (clock : NodeId → Nat) (t compromised : Nat)
    (tolerated : compromised < t) (size : honest.length = Figures.nOf t - compromised)
    (nodes : honest.Nodup) (distinct : (cohort.map Prod.fst).Nodup)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (charged : ∀ id ∈ cohort, t - compromised ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node id)).length) :
    (t - compromised) * (cohort.map Prod.snd).sum ≤ (Figures.nOf t - compromised) * cfg.policy.hotMaxWindow :=
  size ▸ law5 cfg trace honest cohort clock (t - compromised) nodes distinct (by omega) members charged

/-- With no compromised node the cohort's outflow is at most `(2 − 1/t) × cap`, cleared of the division. -/
@[req "POL-20"]
theorem hotCoefficientC0 (cfg : FederationConfig) (trace : List FederationAction) (honest : List NodeId)
    (cohort : List (Digest × Nat)) (clock : NodeId → Nat) (t : Nat) (positive : 0 < t)
    (size : honest.length = Figures.nOf t) (nodes : honest.Nodup) (distinct : (cohort.map Prod.fst).Nodup)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (charged : ∀ id ∈ cohort, t ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node id)).length) :
    t * (cohort.map Prod.snd).sum ≤ (Figures.upperMultiple * t - Figures.c0Numerator) * cfg.policy.hotMaxWindow :=
  hotCoefficient cfg trace honest cohort clock t 0 positive size nodes distinct members charged

end S25
