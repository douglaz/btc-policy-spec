import BtcPolicy.EscapeAccounting
import BtcPolicy.Exhibits.Fixtures
import BtcPolicy.RetainedRelease

namespace BtcPolicy.Exhibits.EscapeAccounting

open BtcPolicy.EscapeAccounting
open BtcPolicy.Clocks (Wall)

def shape (inputs scripts : List Nat) : Shape :=
  { version := 2, lockTime := 0, sequences := inputs.map (fun _ => 4294967293), inputs, scripts }

def oldEscape : Tx :=
  { txid := 10, shape := shape [1] [7], signedInputs := [(1, 1000000)],
    outputs := [(3, 999000)], delivered := 999000 }

def hotParent : Tx :=
  { txid := 20, shape := shape [1] [8, 9], signedInputs := [(1, 1000000)],
    outputs := [(4, 99000), (2, 900000)], delivered := 0 }

def secondEscape : Tx :=
  { txid := 30, shape := shape [2] [7], signedInputs := [(2, 900000)],
    outputs := [(5, 899000)], delivered := 899000 }

def family (id : Nat) (t : Tx) : Family :=
  { id, envelope := t.shape, claims := t.signedInputs, variants := [t] }

def oldFamily := family 101 oldEscape
def newFamily := family 102 secondEscape

def createOutpoint (o : Nat) : Nat :=
  if o == 2 || o == 4 then hotParent.txid else
  if o == 3 then oldEscape.txid else if o == 5 then secondEscape.txid else 1

def viewBefore : View :=
  { chain := ⟨100, 200⟩, sequence := 0, confirmed := [(1, 1000000)], pending := [],
    resident := [], mined := [], authorized := [oldEscape, hotParent],
    confirmedValues := [], retainedValues := [], creator := createOutpoint }

def viewConfirmed : View :=
  { viewBefore with chain := ⟨101, 201⟩, confirmed := [(2, 900000)], mined := [hotParent.txid] }

def viewResident : View :=
  { viewBefore with
    sequence := 1
    confirmed := []
    pending := [(hotParent.txid, (2, 900000))]
    resident := [hotParent.txid] }

def prior : History :=
  { selected := [oldFamily.id], records := [oldFamily], reservedMasks := [oldFamily.envelope] }

def register (h : History) (f : Family) : History :=
  (if h.records.contains f then some h else
    prepareFresh h f.freshMaterial [] [] f.recordCharge
      (fun _ => f.id) >>= fun (reserved, _) => materialize reserved f).getD h

/-- The first hot path and checked selection precede the second checked registration. -/
def afterRegistration : History :=
  select (select (register prior newFamily) newFamily.id) 103

def firstPass : Attempt := { view := viewBefore, history := prior, target := oldFamily, paths := fun _ => [] }

def secondPass (view : View) : Attempt :=
  { view, history := afterRegistration, target := newFamily,
    paths := fun id => if id == newFamily.id then [[hotParent]] else [] }

def needed (value pct : Nat) : Nat := (value * pct + 99) / 100

@[req "DUR-22"]
theorem confirmed_second_spend :
    denominatorAt firstPass = some 1000000 ∧
      (secondPass viewConfirmed).ancestors newFamily = [hotParent] ∧
      (secondPass viewConfirmed).compatible oldFamily = false ∧
      denominatorAt (secondPass viewConfirmed) = some 900000 ∧
      needed 900000 95 = 855000 ∧ Coverage.covers secondEscape.delivered 900000 95 = true := by decide

@[req "DUR-22"]
theorem resident_second_spend :
    viewResident.live = [(2, 900000)] ∧
      (secondPass viewResident).ancestors newFamily = [hotParent] ∧
      (secondPass viewResident).compatible oldFamily = false ∧
      denominatorAt (secondPass viewResident) = some 900000 ∧
      needed 900000 95 = 855000 ∧ Coverage.covers secondEscape.delivered 900000 95 = true := by decide

@[req "DUR-10"]
theorem first_cohort_is_checked : cohortAt .checkedMaterial afterRegistration = [101, 102] := by decide

def stamp (a : Attempt) : ViewStamp :=
  { tip := a.view.chain, sequence := a.view.sequence, ledger := a.history.generation,
    registry := 0, lineage := 0, selection := 0 }

def evidence (height : Nat) : Evidence :=
  let hashes := (List.range (height - 100 + 1)).map (· + 200)
  let chain : Chain.View := { activeAt := fun h => if 100 ≤ h then hashes[h - 100]? else none,
                              tip := ⟨height, height + 100⟩ }
  { spender := hotParent, reply := ⟨hotParent.txid, ⟨100, 200⟩⟩,
    scan := { blocks := Watchtower.blocksOf hashes 100 199, spends := [hotParent.txid], after := chain },
    parent := some 199, view := chain }

def retirementPass (height : Nat) : Attempt :=
  { firstPass with
    view := { viewConfirmed with chain := (evidence height).view.tip }
    history := (reserveScan prior 131072).getD prior }

def preflightFor (a : Attempt) (e : Evidence) : RetirementPreflight :=
  a.observeRetirement (stamp a) (fun id => if id == e.reply.txid then some e.reply else none)
    (fun _ _ => some ⟨e.parent, e.scan⟩) true none

def retirementWith (rule : Retirement.Boundary) (height : Nat) : Option History :=
  let a := retirementPass height
  let e := evidence height
  retire rule a (preflightFor a e) e (stamp a) (stamp a)

def retirementAt := retirementWith .inclusiveTen

def currentRetirementAt (height : Nat) : Option History :=
  let a := retirementPass height
  let e := evidence height
  retireCurrent a (preflightFor a e) e (stamp a) (stamp a)

@[req "DUR-22"]
theorem retirement_boundary :
    currentRetirementAt 108 = none ∧
      (currentRetirementAt 109).isSome = true ∧ (currentRetirementAt 110).isSome = true ∧
      countable (retirementPass 108).history oldFamily = true ∧
      ((currentRetirementAt 109).map (countable · oldFamily)) = some false := by decide

@[req "DUR-22"]
theorem historical_retirement_boundary :
    retirementWith .eleven 109 = none ∧ (retirementWith .eleven 110).isSome = true := by decide

set_option maxRecDepth 4000 in
@[req "WTC-10"]
theorem bounded_retirement_range :
    let attempt := retirementPass 109
    let small := { attempt with history := (reserveScan prior 73728).getD prior }
    let oversized := evidence 109
    let tooLate := { attempt with view := { attempt.view with
      authorized := (List.range 256).map (fun i => { oldEscape with txid := 1000 + i }) ++ [hotParent] } }
    let confirm := fun txid => if txid == hotParent.txid then some oversized.reply else none
    let read := fun _ _ => some (⟨oversized.parent, oversized.scan⟩ : Retirement.RangeRead)
    let found := fun (a : Attempt) => (a.observeRetirement (stamp a) confirm read true none).reads.accepted.filter
      (·.evidence.isSome)
    (found attempt).length = 1 ∧
    (found small).isEmpty = true ∧
    (found tooLate).isEmpty = true ∧
    retire .inclusiveTen small (preflightFor small oversized) oversized (stamp small) (stamp small) = none ∧
    retire .inclusiveTen tooLate (preflightFor tooLate oversized) oversized (stamp tooLate) (stamp tooLate) = none := by decide

set_option maxRecDepth 4000 in
@[req "WTC-10"]
theorem retry_uses_first_order_and_charges_failed_calls :
    let a := retirementPass 109
    let first := List.range 256 |>.map (fun i => { hotParent with txid := 1000 + i })
    let start := { a with view := { a.view with authorized := first ++ first.take 1 } }
    let retry := { a with view := { a.view with authorized := hotParent :: (first.drop 1).reverse } }
    let e := evidence 109
    let confirm := fun id => if id == hotParent.txid || id == 1001 then
      some ({ e.reply with txid := id } : Retirement.Confirmation) else none
    let read := fun _ _ => some (⟨e.parent, e.scan⟩ : Retirement.RangeRead)
    let look := retry.retirementLook (stamp retry) confirm read true
    let preflight := start.observeRetirement (stamp start) confirm (fun _ _ => none) false (some look)
    let result := preflight.reads
    let ids := first.map (·.txid)
    result.first.map (·.txid) = ids ∧
    (result.first.take 2).map (·.charged) = [4, 24] ∧
    result.retry.map (List.map (·.txid)) = some ids ∧
    (result.accepted.take 2).map (·.charged) = [0, 24] ∧
    (result.accepted.filter (·.evidence.isSome)).map (·.txid) = [1001] ∧
    ((retry.observeRetirement (stamp retry) confirm read true none).reads.accepted.filter (·.evidence.isSome)).map
      (·.txid) = [hotParent.txid, 1001] ∧
    (start.observeRetirement (stamp start) confirm read false
      (some { look with coherent := false })).reads.accepted.isEmpty = true ∧
    retire .inclusiveTen retry preflight e (stamp retry) (stamp retry) = none := by decide

set_option maxRecDepth 4000 in
@[req "WTC-10"]
theorem retry_commit_uses_the_accepted_exact_range :
    let a := retirementPass 109
    let others := (List.range 256).map (fun i => { hotParent with txid := 1000 + i })
    let initial := { a with view := { a.view with authorized := others } }
    let retry := { a with view := { a.view with authorized := hotParent :: others.reverse } }
    let e := evidence 109
    let hit := fun id => if id == hotParent.txid then some e.reply else none
    let read := fun _ _ => some (⟨e.parent, e.scan⟩ : Retirement.RangeRead)
    let look := retry.retirementLook (stamp retry) hit read true
    let excluded := initial.observeRetirement (stamp initial) hit read false (some look)
    let admitted := { initial with view := { initial.view with authorized := others.take 255 ++ [hotParent] } }
    let included := admitted.observeRetirement (stamp admitted) hit read false (some look)
    let discarded := admitted.observeRetirement (stamp admitted) hit read false
      (some { look with confirm := fun _ => none })
    let wrongParent := admitted.observeRetirement (stamp admitted) hit read false
      (some { look with read := fun _ _ => some ⟨some 198, e.scan⟩ })
    let changed := { e with scan := { e.scan with spends := [] } }
    Retirement.tenDeep retry.view.chain.height e.reply.block.height = true ∧
    retireCurrent retry excluded e (stamp retry) (stamp retry) = none ∧
    (retireCurrent retry included e (stamp retry) (stamp retry)).isSome = true ∧
    retireCurrent retry discarded e (stamp retry) (stamp retry) = none ∧
    retireCurrent retry wrongParent e (stamp retry) (stamp retry) = none ∧
    retireCurrent retry included changed (stamp retry) (stamp retry) = none := by decide

@[req "WTC-12"]
theorem retirement_checks_the_captured_last_hash :
    let a := retirementPass 109
    let e := evidence 109
    let failed := { e with scan := { e.scan with after :=
      { e.scan.after with activeAt := fun h => if h == 109 then none else e.scan.after.activeAt h } } }
    let bad := preflightFor a failed
    let good := preflightFor a e
    Watchtower.lastActive failed.scan = false ∧ Watchtower.lastActive e.scan = true ∧
    bad.reads.acceptedTip = some e.view.tip ∧ bad.reads.accepted.map (·.txid) = [oldEscape.txid, hotParent.txid] ∧
    bad.reads.accepted.any (·.evidence.isSome) = true ∧
    failed.scan.blocks = e.scan.blocks ∧ failed.scan.spends = e.scan.spends ∧
    failed.scan.after.tip = e.scan.after.tip ∧ failed.parent = e.parent ∧ failed.reply = e.reply ∧
    retire .inclusiveTen a bad failed (stamp a) (stamp a) = none ∧
    retire .inclusiveTen a bad e (stamp a) (stamp a) = none ∧
    (retire .inclusiveTen a good e (stamp a) (stamp a)).isSome = true := by decide

def mixedEvidence : Evidence :=
  let e := evidence 109
  let blocks := Watchtower.blocksOf [200, 201, 202, 203, 504, 505, 506, 507, 508, 509] 100 199
  { e with scan := { e.scan with blocks } }

def straddledEvidence : Evidence :=
  let e := evidence 109
  let blocks := e.scan.blocks.map fun b => if b.height == 104 then { b with prev := 503 } else b
  { e with scan := { e.scan with blocks } }

@[req "WTC-12"]
theorem returned_tip_refuses_both_scans :
    let a := retirementPass 109
    retire .inclusiveTen a (preflightFor a mixedEvidence) mixedEvidence (stamp a) (stamp a) = none ∧
    retire .inclusiveTen a (preflightFor a straddledEvidence) straddledEvidence (stamp a) (stamp a) = none := by decide

def signedRow (cid : Nat) (tx : Tx) (role : Role) (self : Nat := 1) : Partial :=
  ⟨cid, tx, role, 0, ⟨tx.txid + 1000, tx.signedInputs, 0, 8⟩, (tx.txid, 0), self, 0⟩

def alias (role : Role) : Partial := signedRow (if role == .automatic then oldFamily.id else 104) oldEscape role

def aliasPass (h : History) : Attempt :=
  { firstPass with history := { h with reserved := [alias .automatic, alias .clawback] } }

def exposeAlias (a : Attempt) (role : Role) (pin : ViewStamp) : Option History :=
  authorize .coverageExempt .checkedMaterial a ⟨pin, [alias role], none⟩ (stamp a) (alias role) 95 true

@[req "DUR-36"]
theorem clawback_after_retirement :
    let h := (retirementAt 109).getD {}
    let a := aliasPass h
    exposeAlias a .automatic (stamp a) = none ∧
    ((authorize currentClawback .checkedMaterial a ⟨stamp a, [alias .clawback], none⟩ (stamp a)
        (alias .clawback) 95 true).map fun h => (h.masked oldFamily, countable h oldFamily)) =
      some (true, true) := by decide

@[req "DUR-22"]
theorem earlier_exposure_blocks_retirement :
    let a := aliasPass prior
    let h := (exposeAlias a .automatic (stamp a)).getD {}
    let attempt := { retirementPass 109 with history := (reserveScan h 131072).getD h }
    (exposeAlias a .automatic (stamp a)).isSome = true ∧
    (retirementAt 109).isSome = true ∧
    retire .inclusiveTen attempt (preflightFor attempt (evidence 109)) (evidence 109)
      (stamp attempt) (stamp attempt) = none := by decide

@[req "DUR-29"]
theorem stale_permit_refuses :
    let a := aliasPass prior
    exposeAlias a .automatic { stamp a with lineage := 1 } = none := by decide

@[req "DUR-22"]
theorem removed_anchor_stops_only_automatic :
    let retired := aliasPass ((retirementAt 109).getD {})
    let successor := signedRow newFamily.id secondEscape .automatic
    let h := select (register retired.history newFamily) newFamily.id
    let h := { h with reserved := successor :: h.reserved }
    let mask : Mask := ⟨oldFamily.envelope, hotParent.txid, ⟨100, 200⟩, ⟨109, 209⟩⟩
    let missing := observeAnchor h mask none ⟨109, 209⟩
    let removed := observeAnchor h mask (some 400) ⟨109, 409⟩
    let attempt := { secondPass viewConfirmed with history := h }
    let stopped := { attempt with history := removed }
    let auth := fun a => authorize .coverageExempt .checkedMaterial a ⟨stamp a, [successor], none⟩
      (stamp a) successor 95 true
    missing.retirementFault = false ∧ removed.retirementFault = true ∧ removed.retired = h.retired ∧
      h.masked newFamily = false ∧ (auth attempt).isSome = true ∧ auth stopped = none ∧
      (exposeAlias (aliasPass removed) .clawback (stamp (aliasPass removed))).isSome = true := by
  decide

def partialOld : Family :=
  { oldFamily with envelope := shape [11, 12] [7], claims := [(11, 600000), (12, 400000)], variants := [] }

def partialParent : Tx :=
  { hotParent with
    shape := shape [11] [8, 9]
    signedInputs := [(11, 600000)]
    outputs := [(18, 99000), (13, 500000)] }

def partialChild : Tx :=
  { secondEscape with
    shape := shape [13] [7]
    signedInputs := [(13, 500000)]
    outputs := [(5, 499000)]
    delivered := 499000 }

def partialInputPass : Attempt :=
  let child := family 106 partialChild
  { target := child
    history := { selected := [partialOld.id, child.id], records := [partialOld, child] }
    view := { viewConfirmed with
      confirmed := [(12, 400000), (13, 500000)]
      authorized := [partialParent]
      creator := fun o => if o == 13 then partialParent.txid else o }
    paths := fun id => if id == child.id then [[partialParent]] else [] }

@[req "DUR-22"]
theorem unconsumed_input_stays_live :
    partialInputPass.compatible partialOld = false ∧
    denominatorAt partialInputPass = some 900000 ∧ Coverage.covers 499000 900000 95 = false := by decide

def addRecord (a : Attempt) (f : Family) : Attempt :=
  { a with history := select (register a.history f) f.id }

def forgedClaim : Family :=
  { id := 107, envelope := shape [12] [7], claims := [(12, 1)], variants := [] }

def allegedCreator : Tx :=
  { txid := 40, shape := shape [14] [7], signedInputs := [(14, 1)], outputs := [(12, 1)], delivered := 1 }

@[req "DUR-22"]
theorem raw_id_and_ungrounded_output :
    let a := partialInputPass
    denominatorAt { a with history := select a.history forgedClaim.id } = some 900000 ∧
    denominatorAt (addRecord a forgedClaim) = none ∧
    (addRecord a (family 108 allegedCreator)).exclusions.contains 12 = false ∧
    denominatorAt (addRecord a (family 108 allegedCreator)) = some 900001 := by decide

def ladderBase : Tx :=
  { oldEscape with
    shape := shape [1] [7, 8]
    outputs := [(15, 951000), (16, 40000)]
    delivered := 951000 }

def oldRung : Tx := { ladderBase with txid := 29, outputs := [(17, 950000), (2, 40000)], delivered := 950000 }

@[req "DUR-22"]
theorem old_rung_child_has_no_conflict :
    let old := family 301 ladderBase
    let child := family 302
      { secondEscape with signedInputs := [(2, 40000)], outputs := [(5, 38000)], delivered := 38000 }
    let a : Attempt := {
      target := child
      history := { selected := [301, 302], records := [old, child] }
      view := { viewConfirmed with
        confirmed := [(2, 40000)]
        authorized := [oldRung]
        mined := [oldRung.txid]
        creator := fun o => if o == 2 then oldRung.txid else o }
      paths := fun id => if id == child.id then [[oldRung]] else [] }
    old.contains oldRung = true ∧ a.ancestors child = [oldRung] ∧
      a.compatible old = true ∧ denominatorAt a = some 1040000 ∧
      Coverage.covers 38000 1040000 95 = false := by decide

@[req "STO-7"]
theorem full_history_preserves_old_authority :
    let a := aliasPass { prior with usage := { records := 4096, bytes := 128 * 1024 * 1024 } }
    prepareFresh a.history oldFamily.freshMaterial [] [] { records := 1 }
      (fun _ => 119) = none ∧
    (exposeAlias a .automatic (stamp a)).isSome = true := by decide

@[req "STO-7"]
theorem independent_capacity :
    withinHistory ⟨4096, 262144, 65536, 262144, 134217728⟩ = true ∧
    withinHistory { records := 4097 } = false ∧ withinHistory { inputs := 262145 } = false ∧
    withinHistory { entries := 65537 } = false ∧ withinHistory { edges := 262145 } = false ∧
    withinHistory { bytes := 134217729 } = false := by decide

@[req "DUR-36"]
theorem alias_restores_floor_across_rebirth :
    let retired := (retirementAt 109).getD {}
    let aliasAttempt := aliasPass retired
    let journaled := (exposeAlias aliasAttempt .clawback (stamp aliasAttempt)).getD {}
    let reentry := { oldFamily with id := 405 }
    let later := { aliasPass (select (register journaled reentry) reentry.id) with target := reentry }
    let atSecond : Attempt := { secondPass viewConfirmed with paths := fun _ => [] }
    let before := addRecord { atSecond with history := retired } newFamily
    let after := addRecord { atSecond with history := journaled } newFamily
    denominatorAt before = some 900000 ∧ denominatorAt after = some 1900000 ∧
    later.history.masked reentry = true ∧ countable later.history reentry = true ∧
    exposeAlias later .automatic (stamp later) = none := by decide

def mixA : Tx := { oldEscape with signedInputs := [(1, 960000)], outputs := [(3, 950000)], delivered := 950000 }
def mixB : Tx := { secondEscape with signedInputs := [(2, 40000)], outputs := [(5, 38000)], delivered := 38000 }
def mixFirst := family 601 mixA
def mixSecond := family 602 mixB
def mixRow (cid : Nat) (tx : Tx) (role : Role) : Partial :=
  signedRow (if role == .clawback then cid + 10 else cid) tx role

def mixAttempt : Attempt :=
  { view := { viewBefore with
      confirmed := [(1, 960000), (2, 40000)]
      authorized := [mixA, mixB]
      creator := fun o => 100 + o }
    history := {
      selected := [mixFirst.id, mixSecond.id]
      records := [mixFirst, mixSecond]
      reserved := [mixRow mixFirst.id mixA .automatic, mixRow mixSecond.id mixB .automatic,
        mixRow mixSecond.id mixB .clawback] }
    target := mixFirst, paths := fun _ => [] }

def mixAuthorize (a : Attempt) (tx : Tx) (role : Role) : Option History :=
  let row := mixRow a.target.id tx role
  authorize .coverageExempt .checkedMaterial a ⟨stamp a, [row], none⟩ (stamp a) row 95 true

@[req "DUR-36"]
theorem two_mixed_authorizations :
    let first := mixAuthorize mixAttempt mixA .automatic
    let second := { mixAttempt with target := mixSecond, history := first.getD {} }
    first.isSome = true ∧ first.map History.cohort = some (some [601, 602]) ∧
    mixAuthorize second mixB .automatic = none ∧
    ((mixAuthorize second mixB .clawback).map (fun h => h.journal.map (·.tx.txid))) = some [30, 10] ∧
    mixA.delivered + mixB.delivered = 988000 := by decide

@[req "DUR-36"]
theorem mixed_branch_valid : CanCoConfirm [mixA, mixB] mixA mixB := by
  refine ⟨by simp, by simp, ?_⟩
  intro x hx y hy o hxo hyo
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · simp_all [mixA, mixB, oldEscape, secondEscape, shape]
  · simp_all [mixA, mixB, oldEscape, secondEscape, shape]
  · rfl

@[req "DUR-10"]
theorem late_material_stays_outside_first_cohort :
    let early := { oldEscape with signedInputs := [(1, 100000)], outputs := [(3, 95000)], delivered := 95000 }
    let late := { secondEscape with signedInputs := [(2, 2000000)], outputs := [(5, 1995000)], delivered := 1995000 }
    let f := family 661 early
    let g := family 662 late
    let a := { mixAttempt with
      target := f
      history := {
        selected := [661, 662]
        records := [f]
        reserved := [mixRow f.id early .automatic, mixRow g.id late .automatic] }
      view := { viewBefore with confirmed := [(1, 100000)] } }
    let before := mixAuthorize a early .automatic
    let b := { a with
      target := g
      history := register (before.getD {}) g
      view := { viewConfirmed with confirmed := [(2, 2000000)] } }
    let after := mixAuthorize b late .automatic
    before.map History.cohort = some (some [661]) ∧ denominatorAt b = some 2100000 ∧
      after.map History.cohort = some (some [661]) := by decide

/-! The current transition uses the same retained floor at local preparation and assembly. -/

open RetainedRelease (Observation Variant ReleasePass WitnessStore ClawRequest ClawEvaluation)

def kernelTx (tx : Tx) : Kernel.Tx := ⟨tx.txid, tx.shape.inputs, 0⟩

def liveCandidate (f : Family) (tx : Tx) : Kernel.Cand :=
  { Kernel.RegistrationCases.cand f.id (kernelTx tx) false (some 100) 200 with
    pair := some (99, f.id), quorum := true, baseSig := 8 }

def oldCand := liveCandidate oldFamily oldEscape
def newCand := liveCandidate newFamily secondEscape

def oldVariant : Variant := ⟨⟨oldCand.tx, oldCand.baseSig⟩, oldEscape, 1010, .automatic, [810]⟩
def newVariant : Variant := ⟨⟨newCand.tx, newCand.baseSig⟩, secondEscape, 1030, .automatic, [830]⟩

def backend (v : View) : Sweep.Backend :=
  { tip := v.chain, sequence := v.sequence, confirmed := v.confirmed, pending := v.pending,
    mempool := v.resident.map (fun x => (x, [1])), mined := v.mined.map (fun x => (x, [1])),
    medians := [(BumpTarget.anchor v.chain.height, 1)] }

def observed (a : Attempt) : Observation :=
  { stamp := stamp a, view := a.view, backend := backend a.view,
    variantAt := fun cid k =>
      if k != 0 then none else if cid == oldCand.id then some oldVariant
      else if cid == newCand.id then some newVariant else none,
    paths := a.paths }

def currentHistory (a : Attempt) : History :=
  { a.history with reserved := [oldVariant.row oldCand.id 1 0, newVariant.row newCand.id 1 0] }

def worldFor : Kernel.World :=
  ⟨{ Kernel.RegistrationCases.A with
      id := 1
      t := 1
      armed := true
      sweepActive := true
      selected := [(oldCand.id, true), (newCand.id, true)]
      cands := [oldCand, newCand] }, []⟩

def stateFor (a : Attempt) : RetainedRelease.State := { live := ⟨worldFor, []⟩, history := currentHistory a }

def book : Sweep.Book :=
  { value := fun o => if o == 1 then 1000000 else if o == 2 then 900000 else if o == 3 then 999000
          else if o == 5 then 899000 else 0,
    outputs := fun id => if id == oldEscape.txid then [3] else if id == secondEscape.txid then [5] else [],
    delivered := fun id => if id == oldEscape.txid then 999000 else if id == secondEscape.txid then 899000 else 0 }

def ladderCfg : Ladder.Cfg :=
  { pre := ⟨⟨95, [1, 2, 3], book, createOutpoint, .restoreAll, .countedWhenSpent, .overResident⟩,
      fun _ => 100, 1⟩,
    quota := 10, anchor := .onF }

def assemblyCfg : RungAssembly.Cfg :=
  ⟨ladderCfg, fun _ => [100], fun _ txs => txs.map (fun _ => .allowed)⟩

def rules := Kernel.InheritanceCases.rules
def ledgerCfg : Ledger.Config := ⟨10000000, 60⟩
def guards : Ledger.Guards := ⟨.retainOnMempool, .acceptedAdmission, .onCollection⟩

/-- These values would move both latches in the unguarded kernel, including the empty listing. -/
def incoming : Kernel.Env :=
  { Kernel.RegistrationCases.envAt 120 120 with
    withheld := [], starved := [], ladder := [(oldCand.id, ⟨7, 8⟩, []), (newCand.id, ⟨8, 9⟩, [0])] }

def permitFor (a : Attempt) : Permit := ⟨stamp a, (currentHistory a).reserved, none⟩

def actualRelease (a : Attempt) (p : Permit) : Option (RetainedRelease.State × List Kernel.Exp) :=
  RetainedRelease.releaseWith .retained ladderCfg guards ledgerCfg rules incoming (stateFor a) .ladder (observed a) p

def releaseProjection (result : Option (RetainedRelease.State × List Kernel.Exp)) :
    Option (List Kernel.Track × List Nat) :=
  result.map fun (state, sent) =>
    (state.live.world.node.cands.map Kernel.Cand.track, sent.map Kernel.Exp.cid)

def assemblyState (o : Observation) (world : Kernel.World) : RetainedRelease.AssemblyState :=
  let sw : Sweep.State := {
    fed := ⟨fun _ => world, [], [], []⟩
    truth := o.backend
    obs := fun _ => some o.backend }
  RetainedRelease.beginPass { projected := { sw } } world.node.id sw

private def witnessStore (cid : Nat) : WitnessStore :=
  { node := 1, currentLifetime := fun id => if id == cid then some 1 else none }

private def retainRung (store : WitnessStore) (rung : Nat) (rows : List Partial) : WitnessStore :=
  rows.foldl (fun s p => s.retain rung p) store

def localWitness : Partial := newVariant.row newCand.id 1 0

private def localStore := (witnessStore newCand.id).retain 0 localWitness

def finalWeights (_ : Variant) (_ : List Partial) : List Nat := [100]

def currentDecision (a : Attempt) : Bool :=
  let o := observed a
  let s := stateFor a
  let released := RetainedRelease.releaseStep ladderCfg guards ledgerCfg rules incoming s .ladder o (permitFor a)
  released.any fun (next, sent) =>
    let current := observed { a with history := next.history }
    let st := assemblyState current next.live.world
    next.live.world.node.cands.map Kernel.Cand.track == [⟨0, 0⟩, ⟨0, 1⟩] &&
      sent.map Kernel.Exp.cid == [newCand.id] &&
      (RetainedRelease.assemble assemblyCfg rules st [] next.history current localStore
        finalWeights 1 newCand.id 0).isSome

@[req "DUR-21"]
theorem retained_second_spend_releases_and_assembles :
    denominatorAt (secondPass viewConfirmed) = some 900000 ∧
    denominatorAt (secondPass viewResident) = some 900000 ∧ needed 900000 95 = 855000 ∧
    currentDecision (secondPass viewConfirmed) = true ∧ currentDecision (secondPass viewResident) = true := by decide

@[req "DUR-22"]
theorem historical_gate_rebars_second_spend :
    let a := secondPass viewConfirmed
    let o := observed a
    let s := stateFor a
    let st := assemblyState o s.live.world
    RetainedRelease.policyDenominator .historical ladderCfg.pre.sweep
      (RetainedRelease.readFor o worldFor.node newCand) o.backend a newCand.tx = some 1900000 ∧
    releaseProjection (RetainedRelease.releaseWith .historical ladderCfg guards ledgerCfg rules incoming
      s .ladder o (permitFor a)) = some ([⟨0, 0⟩, ⟨0, 0⟩], []) ∧
    (RetainedRelease.assembleWith .historical assemblyCfg rules st [] s.history o localStore
      finalWeights 1 newCand.id 0).isNone =
      true := by decide

@[req "DUR-22"]
theorem historical_gate_ignores_unproved_conflict_after_prune :
    let a := { secondPass viewConfirmed with paths := fun _ => [] }
    let o := observed a
    let full := stateFor a
    let s := { full with live := { full.live with
      world := { full.live.world with node := { worldFor.node with cands := [newCand] } } } }
    let released := fun rule =>
      RetainedRelease.releaseWith rule ladderCfg guards ledgerCfg rules incoming s .ladder o (permitFor a)
    denominatorAt a = some 1900000 ∧
    RetainedRelease.policyDenominator .historical ladderCfg.pre.sweep
      (RetainedRelease.readFor o s.live.world.node newCand) o.backend a newCand.tx = some 900000 ∧
    releaseProjection (released .retained) = some ([⟨0, 0⟩], []) ∧
    (released .historical).any (fun (next, sent) =>
      let now := { o with stamp := { o.stamp with ledger := next.history.generation } }
      let st := assemblyState now next.live.world
      sent.map Kernel.Exp.cid == [newCand.id] &&
        (RetainedRelease.assembleWith .historical assemblyCfg rules st [] next.history now localStore
          finalWeights 1 newCand.id 0).any (fun (assembled, p) =>
            (RetainedRelease.sendWith .historical assemblyCfg rules incoming assembled next.history p now).isSome)) =
      true := by decide

def bumpTx : Tx := { secondEscape with txid := 31, outputs := [(6, 897000)], delivered := 897000 }
def bumpVariant : Variant := ⟨⟨kernelTx bumpTx, 9⟩, bumpTx, 1031, .automatic, [831]⟩
def bumpBook : Sweep.Book :=
  { value := fun i => if i == 6 then 897000 else book.value i
    outputs := fun id => if id == bumpTx.txid then [6] else book.outputs id
    delivered := fun id => if id == bumpTx.txid then 897000 else book.delivered id }
def bumpCfg : Ladder.Cfg := { ladderCfg with pre := { ladderCfg.pre with
  sweep := { ladderCfg.pre.sweep with book := bumpBook } } }

@[req "SPN-38"]
theorem resident_base_in_unscheduled_replacement_prefix :
    let v := { viewConfirmed with
      confirmed := []
      confirmedValues := [(2, 900000)]
      resident := [secondEscape.txid]
      authorized := viewConfirmed.authorized ++ [secondEscape, bumpTx] }
    let a := secondPass v
    let b := backend v
    let o := { observed a with
      backend := { b with
        mempool := [(secondEscape.txid, [2])]
        medians := [(BumpTarget.anchor v.chain.height, 20)] }
      variantAt := fun cid index =>
        if cid != newCand.id then none else
          if index == 0 then some newVariant else if index == 1 then some bumpVariant else none }
    let c := { newCand with above := [bumpVariant.rung] }
    let n := { worldFor.node with cands := [c] }
    let h := { currentHistory a with reserved := [newVariant.row newCand.id 1 0, bumpVariant.row newCand.id 1 0] }
    let s : RetainedRelease.State := { live := ⟨⟨n, []⟩, []⟩, history := h }
    let permit : Permit := ⟨o.stamp, h.reserved, none⟩
    let ancestry := fun k tx => RetainedRelease.ancestryAt bumpCfg.pre.sweep o c k tx
    let oldFilter := ([0, 1] : List Nat).filter
      (fun k => (c.ladder[k]?).any (fun rung => ancestry k rung.tx))
    let result := RetainedRelease.releaseWith .retained bumpCfg guards ledgerCfg rules incoming s .ladder o permit
    c.track.floor = 0 ∧ c.released = false ∧ s.queued = [] ∧
    PreRelease.membership o.backend (c.ladder.map (·.tx)) = [true, false] ∧
    ancestry 0 c.tx = false ∧ ancestry 1 bumpVariant.rung.tx = true ∧
    oldFilter = [1] ∧
    releaseProjection result = some ([⟨1, 2⟩], [newCand.id, newCand.id]) ∧
    (result.map fun (next, _) => (next.queued.filter (·.recipient == 2)).map
      (fun queued => (queued.rung, queued.row))) =
      some [(0, newVariant.row newCand.id 1 0), (1, bumpVariant.row newCand.id 1 0)] := by
  decide

def clawCand : Kernel.Cand := { newCand with id := 104, pair := none }
def clawVariant : Variant := { newVariant with role := .clawback }

def clawRequest (expiry : Nat) : ClawRequest :=
  {
    nonce := 17, psbt := [1], tx := secondEscape
    preimage := {
      walletId := List.replicate 32 1, version := 2, lockTime := 0,
      inputs := [⟨List.replicate 32 2, 0, 4294967293⟩], outputs := [⟨[7], 899000⟩],
      fee := 1000, expiry, policyVersion := 1 } }

def clawId (bytes : Encode.Bytes) : Nat :=
  if bytes == Encode.encode (clawRequest 1059).preimage then clawCand.id else clawCand.id + 1

def signedClaw (q : ClawRequest) (_registry : List Kernel.Cand) (cid : Nat) : ClawEvaluation :=
  .signed { clawCand with expiry := Wall.sample q.preimage.expiry }
    [clawVariant.row cid 1 0]

def ingressAt := Kernel.RegistrationCases.envAt 999 999
def latchAt := Kernel.RegistrationCases.envAt 1000 1000

def clawStart (h : History := {}) (armed : Bool := true) : RetainedRelease.State :=
  { live := ⟨{ worldFor with node := { worldFor.node with
      armed, T := Wall.sample 1000, sweepActive := false, cands := [], selected := [] } }, []⟩
    history := h }

def clawState (a : Attempt) (armed : Bool) : RetainedRelease.State :=
  let s := stateFor a
  { s with live := { s.live with world := { s.live.world with
      node := { worldFor.node with cands := clawCand :: worldFor.node.cands, armed := armed,
                                   sweepActive := armed } } }
           history := { s.history with reserved := clawVariant.row clawCand.id 1 0 :: s.history.reserved } }

def clawObservation (a : Attempt) : Observation :=
  let o := observed a
  { o with singletonRole := fun cid => if cid == clawCand.id then some .clawback else none
           ordinaryView := fun cid =>
             if cid == clawCand.id then some (a.view.chain, a.view.sequence, (stamp a).registry) else none
           variantAt := fun cid k =>
             if cid == clawCand.id && k == 0 then some clawVariant else o.variantAt cid k }

def clawPermit (a : Attempt) : Permit :=
  { permitFor a with ordinary := some ⟨(a.view.chain, a.view.sequence, (stamp a).registry), [clawVariant.row clawCand.id 1 0]⟩ }

def clawRows (s : RetainedRelease.State) (o : Observation) (p : Permit) : Option (List Kernel.Exp) :=
  (RetainedRelease.releaseWith .retained ladderCfg guards ledgerCfg rules incoming s .base o p).map
    (fun (_, sent) => sent.filter (·.cid == clawCand.id))

@[req "DUR-7"]
theorem signed_clawback_first_queues_after_lockdown :
    let q := clawRequest 1059
    let start := clawStart
    let accepted := RetainedRelease.clawback rules ledgerCfg ingressAt start (fun _ => .ok q) {} clawId (signedClaw q)
    let n := accepted.1.live.world.node
    let latched := Progress.driverStep rules latchAt n
    let locked := { accepted.1 with live := { accepted.1.live with world := { accepted.1.live.world with
      node := latched } } }
    let a := { secondPass viewConfirmed with history := locked.history }
    let o := clawObservation a
    let p := clawPermit a
    let release := fun env s => RetainedRelease.releaseWith .retained ladderCfg guards ledgerCfg rules env s .base o p
    let row := clawVariant.row clawCand.id 1 0
    (match accepted.2 with | .accepted id _ _ => id == clawCand.id | _ => false) = true ∧
    n.lockedDown = false ∧ (Progress.driverStep rules ingressAt n).lockedDown = false ∧ latched.lockedDown = true ∧
    accepted.1.queued = [] ∧
    latched.cands.head?.any (fun c => c.fireAt == some (Wall.sample 999) &&
      c.windowClose == some (Wall.sample 1039) && !c.released) = true ∧
    (RetainedRelease.clawback rules ledgerCfg latchAt locked (fun _ => .ok q) {} clawId (signedClaw q)).2 =
      .refusal .FRAUD_SUSPECTED "lockdown" ∧
    (RetainedRelease.clawback rules ledgerCfg latchAt locked (fun _ => .error .retry) {} clawId (signedClaw q)).2 =
      .refusal .FRAUD_SUSPECTED "lockdown" ∧
    (release latchAt locked).any (fun (next, sent) =>
      sent == [RetainedRelease.project row] && next.history.journal == [row] &&
      next.queued[0]?.any (fun queued => queued.deadline == Wall.sample 1039 &&
        RetainedRelease.transport rules next (Wall.sample 1001) 0 queued == some queued)) = true ∧
    (release (Kernel.RegistrationCases.envAt 1040 1040) locked).map (·.2) = some [] ∧
    (release latchAt { locked with history := bookkeepingFailed locked.history }).map (·.2) = some [] ∧
    (release latchAt { locked with live := { locked.live with world := { locked.live.world with
      node := { latched with poisoned := true } } } }).map (·.2) = some [] := by decide

@[req "STO-7"]
theorem distinct_commitments_need_distinct_authority_slots :
    let q := clawRequest 1059
    let q' := clawRequest 1060
    let cid := clawCand.id
    let cid' := cid + 1
    let start := clawStart
    let ingress := fun s (request : ClawRequest) =>
      (RetainedRelease.clawback rules ledgerCfg ingressAt s (fun _ => .ok request) {} clawId (signedClaw request)).1
    let once := ingress start q
    let twice := ingress once q'
    let a := { secondPass viewConfirmed with history := twice.history }
    let base := clawObservation a
    let o := { base with
      singletonRole := fun id => if id == cid || id == cid' then some .clawback else none
      ordinaryView := fun id => if id == cid || id == cid' then base.ordinaryView cid else none
      variantAt := fun id k => if k == 0 && (id == cid || id == cid') then some clawVariant else none }
    let row := clawVariant.row cid 1 0
    let alias := clawVariant.row cid' 1 0
    let p := { clawPermit a with ordinary := (o.ordinaryView cid).map fun view => ⟨view, [row, alias]⟩ }
    let shared := { twice with history := once.history }
    let release := fun s =>
      RetainedRelease.releaseWith .retained ladderCfg guards ledgerCfg rules latchAt s .base o p
    once.history.reserved = [row] ∧ twice.history.reserved = [row, alias] ∧
    once.history.usage = q.charge {} ∧ twice.history.usage = (q.charge {}).add (q'.charge {}) ∧
    row.message = alias.message ∧ row.signature = alias.signature ∧
    (release shared).any (fun (next, sent) =>
      sent.map (·.cid) == [cid] && next.history.journal == [row]) = true ∧
    (release twice).any (fun (next, sent) =>
      (sent.map (·.cid)).contains cid && (sent.map (·.cid)).contains cid' &&
      next.history.journal.length == 2 && next.history.journal.contains row && next.history.journal.contains alias &&
      next.history.usage == twice.history.usage &&
      (release next).any (fun (same, repeated) =>
        repeated.isEmpty && same.history.usage == next.history.usage && same.queued == next.queued) &&
      countable { next.history with
        journal := [alias]
        retired := [⟨newFamily.envelope, hotParent.txid, viewBefore.chain, a.view.chain⟩] } newFamily &&
      (next.queued.findIdx? (fun queued => queued.commitment == cid)).any (fun i =>
        next.queued[i]?.any (fun queued => queued.row == row &&
          RetainedRelease.transport rules next (Wall.sample 1001) i queued == some queued &&
          (RetainedRelease.transport rules next (Wall.sample 1001) i
            { queued with commitment := cid', row := alias }).isNone))) = true := by decide

@[req "SPN-38"]
theorem fresh_lifetime_requeues_exact_recorded_authority :
    let q := clawRequest 1150
    let row := clawVariant.row clawCand.id 1 0
    let f := family clawCand.id secondEscape
    let initial := clawStart { selected := [f.id], records := [f] } false
    let ingress := fun s env request => RetainedRelease.clawback rules ledgerCfg env s
      (fun _ => .ok request) {} (fun _ => clawCand.id) (signedClaw request)
    let first := ingress initial ingressAt q
    let release := fun s env registry checked =>
      let a := { secondPass viewConfirmed with history := s.history }
      let o := { clawObservation a with ordinaryView := fun _ => some (a.view.chain, a.view.sequence, registry) }
      let p : Permit := ⟨o.stamp, [], some ⟨(a.view.chain, a.view.sequence, checked), [row]⟩⟩
      RetainedRelease.releaseWith .retained ladderCfg guards ledgerCfg rules env s .base o p
    (release first.1 latchAt 1 1).any (fun (queued, sent) =>
      let pruneAt := Kernel.RegistrationCases.envAt 1151 1001
      let rebirthAt := Kernel.RegistrationCases.envAt 1090 1002
      let pruned := RetainedRelease.prune guards ledgerCfg rules pruneAt queued
      let second := ingress pruned rebirthAt { q with nonce := 18, psbt := [2] }
      let unreserved := { second.1 with history := { second.1.history with reserved := [] } }
      sent == [RetainedRelease.project row] &&
      (release queued latchAt 1 1).any (fun (same, repeated) =>
        repeated.isEmpty && same.history.journal == queued.history.journal && same.queued == queued.queued) &&
      pruned.live.world.node.cands.isEmpty && pruned.history == queued.history && pruned.queued == queued.queued &&
      second.1.live.world.node.cands.head?.any (fun c => c.id == clawCand.id && !c.released &&
        c.track == (⟨0, 0⟩ : Kernel.Track) && c.fireAt == some (Wall.sample 1090) &&
        c.windowClose == some (Wall.sample 1130)) &&
      (release second.1 rebirthAt 2 1).map (·.2) == some [] &&
      (release unreserved rebirthAt 2 2).map (·.2) == some [] &&
      (release second.1 rebirthAt 2 2).any (fun (next, sent) =>
        sent == [RetainedRelease.project row] && next.history.journal == [row] &&
        next.queued.take queued.queued.length == queued.queued &&
        queued.queued[0]?.any (fun old => old.row == row && old.deadline == Wall.sample 1039 &&
          (RetainedRelease.transport rules next (Wall.sample 1090) 0 old).isNone) &&
        next.queued[queued.queued.length]?.any (fun fresh => fresh.row == row && fresh.deadline == Wall.sample 1130 &&
          RetainedRelease.transport rules next (Wall.sample 1090) queued.queued.length fresh == some fresh) &&
        (release next rebirthAt 2 2).any (fun (same, repeated) =>
          repeated.isEmpty && same.history.journal == next.history.journal && same.queued == next.queued))) = true := by decide

@[req "DUR-36"]
theorem ordinary_clawback_survives_failed_sweep_snapshot :
    let a := secondPass viewConfirmed
    let o := clawObservation a
    let s := clawState a false
    let failed := { o with view := { o.view with confirmed := [], sequence := 500 } }
    let p := clawPermit a
    let expected := some [RetainedRelease.project (clawVariant.row clawCand.id 1 0)]
    o.coherent s.history = true ∧ failed.coherent s.history = false ∧
    failed.sameBackendView = false ∧ clawRows s o p = expected ∧ clawRows s failed p = expected ∧
    clawRows s failed { p with ordinary := some ⟨(a.view.chain, a.view.sequence, (stamp a).registry), [clawVariant.row newCand.id 1 0]⟩ } =
      some [] ∧
    clawRows s { failed with singletonRole := fun _ => some .refresh } p = some [] := by decide

@[req "DUR-36"]
theorem ordinary_clawback_survives_automatic_journal_advance :
    let a := secondPass viewConfirmed
    let o := clawObservation a
    let p := clawPermit a
    let idle := clawState a false
    let armed := clawState a true
    let automatic := RetainedRelease.releaseWith .retained ladderCfg guards ledgerCfg rules incoming
      armed .ladder o p
    let expected := some [RetainedRelease.project (clawVariant.row clawCand.id 1 0)]
    clawRows idle o p = expected ∧
    (automatic.any fun (next, sent) =>
      let fresh := { o with stamp := { o.stamp with ledger := next.history.generation } }
      let changed := { fresh with ordinaryView := fun _ => some (a.view.chain, a.view.sequence + 1, (stamp a).registry) }
      sent.map Kernel.Exp.cid == [newCand.id] &&
      next.history.journal == [newVariant.row newCand.id 1 0] &&
      next.history.generation == idle.history.generation + 1 &&
      fresh.coherent next.history && clawRows next fresh p == expected &&
      clawRows next changed p == some []) = true := by decide

@[req "SPN-38"]
theorem hot_and_refresh_survive_failed_automatic_snapshot :
    let refresh : Tx := { oldEscape with
      txid := 40, shape := shape [7] [9], signedInputs := [(7, 1000000)],
      outputs := [(6, 995000)], delivered := 0 }
    let hot := { Kernel.RegistrationCases.cand 201 { kernelTx hotParent with outflow := 99000 } true
      (some 100) 150 with baseSig := 10 }
    let es := { oldCand with id := 202, expiry := Wall.sample 150 }
    let refill := { Kernel.RegistrationCases.cand 203 (kernelTx refresh) false (some 100) 150 with
      quorum := true, baseSig := 11 }
    let hotVariant : Variant := ⟨⟨hot.tx, hot.baseSig⟩, hotParent, 1020, .hot, [820]⟩
    let refreshVariant : Variant := ⟨⟨refill.tx, refill.baseSig⟩, refresh, 1040, .refresh, [840]⟩
    let book : Sweep.Book := { book with
      value := fun outpoint =>
        if outpoint == 4 then 99000 else if outpoint == 6 then 995000 else if outpoint == 7 then 1000000
        else book.value outpoint
      outputs := fun id => if id == hotParent.txid then [4, 2] else if id == refresh.txid then [6] else book.outputs id }
    let cfg := { ladderCfg with pre := { ladderCfg.pre with sweep := { ladderCfg.pre.sweep with book } } }
    let base := observed { firstPass with view := { viewBefore with confirmed := [(1, 1000000), (7, 1000000)] } }
    let ordinary := (base.view.chain, base.view.sequence, 7)
    let failed := { base with
      view := { base.view with sequence := 500 }
      ordinaryView := fun cid => if cid == hot.id || cid == refill.id then some ordinary else none
      singletonRole := fun _ => some .refresh
      variantAt := fun cid _ =>
        if cid == hot.id then some hotVariant else if cid == es.id then some oldVariant else some refreshVariant }
    let hotRow := hotVariant.row hot.id 1 0
    let escapeRow := oldVariant.row es.id 1 0
    let refreshRow := refreshVariant.row refill.id 1 0
    let spend : FreshMember := ⟨(family hot.id hotParent).freshMaterial,
      [fun id => hotVariant.row id 1 0], { entries := 3, edges := 2, bytes := 10 }, fun _ => 201⟩
    let escape : FreshMember := ⟨(family es.id oldEscape).freshMaterial,
      [fun id => oldVariant.row id 1 0], { entries := 4, edges := 3, bytes := 11 }, fun _ => 202⟩
    let prepare := fun h => prepareFreshPair h spend escape [oldEscape.shape]
    let h : History := { reserved := [refreshRow] }
    let n := { worldFor.node with
      armed := false, sweepActive := false, selected := [], holdSecs := 20
      cands := [refill] }
    let atIngress := Kernel.RegistrationCases.envAt 90 0
    let p : Permit := ⟨base.stamp, [], some ⟨ordinary, [hotRow, refreshRow]⟩⟩
    let run := fun env state obs => RetainedRelease.releaseWith .retained cfg guards ledgerCfg rules env state .base obs p
    let stale := { failed with ordinaryView := fun _ => some (base.view.chain, base.view.sequence, 8) }
    let hotPrevoutFailed := { failed with ordinaryView := fun cid =>
      if cid == hot.id then none else failed.ordinaryView cid }
    let immature := { incoming with mono := Clocks.Mono.sample 19 }
    (prepare { h with usage := { records := 4096 } }).isNone = true ∧
    (prepare { h with usage := { inputs := 262144 } }).isNone = true ∧
    (prepare { h with usage := { inputs := 262143 } }).map (fun (h, _) => h.usage.inputs) = some 262144 ∧
    (prepare { h with usage := { entries := 65530 } }).isNone = true ∧
    (prepare { h with usage := { edges := 262140 } }).isNone = true ∧
    (prepare { h with usage := { bytes := historyByteCap - 20 } }).isNone = true ∧
    (prepareFreshPair h spend { escape with commitment := spend.commitment } [oldEscape.shape]).any
      (fun (h, spId, esId) => spId == hot.id && esId == hot.id &&
        h.reserved == [refreshRow, hotRow, oldVariant.row hot.id 1 0] &&
        h.usage == { records := 1, inputs := 1, entries := 7, edges := 5, bytes := 21 }) = true ∧
    (prepare h).any (fun (reserved, spId, esId) =>
      (spId, esId) == (hot.id, es.id) && reserved.reserved == [refreshRow, hotRow, escapeRow] &&
      reserved.usage == { records := 1, inputs := 1, entries := 7, edges := 5, bytes := 21 } &&
      reserved.pendingRecords.map (·.1) == [esId] &&
      (materialize reserved (family spId hotParent)).isNone &&
      (materialize reserved (family esId oldEscape)).any (fun history =>
        let registered := (Ledger.sysStep guards ledgerCfg rules atIngress ⟨⟨n, []⟩, []⟩
          (.accept 210 false es.expiry { hot with id := spId } { es with id := esId })).1
        let live := (Ledger.sysStep guards ledgerCfg rules atIngress registered (.receipt 210 1)).1
        let s : RetainedRelease.State := ⟨live, history, [], {}⟩
        let noHot := { s with history := { s.history with reserved := s.history.reserved.erase hotRow } }
        let ids := fun result : Option (RetainedRelease.State × List Kernel.Exp) =>
          result.map fun (_, sent) => sent.map (·.cid)
        !failed.coherent s.history &&
        live.world.node.cands.any (fun c => c.id == spId && c.pair == some (spId, esId) &&
          Kernel.holdMatured rules incoming live.world.node c &&
          !Kernel.holdMatured rules immature live.world.node c) &&
        (run incoming s failed).any (fun (next, sent) =>
          sent.map (·.cid) == [hot.id, refill.id] && next.history.journal == [hotRow, refreshRow] &&
          next.history.reserved.contains escapeRow && next.history.records == [family esId oldEscape]) &&
        ids (run incoming noHot failed) == some [refill.id] &&
        ids (run immature s failed) == some [refill.id] &&
        ids (run incoming s hotPrevoutFailed) == some [refill.id] &&
        (run incoming s stale).map (·.2) == some [] &&
        (run incoming { s with history := bookkeepingFailed s.history } failed).map (·.2) == some [])) = true := by decide

set_option maxRecDepth 4096 in
open BtcPolicy.Exhibits.Ingress (ctx0 req0 sp0 es0 lcfg) in
/-- Gate 20a supplies the two ids before the same request enters the checked verdict. The
registration hold models staging and the ledger. Fault members and propagation are in SPN-5. -/
@[req "SPN-5"]
theorem equal_commitments_reach_class_or_velocity_gate :
    let cfg : Lifetime.Cfg := ⟨Lifetime.current, Ledger.current, lcfg, Kernel.current, ctx0⟩
    let env := Kernel.RegistrationCases.envAt 51 6
    let duplicateEscape := { req0 with spend := req0.escape }
    let duplicateHot := { req0 with escape := req0.spend, expiry := 201 }
    let member := fun (q : Ingress.Request) (m : Ingress.Member) =>
      let inputs := (Ingress.tx ctx0 m).inputs
      let exactShape : Shape := ⟨m.version, m.lockTime, m.psbt.txInputs.map (·.sequence),
        inputs, m.psbt.txOutputs.map (fun o => Ingress.code o.script)⟩
      let tx : Tx := ⟨(Ingress.tx ctx0 m).id, exactShape,
        inputs.zip (m.psbt.inputMaps.map (fun o => o.map (·.amount) |>.getD 0)), [], 0⟩
      (⟨⟨tx.signedInputs, [tx]⟩, [], {}, fun _ =>
        ctx0.commitId (Encode.encode (Ingress.commitment ctx0 q m))⟩ : FreshMember)
    let prepare := fun q => prepareFreshPair {} (member q q.spend) (member q q.escape) []
    let empty : Ledger.Sys := ⟨Kernel.RegistrationCases.w0, []⟩
    let charged := (Ledger.sysStep Ledger.current lcfg Kernel.current Kernel.RegistrationCases.env0
      empty (.accept 10 false (Wall.sample 200) sp0 es0)).1
    let run := fun sys q => (Lifetime.hold cfg ⟨sys, [1], []⟩ 1 env 11 false (Wall.sample q.expiry) q).sys
    Evaluate.evaluate ctx0.cfg duplicateEscape.spend.psbt = none ∧
    Ingress.classOf ctx0 duplicateEscape.spend = some .escape ∧
    (prepare duplicateEscape).any (fun (_, sp, es) =>
      sp == es && es == es0.id &&
      Lifetime.verdict cfg env empty.led 11 false (Wall.sample 200) duplicateEscape ==
        .refused .PSBT_INCONSISTENT && run empty duplicateEscape == empty) = true ∧
    Ledger.liveSum charged.led = 55 ∧
    Evaluate.evaluate ctx0.cfg duplicateHot.spend.psbt = none ∧
    Ingress.classOf ctx0 duplicateHot.spend = some .hot ∧
    (prepare duplicateHot).any (fun (_, sp, es) =>
      sp == es && sp != sp0.id &&
      Lifetime.verdict cfg env charged.led 11 false (Wall.sample 201) duplicateHot ==
        .staged .HOT_VELOCITY_EXCEEDED (sp, es) &&
      (run charged duplicateHot).world.node.carriers.any (fun k =>
        k.cid == 11 && k.pair == some (sp, es) && !k.accepted) &&
      (run charged duplicateHot).led == charged.led &&
      (run charged duplicateHot).world.node.cands == charged.world.node.cands) = true := by
  decide +kernel

@[req "DUR-10"]
theorem release_freezes_checked_cohort :
    let a := secondPass viewConfirmed
    ((actualRelease a (permitFor a)).map fun x => x.1.history.cohort) = some (some [101, 102]) := by decide

def changedStamps (s : ViewStamp) : List ViewStamp :=
  [{ s with tip := ⟨s.tip.height, s.tip.hash + 1⟩ }, { s with sequence := s.sequence + 1 },
   { s with registry := s.registry + 1 }, { s with selection := s.selection + 1 },
   { s with lineage := s.lineage + 1 }, { s with ledger := s.ledger + 1 }]

@[req "DUR-29"]
theorem batch_refuses_changed_stamps :
    let a := secondPass viewConfirmed
    let permit := permitFor a
    let o := observed a
    (changedStamps o.stamp).all (fun old =>
      releaseProjection (actualRelease a { permit with stamp := old }) ==
        some ([⟨0, 0⟩, ⟨0, 0⟩], [])) = true ∧
    releaseProjection (actualRelease a permit) = some ([⟨0, 0⟩, ⟨0, 1⟩], [newCand.id]) := by decide

@[req "DUR-29"]
theorem same_txid_other_variant_cannot_authorize :
    let a := secondPass viewConfirmed
    let permit := permitFor a
    let row := newVariant.row newCand.id 1 0
    let swapped := { row with message := { row.message with variant := 1111 } }
    let wrongValue := { row with message := { row.message with values := [(2, 1)] } }
    let provesNoRelease := fun p => releaseProjection (actualRelease a { permit with rows := [p] }) =
      some ([⟨0, 0⟩, ⟨0, 0⟩], [])
    provesNoRelease swapped ∧ provesNoRelease wrongValue ∧ provesNoRelease (newVariant.row newCand.id 2 0) := by decide

@[req "DUR-29"]
theorem send_checks_the_assembled_variant_and_current_view :
    let a := secondPass viewConfirmed
    let o := observed a
    let s := stateFor a
    let st := assemblyState o s.live.world
    let recorded := { s.history with journal := [newVariant.row newCand.id 1 0] }
    let otherAlias := { recorded with journal := [newVariant.row (newCand.id + 1) 1 0] }
    let assemble := fun history store =>
      RetainedRelease.assembleWith .retained assemblyCfg rules st [] history o store finalWeights 1 newCand.id 0
    let send := RetainedRelease.sendWith .retained assemblyCfg rules incoming
    let assembled := assemble recorded localStore
    let altered := { localWitness with message := { localWitness.message with variant := 1111 } }
    let only := fun row => (witnessStore newCand.id).retain 0 row
    (assemble s.history localStore).isNone = true ∧
    (assemble otherAlias localStore).isNone = true ∧
    (assemble recorded (only altered)).isNone = true ∧
    (assemble recorded (only { localWitness with signature := 831 })).isNone = true ∧
    (assembled.any fun (next, p) =>
      !(send next s.history p o).isSome &&
      !(send next otherAlias p o).isSome &&
      (send next recorded p o).any
        (fun sent => sent.broadcasts.head?.any (fun actual => actual.witnesses == [newVariant.row newCand.id 1 0])) &&
      (changedStamps o.stamp).all (fun changed =>
        (send next recorded p { o with stamp := changed }).isNone) &&
      (send next recorded p
        { o with variantAt := fun _ _ => some { newVariant with variant := 1111 } }).isNone) = true := by decide

@[req "DUR-29"]
theorem remote_only_witnesses_can_finalize_and_send :
    let a := secondPass viewConfirmed
    let o := observed a
    let ss := stateFor a
    let s := assemblyState o { worldFor with node := { worldFor.node with t := 2 } }
    let two := newVariant.row newCand.id 2 0 832
    let three := newVariant.row newCand.id 3 0 833
    let x := RetainedRelease.project two
    let y := RetainedRelease.project three
    let otherTwo := { two with signature := 834 }
    let sw := s.projected.sw
    let pending := { sw with fed := { sw.fed with parts := [x, y] } }
    let sx := Sweep.Step.fed (.deliverPartial 1 incoming x)
    let sy := Sweep.Step.fed (.deliverPartial 1 incoming y)
    let between := Sweep.apply rules pending sx
    let beforeDuplicate := Sweep.apply rules between sy
    let sw := Sweep.apply rules beforeDuplicate sx
    let st := { s with projected := { s.projected with sw } }
    let trace := [(beforeDuplicate, sx), (between, sy), (pending, sx)]
    let store := retainRung localStore 0 [two, three, otherTwo]
    ss.history.journal = [] ∧
    RetainedRelease.project otherTwo = x ∧
    RetainedRelease.eligiblePossession ss.history store 1 newCand.id 0 newVariant
        (RungAssembly.heldAt sw trace 1) = [two, three] ∧
    (RetainedRelease.assembleWith .retained assemblyCfg rules st trace ss.history o store
        finalWeights 1 newCand.id 0).any (fun (assembled, p) =>
      p.witnesses == [two, three] &&
      (RetainedRelease.sendWith .retained assemblyCfg rules incoming assembled ss.history p o).isSome) = true := by decide

/-- The same projected peer signature can be held again under the same commitment.
Only bytes retained in the current birth can supply its exact row. -/
@[req "NCH-25"]
theorem rebirth_requires_its_own_witness_bytes :
    let cid := newCand.id
    let first := newVariant.row cid 2 0 832
    let fresh := { first with signature := 833 }
    let held := RetainedRelease.projectPossession [first]
    let old := (witnessStore cid).retain 0 first
    let evicted := { old with currentLifetime := fun _ => none }
    let reborn := { evicted with currentLifetime := fun id => if id == cid then some 2 else none }
    let eligible := fun store => RetainedRelease.eligiblePossession {} store 1 cid 0 newVariant held
    RetainedRelease.projectPossession [fresh] = held ∧ eligible old = [first] ∧
      eligible evicted = [] ∧ eligible reborn = [] ∧ eligible (reborn.retain 0 fresh) = [fresh] := by decide

private def finalizationBase : Variant :=
  let tx : Tx := ⟨51, shape [51, 52] [7], [(51, 60000), (52, 40000)], [(53, 98800)], 98800⟩
  ⟨⟨kernelTx tx, 8⟩, tx, 1051, .automatic, [810, 811]⟩

private def finalizationBump : Variant :=
  let tx := { finalizationBase.tx with txid := 52, outputs := [(54, 95200)], delivered := 95200 }
  ⟨⟨kernelTx tx, 9⟩, tx, 1052, .automatic, [820, 821]⟩

private def finalizationFamily : Family :=
  { family 103 finalizationBase.tx with variants := [finalizationBase.tx, finalizationBump.tx] }

private def finalizationCreator (outpoint : Nat) : Nat :=
  if outpoint == 53 then 51 else if outpoint == 54 then 52 else 1

private def finalizationWeights (_ : Variant) (_ : List Partial) : List Nat := [476, 476]

private def finalizationCfg : RungAssembly.Cfg :=
  let value := fun i => ([(51, 60000), (52, 40000), (53, 98800), (54, 95200)].lookup i).getD 0
  let bk : Sweep.Book := {
    value, outputs := fun id => if id == 51 then [53] else if id == 52 then [54] else [],
    delivered := fun id => if id == 51 then 98800 else if id == 52 then 95200 else 0 }
  let sweep := { ladderCfg.pre.sweep with book := bk, creator := finalizationCreator }
  ⟨{ ladderCfg with pre := ⟨sweep, fun _ => 135, 2⟩, quota := 4 },
    fun _ => finalizationWeights finalizationBase [], fun _ txs => txs.map (fun _ => .allowed)⟩

private def finalizationAt (wall : Nat) := Kernel.RegistrationCases.envAt wall wall
private def finalizationLedgerCfg : Ledger.Config := { ledgerCfg with window := 200 }
private def registrationWall := 970

private def finalizationObservation (h : History) : Observation :=
  let view : View := { viewBefore with
    confirmed := finalizationFamily.claims, authorized := [], creator := finalizationCreator }
  let a : Attempt := ⟨view, h, finalizationFamily, fun _ => []⟩
  let o := observed a
  { o with
    backend := { o.backend with medians := [(BumpTarget.anchor view.chain.height, 10)] }
    variantAt := fun cid index =>
      if cid == finalizationFamily.id then [finalizationBase, finalizationBump][index]? else none }

/-- Start from empty history and an unarmed node. This boundary takes the authenticated
transaction shapes and ingress signatures as given, like the checked release path. -/
private def finalizationStart (signer other : Nat) : Option RetainedRelease.State := do
  let f := finalizationFamily
  let hotTx := { finalizationBase.tx with
    txid := 59, shape := shape [51, 52] [8, 9], outputs := [(56, 1000), (57, 98800)], delivered := 0 }
  let hold := 35
  let fire := registrationWall + hold
  let sp := Kernel.RegistrationCases.cand 107 { kernelTx hotTx with outflow := 1000 } true (some fire) 1059
  let es := { Kernel.RegistrationCases.cand f.id finalizationBase.rung.tx false none 1059 with
    baseSig := finalizationBase.rung.userSig, above := [finalizationBump.rung] }
  let hot : Variant := ⟨⟨sp.tx, sp.baseSig⟩, hotTx, 1059, .hot, [830, 831]⟩
  let rows := fun v : Variant => [0, 1].map (fun k id => v.row id signer k)
  let spend : FreshMember := ⟨(family sp.id hotTx).freshMaterial, rows hot, {}, fun _ => sp.id⟩
  let escape : FreshMember := ⟨f.freshMaterial, rows finalizationBase ++ rows finalizationBump, {}, fun _ => f.id⟩
  let (reserved, spId, esId) ← prepareFreshPair {} spend escape [f.envelope]
  let history ← materialize reserved f
  let node := { Kernel.RegistrationCases.A with id := signer, t := 2, holdSecs := hold }
  let env := finalizationAt registrationWall
  let nonceLog : Progress.NonceLog := { maxAge := 200 }
  let deliveryHorizon := 60
  -- The timing and threshold constraints in MAN-9 that this schedule uses.
  let manifestOk := hold < nonceLog.maxAge && hold + node.combineSlack ≤ nonceLog.maxAge &&
    finalizationLedgerCfg.window ≥ nonceLog.maxAge && node.combineSlack ≥ 20 &&
    node.epsilon ≤ nonceLog.maxAge && node.duressDelay ≤ nonceLog.maxAge &&
    0 < deliveryHorizon && deliveryHorizon < nonceLog.maxAge &&
    node.t ≥ 2 && finalizationCfg.lc.pre.sweep.keys.length == 2 * node.t - 1
  let accepted := nonceLog.accept registrationWall registrationWall 16 1059 true
  if !manifestOk || registrationWall + deliveryHorizon > 1059 ||
      !accepted.entries.any (·.nonce == 16) || !Kernel.expiryAdmits rules node sp es then none else do
    let step := fun s e => (Ledger.sysStep guards finalizationLedgerCfg rules env s e).1
    let born := step ⟨⟨node, []⟩, []⟩ (.accept 16 true sp.expiry { sp with id := spId } { es with id := esId })
    if !Kernel.commits env born.world.node 16 other then none else do
      let opened := step born (.receipt 16 other)
      let locked := Progress.driverStep rules (finalizationAt 1000) opened.world.node
      some { live := { opened with world := { opened.world with node := locked } },
             history := RetainedRelease.observeSelection history locked }

private def finalizationRelease (s : RetainedRelease.State) (wall : Nat) :=
  let o := finalizationObservation s.history
  RetainedRelease.releaseStep finalizationCfg.lc guards finalizationLedgerCfg rules (finalizationAt wall) s .ladder o
    ⟨o.stamp, s.history.reserved, none⟩

/-- A higher fee target leaves the base pass free to queue its admitted rung 0. The
ladder pass then applies the higher latch without revisiting the queued base. -/
@[req "SPN-38"]
theorem base_pass_keeps_admitted_prefix_under_higher_pressure :
    ((do
      let started ← finalizationStart 1 2
      let node := started.live.world.node
      let cid := finalizationFamily.id
      let candidate ← RungAssembly.escapeAt node cid
      let cfg := finalizationCfg.lc
      let now := finalizationAt 1038
      let o := finalizationObservation started.history
      let l ← RetainedRelease.checkLadder .retained cfg.pre o started.history node candidate
      let (base, released) ← RetainedRelease.releaseStep cfg guards finalizationLedgerCfg rules now started
        .base o ⟨o.stamp, started.history.reserved, none⟩
      let afterBase ← RungAssembly.escapeAt base.live.world.node cid
      let (higher, bumped) ← finalizationRelease base 1039
      let afterLadder ← RungAssembly.escapeAt higher.live.world.node cid
      let baseRows := [0, 1].map (finalizationBase.row cid 1 ·)
      let topRows := [0, 1].map (finalizationBump.row cid 1 ·)
      some (candidate.track == ⟨0, 0⟩ && !candidate.released &&
        Kernel.due rules now node candidate && Kernel.releaseAuthorized rules node candidate &&
        Cursor.affordableRungs cfg.quota 2 == 1 &&
        RetainedRelease.choose cfg o node candidate l == some (⟨1, 1⟩, [0]) &&
        afterBase.track == ⟨0, 1⟩ && afterBase.released &&
        released == baseRows.map RetainedRelease.project && base.history.journal == baseRows &&
        (base.queued.filter (·.recipient == 2)).map (fun q => (q.rung, q.row)) == baseRows.map (0, ·) &&
        afterLadder.track == ⟨1, 2⟩ && afterLadder.released && bumped == topRows.map RetainedRelease.project &&
        higher.history.journal == topRows ++ baseRows)) : Option Bool) = some true := by decide

/-- Check the actual envelope schedule at A. Each entry supplies an authenticated sender and
arrival sample. Each endpoint uses its own nonce and the arrival sample as its timestamp. -/
private def wireSchedule (arrivals : List (Nat × Nat)) : Bool :=
  (arrivals.zipIdx.foldlM (m := Option) (fun (g, charged) ((sender, wall), nonce) =>
    let live := charged.filter fun (peer, atWall) => peer == sender && wall < atWall + 60
    let (next, result) := Progress.ingress g wall sender nonce wall
    if live.length < finalizationCfg.lc.quota && result == .accepted then
      some (next, (sender, wall) :: charged) else none)
    (({} : Progress.Guard), ([] : List (Nat × Nat)))).isSome

private def dispatchToA (s : RetainedRelease.State) (wall : Nat) : Option (List RetainedRelease.QueuedPartial) :=
  (s.queued.zipIdx.filter fun (q, _) => q.recipient == 1).mapM fun (q, k) =>
    RetainedRelease.transport rules s (Wall.sample wall) k q

private def finalizationCase (rule : RetainedRelease.FinalizationRank) : Option Bool := do
  let a ← finalizationStart 1 2
  let b ← finalizationStart 2 1
  let c ← finalizationStart 3 1
  let (a, fromA) ← finalizationRelease a 1038
  let (b, baseB) ← finalizationRelease b 1036
  let (b, bumpB) ← finalizationRelease b 1037
  let (c, baseC) ← finalizationRelease c 1037
  let (c, bumpC) ← finalizationRelease c 1038
  let sentToAFromB ← dispatchToA b 1039
  let sentToAFromC ← dispatchToA c 1039
  let cfg := finalizationCfg
  let cid := finalizationFamily.id
  let o := finalizationObservation a.history
  let world := a.live.world
  let sw := { (assemblyState o world).projected.sw with
    fed := ⟨(fun i => if i == 1 then world else if i == 2 then b.live.world else c.live.world), [],
      fromA ++ baseB ++ bumpB ++ baseC ++ bumpC, []⟩ }
  let now := finalizationAt 1039
  let deliver := fun x => Sweep.Step.fed (.deliverPartial 1 now x)
  let orders := (baseB ++ bumpB).map deliver
  let (trace, received) := Sweep.record rules [] sw orders
  let st := RetainedRelease.beginPass { projected := { sw } } 1 received
  let (laterA, bumpA) ← finalizationRelease { a with live := { a.live with world := received.fed.worlds 1 } } 1039
  let laterView := finalizationObservation laterA.history
  let laterSw := { received with
    fed := { received.fed with worlds := fun i => if i == 1 then laterA.live.world else received.fed.worlds i }
    obs := fun i => if i == 1 then some laterView.backend else received.obs i }
  let laterState := RetainedRelease.beginPass st 1 laterSw
  let (afterFire, fromFire) ← RetainedRelease.releaseStep cfg.lc guards finalizationLedgerCfg rules now laterA
    .base laterView ⟨laterView.stamp, laterA.history.reserved, none⟩
  let afterFireSw := { laterSw with fed := { laterSw.fed with
    worlds := fun i => if i == 1 then afterFire.live.world else laterSw.fed.worlds i } }
  let second := (baseC ++ bumpC).map deliver
  let (fullTrace, full) := Sweep.record rules trace received second
  let fullState := { st with projected := { st.projected with sw := full } }
  let n := (received.fed.worlds 1).node
  let e ← RungAssembly.escapeAt n cid
  let l ← RetainedRelease.checkLadder .retained cfg.lc.pre o a.history n e
  let held := RungAssembly.heldAt received trace 1
  let rows := fun (v : Variant) signer => [0, 1].map (v.row cid signer ·)
  let localBump := rows finalizationBump 1
  let ingressStore := retainRung (retainRung (witnessStore cid) 0 (rows finalizationBase 1)) 1 localBump
  let retainPeer := fun (s : WitnessStore) (q : RetainedRelease.QueuedPartial) => s.retain q.rung q.row
  let store := sentToAFromB.foldl retainPeer ingressStore
  let assemble := fun rank cfg st trace h store k =>
    RetainedRelease.assembleWithRank rank .retained cfg rules st trace h o store finalizationWeights 1 cid k
  let exactBase := [0, 1].flatMap fun k => [finalizationBase.row cid 1 k, finalizationBase.row cid 2 k]
  let exactTop := [0, 1].flatMap fun k => [finalizationBump.row cid 2 k, finalizationBump.row cid 3 k]
  let exactLocalTop := [0, 1].flatMap fun k => [finalizationBump.row cid 1 k, finalizationBump.row cid 2 k]
  let wrongBinding := localBump.map fun row => { row with message := { row.message with userSig := 10 } }
  let wrongHistory := { a.history with journal := a.history.journal ++ wrongBinding }
  let rank := fun rule history => RetainedRelease.projectedRank rule cfg n e history held store l
  let fullStore := sentToAFromC.foldl retainPeer store
  let rejectTop : RungAssembly.Cfg := { cfg with
    test := fun _ txs => txs.map fun txid => if txid == finalizationBump.tx.txid then .rejected 1 else .allowed }
  let permitsSend := fun st p => (RetainedRelease.send cfg rules now st a.history p o).isSome
  let partialArrivals := (baseB ++ bumpB ++ baseC ++ bumpC).map fun x => (x.signer, 1039)
  some (wireSchedule ((2, registrationWall) :: partialArrivals) &&
    wireSchedule [(1, registrationWall)] &&
    sentToAFromB.map (RetainedRelease.project ∘ (·.row)) == baseB ++ bumpB &&
    sentToAFromC.map (RetainedRelease.project ∘ (·.row)) == baseC ++ bumpC &&
    Sweep.legal cfg.lc.pre.sweep rules [1, 2, 3] [] sw orders &&
    Sweep.legal cfg.lc.pre.sweep rules [1, 2, 3] trace received second &&
    n.armed && n.lockedDown && n.T == Wall.sample 1000 && e.windowClose == some (Wall.sample 1040) &&
    n.cands.any (fun c => c.hot && c.fireAt == some (Wall.sample 1005)) &&
    e.track == ⟨1, 1⟩ && Cursor.affordableRungs cfg.lc.quota 2 == 1 &&
    fromA == ([0, 1].map (finalizationBase.row cid 1 ·)).map RetainedRelease.project &&
    baseB == ([0, 1].map (finalizationBase.row cid 2 ·)).map RetainedRelease.project &&
    bumpB == ([0, 1].map (finalizationBump.row cid 2 ·)).map RetainedRelease.project &&
    baseC == (rows finalizationBase 3).map RetainedRelease.project &&
    bumpC == (rows finalizationBump 3).map RetainedRelease.project &&
    a.history.journal == [finalizationBase.row cid 1 0, finalizationBase.row cid 1 1] &&
    RungAssembly.finalAt cfg received trace 1 e == some 1 && rank .held a.history == some 1 &&
    (assemble .held cfg st trace a.history store 0).isNone &&
    (assemble .held cfg st trace a.history store 1).isNone &&
    rank rule a.history == some 0 && rank rule wrongHistory == some 0 &&
    (assemble rule cfg st trace a.history store 0).any (fun (assembled, p) =>
      p.witnesses == exactBase && assembled.projected.assembled == [(1, cid, finalizationBase.tx.txid)] &&
      (assembled.projected.sw.fed.worlds 1).node.cands == n.cands && permitsSend assembled p) &&
    bumpA == localBump.map RetainedRelease.project &&
    (RetainedRelease.assembleWithRank rule .retained cfg rules laterState trace laterA.history laterView
        store finalizationWeights 1 cid 1).any (fun (assembled, p) =>
      let nextPass := RetainedRelease.beginPass assembled 1 afterFireSw
      p.witnesses == exactLocalTop &&
      (RetainedRelease.send cfg rules now assembled laterA.history p laterView).isSome &&
      fromFire.isEmpty && afterFire.live == laterA.live && afterFire.history == laterA.history &&
      (finalizationObservation afterFire.history).stamp == laterView.stamp &&
      RungAssembly.sendOk rules now nextPass.projected 1 cid 1 &&
      (RetainedRelease.send cfg rules now nextPass afterFire.history p laterView).isNone) &&
    (assemble rule cfg fullState fullTrace a.history fullStore 1).any (fun (assembled, p) =>
      p.witnesses == exactTop && permitsSend assembled p) &&
    (assemble rule rejectTop st trace a.history store 0).isSome &&
    (assemble rule rejectTop fullState fullTrace a.history fullStore 1).isNone &&
    (assemble rule rejectTop fullState fullTrace a.history fullStore 0).isNone)

set_option maxRecDepth 4096 in
/-- A releases only its base before ordered peer deliveries. Its ingress bump rows are
held, and an exact local bump row is still absent from its journal. The shared walk
selects base until there is an exact all-remote bump quorum. A later package refusal
of that eligible bump ends the pass. -/
@[req "DUR-28"]
theorem journal_eligible_quorum_drives_rank :
    finalizationCase RetainedRelease.currentFinalizationRank = some true := by
  decide

@[req "DUR-29"]
theorem first_and_retry_transport_use_exact_queued_dispatch :
    let a := secondPass viewConfirmed
    let v := { a.view with
      sequence := a.view.sequence + 1
      confirmed := a.view.confirmed ++ [(9, 100000)] }
    let changed := secondPass v
    let released := actualRelease a (permitFor a)
    releaseProjection (actualRelease changed (permitFor changed)) =
      some ([⟨0, 0⟩, ⟨0, 0⟩], []) ∧
    (released.any fun (s, _) => s.queued[0]?.any fun q =>
      let n := s.live.world.node
      let lock := fun poisoned => { s with live := { s.live with world := { s.live.world with
        node := { n with lockedDown := true, poisoned := poisoned } } } }
      let send := RetainedRelease.transport rules
      let now := Wall.sample 120
      q.recipient == 2 && q.commitment == newCand.id && q.rung == 0 &&
      send s now 0 q == some q && send (lock false) (Wall.sample 121) 0 q == some q &&
      (send s now 0 { q with recipient := 3 }).isNone &&
      (send s now 0 { q with commitment := q.commitment + 1 }).isNone &&
      (send s now 0 { q with deadline := q.deadline.plus 1 }).isNone &&
      (send s now 0 { q with row := { q.row with signature := q.row.signature + 1 } }).isNone &&
      (send { s with history := { s.history with journal := [] } } now 0 q).isNone &&
      (send { s with history := bookkeepingFailed s.history } now 0 q).isNone &&
      (send (lock true) now 0 q).isNone && (send s (q.deadline.plus 1) 0 q).isNone) = true := by decide

@[req "DUR-29"]
theorem peer_receipt_only_extends_world_authority :
    let a := secondPass viewConfirmed
    let s := stateFor a
    let x := RetainedRelease.project (newVariant.row newCand.id 2 0)
    let after := RetainedRelease.receivePeer guards ledgerCfg incoming s x
    after.history.journal = s.history.journal ∧ after.live.world.exposure.any (·.signer == 2) = true := by decide

@[req "STO-7"]
theorem zero_supplied_cost_cannot_create_record_at_capacity :
    let f := fun i => { oldFamily with id := i }
    let h : History := { records := (List.range 4096).map f, usage := { records := 4096 } }
    prepareFresh h oldFamily.freshMaterial [] [] {} (fun _ => 5000) = none ∧
    (materialize h (f 0)).map History.usage = some h.usage := by
  dsimp only
  have existing : ({ oldFamily with id := 0 } : Family) ∈
      (List.range 4096).map (fun i => { oldFamily with id := i }) :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩
  constructor
  · decide
  · simp [materialize, existing]

@[req "STO-7"]
theorem materialization_consumes_only_its_admitted_slot :
    let h : History := { usage := { records := 4095 } }
    let prepared := prepareFresh h oldFamily.freshMaterial
      [fun cid => oldVariant.row cid 1 0] [] {} (fun _ => oldFamily.id)
    prepared.any (fun (reserved, _) =>
      reserved.usage.records == 4096 && (materialize reserved { oldFamily with id := 999 }).isNone &&
      reserved.reserved == [oldVariant.row oldFamily.id 1 0] &&
      (materialize reserved oldFamily).any fun next =>
        next.records == [oldFamily] && next.pendingRecords.isEmpty && next.usage == reserved.usage &&
        (materialize next oldFamily).map History.usage == some reserved.usage) = true := by decide

@[req "SPN-23"]
theorem cached_spend_refusal_binds_incoming_escape :
    let context : CommitmentContext := ⟨List.replicate 32 1, 200, 1⟩
    let first : ReplayKey := ⟨context, [1]⟩
    let second : ReplayKey := ⟨context, [2]⟩
    let spend : ReplayKey := ⟨context, [8]⟩
    let old : RetainedRelease.CachedSpendRefusal := ⟨8, spend, some (first, 9), 42⟩
    let room : History := {
      records := [oldFamily]
      pendingRecords := [(newFamily.id, newFamily.recordCharge)]
      usage := { records := 4096, bytes := historyByteCap - 1 } }
    let bound := RetainedRelease.bindCachedRefusal room old second 0 (fun _ => 13)
    let h : History := { bound.1 with usage := { bound.1.usage with bytes := historyByteCap } }
    let prior := { h with refusalBindings := [⟨8, spend, second, 13⟩] }
    bound = (room, .refused (8, 13) 42) ∧
    RetainedRelease.bindCachedRefusal bound.1 old second 0 (fun _ => 13) = bound ∧
    RetainedRelease.bindCachedRefusal prior old second 0 (fun _ => 99) =
      (prior, .refused (8, 13) 42) ∧
    (RetainedRelease.bindCachedRefusal prior old { second with context := { context with expiry := 201 } }
      0 (fun _ => 99)).2 = .capacity (some (8, 99)) ∧
    (RetainedRelease.bindCachedRefusal prior { old with key := { spend with psbt := [9] } }
      second 0 (fun _ => 99)).2 = .capacity (some (8, 99)) ∧
    (RetainedRelease.bindCachedRefusal prior old { second with psbt := [3] } 0 (fun _ => 99)).2 =
      .capacity (some (8, 99)) ∧
    (RetainedRelease.bindCachedRefusal h old first 0 (fun _ => 13)).2 = .refused (8, 9) 42 ∧
    (RetainedRelease.bindCachedRefusal room { old with escapeBinding := none } first 0 (fun _ => 13)).2 =
      .refused (8, 13) 42 ∧
    RetainedRelease.bindCachedRefusal h old second 0 (fun _ => 13) =
      (h, .capacity (some (8, 13))) ∧
    (RetainedRelease.bindCachedRefusal h { old with escapeBinding := none } first 0 (fun _ => 13)).2 =
      .capacity (some (8, 13)) := by decide

section SpendCapacity
open Kernel.RegistrationCases (A c1 e1 envAt)
open RetainedRelease (AcceptedSpend SpendKey spendAdmission receipt)

/-- Fix the independent inheritance and retirement premises. The tested holder decisions
enter unarmed, where the prior-arm clamp leaves the computed deadline unchanged. -/
private def capacityRules : Kernel.Rules :=
  { Kernel.current with
    retire := .byMono
    inheritance := .inherit
    ingressTime := .duressOnly
    clampOn := .never }

private def capacityCfg : Lifetime.Cfg :=
  ⟨Lifetime.current, guards, ledgerCfg, capacityRules, BtcPolicy.Exhibits.Ingress.ctx0⟩

private def capacitySpend := { c1 with fireAt := some (Wall.sample 160) }

private def capacityMember (f : Family) (id : Nat) : FreshMember :=
  ⟨f.freshMaterial, [], {}, fun _ => id⟩

private def capacityKey : SpendKey :=
  let context : CommitmentContext := ⟨List.replicate 32 1, 200, 1⟩
  ⟨⟨context, [1]⟩, ⟨context, [2]⟩, []⟩

private def fullSpendHistory : History :=
  { usage := { records := 4096, bytes := historyByteCap }
    records := [oldFamily]
    reserved := [oldVariant.row oldCand.id 1 0]
    reservedIds := [e1.id] }

private def capacityStart : Lifetime.St :=
  let cfg := capacityCfg
  let st : Lifetime.St := { sys := ⟨⟨{ A with duressDelay := 30 }, []⟩, []⟩ }
  let accepted := Lifetime.step cfg st
    (.kernel (envAt 50 5) (.accept 10 false e1.expiry capacitySpend e1))
  Lifetime.step cfg accepted (.claim 11)

private def capacityAttempt (h : History) (key : SpendKey) (accepted : List AcceptedSpend) :=
  spendAdmission h key accepted []
    (capacityMember oldFamily capacitySpend.id) (capacityMember newFamily e1.id) [] 0

private def firstAccepted : AcceptedSpend :=
  ⟨capacityKey, (capacitySpend.id, e1.id),
    .accepted capacitySpend.id (envAt 50 5).eff capacitySpend.fireAt⟩

private def capacityExit (a : RetainedRelease.SpendAdmission) (d : Bool) :=
  a.stageCapacity capacityCfg (envAt 60 15) capacityStart 11 11 d e1.expiry

@[req "SPN-24"]
theorem fresh_spend_early_refusal_releases_and_skips_cache :
    let h := { fullSpendHistory with usage := {} }
    let (before, a) := capacityAttempt h capacityKey []
    before = h ∧ a.finishRefusal before capacityKey false true 42 = some (h, none) := by decide

@[req "SPN-24"]
theorem fresh_spend_later_refusal_commits_independently_of_replay :
    let h := { fullSpendHistory with usage := {} }
    let (before, a) := capacityAttempt h capacityKey []
    (match a with
    | .fresh (sp, es) paid _ =>
      paid.usage.bytes > h.usage.bytes && paid.reservedSelection == [es] &&
      (a.finishRefusal before capacityKey true false 42).any (fun (after, cached) =>
        after == paid && cached.isNone) &&
      (a.finishRefusal before capacityKey true true 42).any (fun (after, cached) =>
        after == paid && cached.any (fun hit => hit.spend == sp && hit.key == capacityKey.spend &&
          hit.escapeBinding == some (capacityKey.escape, es) && hit.response == 42))
    | _ => false) = true := by decide

/-- At a timely holder decision under either PIN, release the provisional slot while
preserving earlier slots, pair binding, arm/freeze and any existing selection. -/
@[req "DUR-10"]
theorem backend_refusal_releases_selection_slot :
    let h := { fullSpendHistory with usage := {} }
    let backend : Silence.Resp := .refused .UNKNOWN_INPUT
    let run := fun (prior : History) (entry : Bool) (d : Bool) =>
      let (before, a) := capacityAttempt prior capacityKey []
      (a.stageBackend before capacityCfg (envAt 60 15) capacityStart 11 11 d e1.expiry backend).any
        fun (after, st, answer) =>
          let n := st.sys.world.node
          let live := { st.sys with world := { st.sys.world with node := { n with
            selected := if entry then [(e1.id, false)] else [] } } }
          let decided := receipt guards ledgerCfg capacityRules (envAt 61 16) { live, history := after } 11 1
          let final := decided.live.world.node
          let selects := entry || prior.reservedSelection.contains e1.id
          answer == backend && after == prior && st.inFlight.isEmpty &&
          n.cands == capacityStart.sys.world.node.cands &&
          n.carriers.any (fun k => k.cid == 11 && k.duress == d && !k.accepted && !k.mayOpen &&
            k.pair == some (capacitySpend.id, e1.id)) &&
          final.tombstones.any (fun k => k.cid == 11 && k.pair == some (capacitySpend.id, e1.id)) &&
          final.armed == d && final.sweepActive == d &&
          final.cands.all (fun c => !c.quorum && c.frozen == (d && c.hot)) &&
          final.selected == (if selects then [(e1.id, d)] else []) &&
          (!selects || final.cands.any (fun c => c.id == e1.id && c.windowClose.isSome)) &&
          decided.history.usage == prior.usage && decided.live.world.exposure == st.sys.world.exposure
    [false, true].all (fun d => run h false d && run h true d &&
      (prepareBinding h 1 (fun _ => e1.id)).any fun (paid, _) => run paid false d) = true := by decide

/-- A fresh bytes miss with the same canonical ids consumes its own nonce in the kernel
projection, ends the marker and leaves previous retained and live authority in place. -/
@[req "SPN-23"]
theorem history_capacity_stages_bound_refusal :
    let key := { capacityKey with spend := { capacityKey.spend with psbt := [3] } }
    let (h, a) := capacityAttempt fullSpendHistory key [firstAccepted]
    h = fullSpendHistory ∧
    [false, true].all (fun d => (capacityExit a d).any fun (st, answer) =>
      let n := st.sys.world.node
      answer == .refusal .HISTORY_CAPACITY "retained_history_capacity" &&
      st.inFlight.isEmpty && n.cands == capacityStart.sys.world.node.cands &&
      n.pendingLog == capacityStart.sys.world.node.pendingLog &&
      n.selected == capacityStart.sys.world.node.selected && !n.armed &&
      st.sys.led == capacityStart.sys.led &&
      st.sys.world.exposure == capacityStart.sys.world.exposure &&
      n.carriers.any (fun k => k.cid == 11 && k.duress == d && !k.accepted && !k.mayOpen &&
        k.needsSelectionSlot && k.firstSeen == (envAt 60 15).eff &&
        k.pair == some (capacitySpend.id, e1.id))) = true := by decide

/-- Gates 19 and 20 reuse their own earlier answers at capacity. A changed Escape, ordered
rung bytes or Spend context misses the corresponding exact key. -/
@[req "SPN-23"]
theorem history_capacity_preserves_exact_spend_replay :
    let h := fullSpendHistory
    let old : RetainedRelease.CachedSpendRefusal :=
      ⟨7, capacityKey.spend, some (capacityKey.escape, 8), 42⟩
    let changed := { capacityKey with escape := { capacityKey.escape with psbt := [4] } }
    let changedContext := { changed with
      spend := { changed.spend with context := { changed.spend.context with expiry := 201 } } }
    let run := fun key accepted refusals => spendAdmission h key accepted refusals
      (capacityMember oldFamily 99) (capacityMember newFamily 13) [] 0
    let failed := run changed [firstAccepted] [old]
    run capacityKey [firstAccepted] [old] = (h, .acceptedReplay firstAccepted.pair firstAccepted.response) ∧
    run capacityKey [] [old] = (h, .refusedReplay (7, 8) 42) ∧
    failed = (h, .capacity (some (7, 13))) ∧
    [false, true].all (fun d => (capacityExit failed.2 d).any fun (st, reply) =>
      reply == .refusal .HISTORY_CAPACITY "retained_history_capacity" &&
      st.sys.world.node.carriers.any (fun k =>
        k.cid == 11 && k.duress == d && k.pair == some (7, 13) && k.needsSelectionSlot)) = true ∧
    run { capacityKey with rungs := [[5]] } [firstAccepted] [] = (h, .capacity (some (99, 13))) ∧
    run changedContext [firstAccepted] [old] = (h, .capacity (some (99, 13))) := by decide

/-- The earlier pair remains closed until the exact normal replay's holder decision. The
capacity Carrier is still awaiting its own receipt when the normal replay inherits its mark. -/
@[req "DUR-5"]
theorem history_capacity_mark_freezes_at_exact_normal_replay :
    let key := { capacityKey with spend := { capacityKey.spend with psbt := [3] } }
    let (h, a) := capacityAttempt fullSpendHistory key [firstAccepted]
    let replayAt := envAt 70 25
    let replay := fun (st : Lifetime.St) =>
      match (capacityAttempt h capacityKey [firstAccepted]).2 with
      | .acceptedReplay (sp, es) _ =>
        Lifetime.step capacityCfg st
          (.kernel replayAt (.accept 12 false e1.expiry { capacitySpend with id := sp } { e1 with id := es }))
      | _ => st
    [false, true].all (fun d => (capacityExit a d).any fun (st, _) =>
      let repeated := replay st
      let before := repeated.sys.world.node
      let decided := receipt guards ledgerCfg capacityRules (envAt 71 26)
        { live := repeated.sys, history := h } 12 1
      let after := decided.live.world.node
      let due := (Kernel.step capacityRules (envAt 160 115) decided.live.world .firePass).2
      !before.armed && before.cands.all (fun c => !c.quorum) &&
      after.carriers.any (·.cid == 11) && after.armed == d &&
      after.cands.all (fun c => c.quorum && c.frozen == (d && c.hot)) &&
      after.selected == [(e1.id, d)] &&
      after.T == Wall.sample (if d then 90 else 101) &&
      (due.any fun effect => effect == .queuePartial (Kernel.sighash capacitySpend.tx 0) 0 true capacitySpend.id) ==
        !d) = true := by decide

/-- Selection reads the entry and reservation at decision time. A reservation added after
staging suffices. An id reserved only for another history obligation does not. -/
@[req "DUR-10"]
theorem history_capacity_selection_requires_entry_or_slot :
    let h := { fullSpendHistory with usage := { records := 4096 } }
    let (_, a) := capacityAttempt h capacityKey []
    let reserved := (prepareBinding h 1 (fun _ => e1.id)).map (·.1)
    let decideAt := fun (st : Lifetime.St) (h : History) (ids : List (Nat × Bool)) =>
      let live := { st.sys with world := { st.sys.world with node := { st.sys.world.node with selected := ids } } }
      receipt guards ledgerCfg capacityRules (envAt 61 16) { live, history := h } 11 1
    [false, true].all (fun d => (capacityExit a d).any fun (st, _) =>
      let absent := decideAt st h []
      let existing := decideAt st h [(e1.id, false)]
      let noOpening := fun (s : RetainedRelease.State) =>
        let n := s.live.world.node
        n.cands.all (fun c => !c.quorum && c.frozen == (d && c.hot)) && n.armed == d &&
        s.history.records == h.records && s.history.reserved == h.reserved &&
        s.live.world.exposure == st.sys.world.exposure
      noOpening absent && noOpening existing &&
      absent.live.world.node.selected.isEmpty && absent.history == h &&
      existing.live.world.node.selected == [(e1.id, d)] &&
      reserved.any (fun paid =>
        let selected := decideAt st paid []
        noOpening selected && selected.live.world.node.selected == [(e1.id, d)] &&
        selected.history.selected == [e1.id] && selected.history.usage == paid.usage)) = true := by decide

/-- The completed refusal and a deadline retirement retain the same binding for inheritance.
Neither tombstone processes a receipt. Either live clock keeps the binding in this projection. -/
@[req "NCH-40"]
theorem history_capacity_tombstone_keeps_bound_ids :
    let (_, a) := capacityAttempt fullSpendHistory capacityKey []
    (capacityExit a true).any (fun (st, _) =>
      let r := capacityRules
      let n := st.sys.world.node
      let decided := Kernel.receipt r (envAt 61 16) n 11 1
      let retired := Kernel.tick r (envAt 100 155) n
      let get := fun (n : Kernel.Node) => n.tombstones.find? (·.cid == 11)
      (get decided).any (fun k => k.duress && k.D == Clocks.Mono.sample 155 &&
        k.firstSeen == (envAt 60 15).eff && k.pair == some (capacitySpend.id, e1.id)) &&
      get retired == get decided && !retired.armed &&
      Kernel.receipt r (envAt 101 156) retired 11 1 == retired &&
      Kernel.receipt r (envAt 62 17) decided 11 1 == decided &&
      get (Kernel.tick r (envAt 199 155) decided) == get decided &&
      get (Kernel.tick r (envAt 200 154) decided) == get decided) = true := by decide

/-- The exact normal replay of the resident pair, as `history_capacity_mark_freezes_at_exact_normal_replay`
drives it, under nonce 12. -/
private def exactReplay (st : Lifetime.St) : Lifetime.St :=
  match (capacityAttempt fullSpendHistory capacityKey [firstAccepted]).2 with
  | .acceptedReplay (sp, es) _ =>
    Lifetime.step capacityCfg st
      (.kernel (envAt 70 25) (.accept 12 false e1.expiry { capacitySpend with id := sp } { e1 with id := es }))
  | _ => st

/-- Gate 12 binds the entry to the resident pair through its exact retained acceptance. Refused
for the lockout or either clock check, under either PIN, the bound Carrier opens nothing and needs
an entry or slot to select; the exact normal replay's holder decision inherits its mark while the
refused Carrier still awaits its own receipt. -/
@[req "DUR-5"]
theorem lockout_mark_freezes_at_exact_normal_replay :
    let binding := RetainedRelease.armBinding fullSpendHistory capacityKey [firstAccepted] []
    let replies : List Silence.Resp := [.refusal .BAD_PIN "pin_attempt_budget",
      .refusal .COMMITMENT_EXPIRED "commitment_expiry", .refusal .EXPIRY_TOO_SHORT "delivery_horizon"]
    binding = some (capacitySpend.id, e1.id) ∧
    replies.all (fun reply => [false, true].all fun d =>
      let staged := RetainedRelease.stageArmRefusal binding capacityCfg (envAt 60 15)
        capacityStart 11 11 d e1.expiry reply
      let repeated := exactReplay staged.1
      let before := repeated.sys.world.node
      let decided := receipt guards ledgerCfg capacityRules (envAt 71 26)
        { live := repeated.sys, history := fullSpendHistory } 12 1
      let after := decided.live.world.node
      let due := (Kernel.step capacityRules (envAt 160 115) decided.live.world .firePass).2
      staged.2 == reply &&
      staged.1.sys.world.node.carriers.any (fun k => k.cid == 11 && k.duress == d && !k.accepted &&
        !k.mayOpen && k.needsSelectionSlot && k.pair == some (capacitySpend.id, e1.id)) &&
      !before.armed && before.cands.all (fun c => !c.quorum) &&
      after.carriers.any (·.cid == 11) && after.armed == d &&
      after.cands.all (fun c => c.quorum && c.frozen == (d && c.hot)) &&
      after.selected == [(e1.id, d)] &&
      after.T == Wall.sample (if d then 90 else 101) &&
      (due.any fun effect => effect == .queuePartial (Kernel.sighash capacitySpend.tx 0) 0 true capacitySpend.id) ==
        !d) = true := by decide

/-- A recorded Spend refusal whose incoming Escape has an exact retained binding names its pair
at gate 12, reading no rung, as gate 20 does; a ladder over the bound is a miss. A changed Escape,
Spend context or ordered rungs, which only gate 20a's computation would bind, is a miss. -/
@[req "DUR-4"]
theorem stored_refusal_binds_at_arm :
    let old : RetainedRelease.CachedSpendRefusal :=
      ⟨7, capacityKey.spend, some (capacityKey.escape, 8), 42⟩
    let changed := { capacityKey with escape := { capacityKey.escape with psbt := [4] } }
    let changedContext := { capacityKey with
      spend := { capacityKey.spend with context := { capacityKey.spend.context with expiry := 201 } } }
    let retained : History := { fullSpendHistory with
      refusalBindings := [⟨7, capacityKey.spend, changed.escape, 13⟩] }
    let look := RetainedRelease.armBinding
    look fullSpendHistory capacityKey [firstAccepted] [old] = some (capacitySpend.id, e1.id) ∧
    look fullSpendHistory capacityKey [] [old] = some (7, 8) ∧
    look fullSpendHistory { capacityKey with rungs := [[5]] } [] [old] = some (7, 8) ∧
    look fullSpendHistory { capacityKey with rungs := [[5], [5], [5], [5]] } [] [old] = none ∧
    look retained changed [] [old] = some (7, 13) ∧
    look fullSpendHistory changed [] [old] = none ∧
    look fullSpendHistory changedContext [firstAccepted] [old] = none ∧
    look fullSpendHistory { capacityKey with rungs := [[5]] } [firstAccepted] [] = none := by decide

/-- Changed bytes over the same transactions match no retained key: the lockout refusal stages an
unbound intent under either PIN with its reply unchanged, and the exact normal replay then opens
the pair unarmed and releases its Hot share, one of `DUR-34`'s limits. -/
@[req "SPN-23"]
theorem unmatched_refusal_stays_unbound :
    let key := { capacityKey with spend := { capacityKey.spend with psbt := [3] } }
    let binding := RetainedRelease.armBinding fullSpendHistory key [firstAccepted] []
    let reply : Silence.Resp := .refusal .BAD_PIN "pin_attempt_budget"
    binding = none ∧
    [false, true].all (fun d =>
      let staged := RetainedRelease.stageArmRefusal binding capacityCfg (envAt 60 15)
        capacityStart 11 11 d e1.expiry reply
      let decided := receipt guards ledgerCfg capacityRules (envAt 71 26)
        { live := (exactReplay staged.1).sys, history := fullSpendHistory } 12 1
      let after := decided.live.world.node
      let due := (Kernel.step capacityRules (envAt 160 115) decided.live.world .firePass).2
      staged.2 == reply &&
      staged.1.sys.world.node.carriers.any (fun k => k.cid == 11 && k.duress == d && k.pair == none) &&
      !after.armed && after.cands.all (fun c => c.quorum && !c.frozen) &&
      due.any (fun effect => effect == .queuePartial (Kernel.sighash capacitySpend.tx 0) 0 true capacitySpend.id)) = true := by
  decide

end SpendCapacity

/-- The worked three-of-five example supplies the protected amounts from two checked histories.
This checks the coverage arithmetic and the remaining share count, without modeling agreement. -/
@[req "DUR-24"]
theorem local_history_two_share_example :
    500000 * 95 = 475000 * 100 ∧
    (500000 + 1000000) * 95 = 1425000 * 100 ∧
    Coverage.covers 499000 500000 95 = true ∧
    Coverage.covers 499000 (500000 + 1000000) 95 = false ∧
    (2 : Nat) < 3 := by decide

@[req "SPN-50"]
theorem full_history_keeps_earlier_refusal_and_exact_clawback_replay :
    let q := clawRequest 1059
    let room := clawStart {
      usage := { records := 4096, inputs := 262144, bytes := historyByteCap - (q.charge {}).bytes } }
    let first := RetainedRelease.clawback rules ledgerCfg ingressAt room (fun _ => .ok q) {} clawId (signedClaw q)
    let full := first.1
    let early : Silence.Resp := .refused .PSBT_INCONSISTENT
    let retry := fun decoded => RetainedRelease.clawback rules ledgerCfg latchAt full (fun _ => decoded) {} clawId
      (fun _ _ => .refused false false early)
    let exact := retry (.ok { q with nonce := 18 })
    let miss : Silence.Resp := .refusal .HISTORY_CAPACITY "retained_history_capacity"
    (match first.2 with | .accepted id _ _ => id == clawCand.id | _ => false) = true ∧
    full.history.usage.records = room.history.usage.records ∧
    full.history.usage.inputs = room.history.usage.inputs ∧
    full.history.usage.bytes = historyByteCap ∧ full.history.reserved = [clawVariant.row clawCand.id 1 0] ∧
    full.clawReplay.lookup q.key = some (clawCand.id, first.2) ∧
    (retry (.error early)).2 = early ∧
    exact.2 = first.2 ∧ exact.1.history = full.history ∧
    exact.1.live.world.node.cands = full.live.world.node.cands ∧ exact.1.queued = full.queued ∧
    (retry (.ok { clawRequest 1060 with nonce := 19 })).2 = miss ∧
    (retry (.ok { q with psbt := [2] })).2 = miss := by decide

@[req "SPN-50"]
theorem fresh_clawback_prunes_selected_pair_before_verification :
    let q := clawRequest 1059
    let other := { clawRequest 1060 with nonce := 15 }
    let maxCommitmentAge := 200
    let cfg := { ledgerCfg with window := 200 }
    let arrivalWall := 999
    let cleanupWall := 1041
    let arrival := Kernel.RegistrationCases.envAt arrivalWall 999
    let jump := Kernel.RegistrationCases.envAt cleanupWall 1000
    let nonceLog : Progress.NonceLog := { maxAge := maxCommitmentAge }
    let node := { Kernel.RegistrationCases.A with id := 1, holdSecs := 6 }
    let initial : RetainedRelease.State := { live := ⟨⟨node, []⟩, []⟩, history := {} }
    let handle := fun s env decoded check =>
      RetainedRelease.clawback rules cfg env s (fun _ => decoded) {} clawId check
    let admitted := handle initial arrival (.ok other) (signedClaw other)
    let priorId := clawId (Encode.encode other.preimage)
    let saved := clawVariant.row priorId node.id 0
    let a := { secondPass viewConfirmed with history := admitted.1.history }
    let view := (a.view.chain, a.view.sequence, (stamp a).registry)
    let o := { observed a with
      singletonRole := fun cid => if cid == priorId then some .clawback else none
      ordinaryView := fun cid => if cid == priorId then some view else none
      variantAt := fun cid k => if cid == priorId && k == 0 then some clawVariant else none }
    let permit : Permit := ⟨o.stamp, [], some ⟨view, [saved]⟩⟩
    let hotTx : Tx := { secondEscape with
      txid := 42, shape := shape [2] [8, 9], outputs := [(8, 1000), (9, 898000)], delivered := 0 }
    let sp := Kernel.RegistrationCases.cand 106 { kernelTx hotTx with outflow := 1000 }
      true (some 1005) q.preimage.expiry
    let es := { Kernel.RegistrationCases.cand clawCand.id newVariant.rung.tx false none
      q.preimage.expiry with baseSig := newVariant.rung.userSig }
    let hotVariant : Variant := ⟨⟨sp.tx, sp.baseSig⟩, hotTx, 1042, .hot, [842]⟩
    let spend : FreshMember := ⟨(family sp.id hotTx).freshMaterial,
      [fun id => hotVariant.row id node.id 0], {}, fun _ => sp.id⟩
    let escape : FreshMember := ⟨(family es.id secondEscape).freshMaterial,
      [fun id => newVariant.row id node.id 0], {}, fun _ => clawId (Encode.encode q.preimage)⟩
    let setup := do
      let (prior, sent) ← RetainedRelease.releaseWith .retained ladderCfg guards cfg rules
        arrival admitted.1 .base o permit
      let (reserved, spId, esId) ← prepareFreshPair prior.history spend escape [secondEscape.shape]
      let history ← materialize reserved (family esId secondEscape)
      some (prior, sent, history, spId, esId)
    (setup.any fun (prior, sent, history, spId, esId) =>
      let step := fun live event => (Ledger.sysStep guards cfg rules arrival live event).1
      let born := { prior with live := step prior.live (.accept 16 true sp.expiry
        { sp with id := spId } { es with id := esId }), history }
      let opened := step born.live (.receipt 16 2)
      let before := opened.world.node
      let start := { born with live := opened, history := RetainedRelease.observeSelection born.history before }
      let policy : Silence.Resp := .refused .UNKNOWN_INPUT
      let check := fun (registry : List Kernel.Cand) cid =>
        if registry.any (fun c => c.id == cid && c.pair.isSome) then .refused true false policy else signedClaw q registry cid
      let identity := handle start arrival (.ok { q with nonce := 18 }) (signedClaw q)
      let fresh := handle identity.1 jump (.ok q) check
      let matched := handle prior jump (.ok q) check
      let refused := handle start jump (.ok q) (fun _ _ => .refused true false policy)
      let cached := handle start jump (.ok q) (fun _ _ => .refused true true policy)
      let replay := handle start jump (.ok { other with nonce := 19 }) (fun _ _ => .refused true false policy)
      let early := handle start jump (.error .retry) check
      let lockedNode := Progress.driverStep rules jump before
      let locked := handle { start with live := { opened with world := { opened.world with node := lockedNode } } }
        jump (.ok q) check
      let full := { start with
        history := { start.history with usage := { start.history.usage with bytes := historyByteCap } } }
      let exhausted := handle full jump (.ok q) check
      let resident := fun (s : RetainedRelease.State) => s.live.world.node.cands
      let withoutPair := resident prior
      let charge : Ledger.Res := ⟨spId, sp.tx.outflow, arrival.mono, sp.expiry, false⟩
      let prune := RetainedRelease.prune Ledger.current cfg rules
      let atClose := prune (Kernel.RegistrationCases.envAt 1040 1000) start
      let liveClose := prune jump atClose
      let signedExpiry := prune (Kernel.RegistrationCases.envAt 1059 1000) liveClose
      let afterExpiry := Kernel.RegistrationCases.envAt 1060 1000
      let expiredClose := prune afterExpiry atClose
      let laterRefund := prune afterExpiry signedExpiry
      let exposedCharge := { charge with exposed := true }
      let exposed := prune afterExpiry { atClose with live := { atClose.live with led := [exposedCharge] } }
      let freshRow := clawVariant.row esId node.id 0
      let historyAfter := fun (h : History) rows =>
        { h with reserved := h.reserved ++ rows, usage := h.usage.add (q.charge {}), generation := h.generation + 1 }
      node.holdSecs < maxCommitmentAge && node.holdSecs + node.combineSlack ≤ maxCommitmentAge &&
      node.duressDelay ≤ maxCommitmentAge && node.epsilon ≤ maxCommitmentAge &&
      maxCommitmentAge ≤ cfg.window && 20 ≤ node.combineSlack &&
      nonceLog.windowOk arrivalWall other.preimage.expiry && nonceLog.windowOk arrivalWall q.preimage.expiry &&
      nonceLog.windowOk cleanupWall other.preimage.expiry && nonceLog.windowOk cleanupWall q.preimage.expiry &&
      es.expiry == sp.expiry &&
      sp.fireAt == some ((Wall.openAt arrival.eff).plus node.holdSecs) && Kernel.expiryAdmits rules node sp es &&
      admitted.2 == .accepted priorId arrival.eff (some arrival.wall) &&
      !prior.live.world.node.armed && !prior.live.world.node.sweepActive && prior.live.world.node.selected.isEmpty &&
      sent == [RetainedRelease.project saved] && prior.live.world.exposure == sent &&
      prior.history.reserved == [saved] && prior.history.journal == [saved] && prior.history.records.isEmpty &&
      prior.history.usage == other.charge {} &&
      history.reserved == [saved, hotVariant.row spId node.id 0, newVariant.row esId node.id 0] &&
      history.reservedIds == [spId, esId] && history.reservedMasks == [secondEscape.shape] &&
      history.pendingRecords.isEmpty && history.records == [family esId secondEscape] &&
      history.usage == prior.history.usage.add { records := 1, inputs := 1, entries := 2, bytes := 8 } &&
      start.history == { history with selected := [esId], generation := history.generation + 1 } &&
      start.history.material == [family esId secondEscape] &&
      (spId, esId) == (sp.id, clawCand.id) &&
      !born.live.world.node.armed &&
      (resident born).any (fun c => c.id == spId && c.pair == some (spId, esId) &&
        c.hot && !c.frozen && !c.quorum) &&
      born.live.led == [charge] && start.live.led == [charge] &&
      before.armed && before.T == Wall.sample 1000 && before.selected == [(esId, true)] &&
      arrival.eff.before before.T && !jump.eff.atOrBefore (before.T.plus before.combineSlack) &&
      !before.lockedDown && ClawbackIngress.paired before esId &&
      before.cands.any (fun c => c.id == spId && c.hot && c.frozen && c.quorum) &&
      resident atClose == before.cands && atClose.live.led == [charge] &&
      resident liveClose == withoutPair && liveClose.live.led == [charge] &&
      resident expiredClose == withoutPair.filter (fun c => afterExpiry.eff.atOrBefore c.expiry) &&
      expiredClose.live.led.isEmpty && laterRefund.live == expiredClose.live &&
      exposed.live.led == [exposedCharge] && resident exposed == resident expiredClose &&
      [atClose, liveClose, expiredClose, laterRefund].all (fun s =>
        !s.live.world.node.lockedDown && s.history == start.history && s.queued == prior.queued) &&
      (Kernel.pending rules jump liveClose.live.world.node) == [spId] &&
      (Kernel.pending rules (Kernel.RegistrationCases.envAt 1059 1000) signedExpiry.live.world.node) == [spId] &&
      signedExpiry.live.led == [charge] &&
      (Kernel.pending rules afterExpiry expiredClose.live.world.node).isEmpty &&
      identity.2 == .refusal .PSBT_INCONSISTENT "candidate_identity" &&
      resident identity.1 == before.cands && identity.1.history == historyAfter start.history [] &&
      (identity.1.clawReplay.lookup q.key).isNone &&
      fresh.2 == .accepted esId jump.eff (some jump.wall) && fresh.2 == matched.2 &&
      fresh.1.history == historyAfter identity.1.history [freshRow] &&
      matched.1.history == historyAfter prior.history [freshRow] &&
      fresh.1.history.journal == [saved] && fresh.1.queued == prior.queued &&
      fresh.1.clawReplay.lookup q.key == some (esId, fresh.2) &&
      (resident fresh.1).head?.any (fun c => c.id == esId && c.pair.isNone) &&
      (resident fresh.1).drop 1 == withoutPair &&
      fresh.1.live.led == [charge] && !fresh.1.live.world.node.lockedDown &&
      resident refused.1 == withoutPair && refused.2 == policy && refused.1.history == historyAfter start.history [] &&
      (refused.1.clawReplay.lookup q.key).isNone &&
      refused.1.live.led == [charge] && cached.1.live.led == [charge] &&
      resident cached.1 == withoutPair && cached.2 == policy && cached.1.history == historyAfter start.history [] &&
      cached.1.clawReplay.lookup q.key == some (esId, policy) &&
      resident replay.1 == before.cands && replay.2 == admitted.2 && replay.1.history == start.history &&
      resident early.1 == before.cands && early.2 == .retry &&
      resident locked.1 == before.cands && locked.2 == .refusal .FRAUD_SUSPECTED "lockdown" &&
      resident exhausted.1 == before.cands &&
      exhausted.2 == .refusal .HISTORY_CAPACITY "retained_history_capacity") = true := by
  decide

open BtcPolicy.Exhibits.Ingress (ctx0 req0) in
private def cleanupPair (tag now amount expiry : Nat) : Ingress.Request :=
  let inputs := fun (m : Ingress.Member) =>
    m.psbt.txInputs.map fun i => { i with txid := List.replicate 31 0 ++ [tag] }
  { req0 with
    expiry := expiry
    fireAt := some (Wall.sample (now + 300))
    spend := { req0.spend with psbt := { req0.spend.psbt with
      txInputs := inputs req0.spend
      txOutputs := [⟨[12, 0], 95 - amount⟩, ⟨[11, 1], amount⟩] } }
    escape := { req0.escape with psbt := { req0.escape.psbt with txInputs := inputs req0.escape } } }

open BtcPolicy.Exhibits.Ingress (ctx0) in
private def cleanupCfg : Lifetime.Cfg :=
  ⟨Lifetime.current, Ledger.current, ⟨100, 600⟩, Kernel.current, ctx0⟩

private def cleanupAt (n : Nat) := Kernel.RegistrationCases.envAt n n

private def cleanupStartingState (duress : Bool) : RetainedRelease.State :=
  let base := BtcPolicy.Exhibits.HotLedger.sys0
  let init := { base with world := { base.world with node :=
    { base.world.node with holdSecs := 300, combineSlack := 40 } } }
  let run := fun (st : Ledger.Sys) (time cid : Nat) d (q : Ingress.Request) =>
    (Lifetime.hold cleanupCfg ⟨st, [cid], []⟩ cid (cleanupAt time) cid d (Wall.sample q.expiry) q).sys
  let old := run init 0 10 false (cleanupPair 1 0 55 350)
  let new := run old 351 11 duress (cleanupPair 2 351 25 700)
  let live := (Ledger.sysStep Ledger.current cleanupCfg.cfg Kernel.current (cleanupAt 352) new
    (.receipt 11 1)).1
  ⟨live, {}, [], {}⟩

private def cleanupRequest (s : RetainedRelease.State) :=
  RetainedRelease.clawback Kernel.current cleanupCfg.cfg (cleanupAt 353) s
    (fun _ => .ok (clawRequest 700)) {} clawId (fun _ _ =>
      .refused false true (.refusal .USER_SIG_INVALID "user_signature"))

set_option maxRecDepth 4096 in
/-- With the old unexposed pair outside the delayed-window exemption and both latches clear,
periodic and fresh-miss cleanup leave the same ids and charge under each PIN. The next
checked request fits the velocity and four-slot arithmetic in each run. -/
@[req "SPN-43"]
theorem frozen_and_ordinary_cleanup_agree_before_T :
    let a := cleanupStartingState true
    let i := cleanupStartingState false
    let cleanA := cleanupRequest a
    let cleanI := cleanupRequest i
    let env := cleanupAt 354
    let q := cleanupPair 3 354 25 710
    let verdict := fun (st : RetainedRelease.State) =>
      Lifetime.verdict cleanupCfg env st.live.led 12 false (Wall.sample q.expiry) q
    let response := fun (st : RetainedRelease.State) =>
      ((verdict st).event 12 false (Wall.sample q.expiry)).map
        (Silence.respond Kernel.current cleanupCfg.cfg env st.live)
    let accepted := fun (st : RetainedRelease.State) =>
      (Lifetime.hold cleanupCfg ⟨st.live, [12], []⟩ 12 env 12 false (Wall.sample q.expiry) q).sys
    let beforeA := a.live.world.node
    let beforeI := i.live.world.node
    let registry := fun (st : RetainedRelease.State) => st.live.world.node.cands.map (·.id)
    let old := cleanupPair 1 0 55 350
    let sp := Lifetime.spendOf cleanupCfg.ctx old
    let es := Lifetime.escapeOf cleanupCfg.ctx old
    let prune := RetainedRelease.prune Ledger.current cleanupCfg.cfg Kernel.current (cleanupAt 353)
    registry a = registry i ∧ a.live.led = i.live.led ∧
    beforeA.lockedDown = false ∧ beforeI.lockedDown = false ∧
    beforeA.armed = true ∧ beforeI.armed = false ∧ beforeA.T = Wall.sample 551 ∧
    beforeA.cands.any (fun c => c.id == sp.id && c.hot && c.frozen && !Kernel.selectedPair beforeA c &&
      !ReceiptExpiry.keepsAt (cleanupAt 353) beforeA c &&
      !Kernel.inHotDomain Kernel.current (cleanupAt 353) beforeA c && !c.released && !c.broadcast) = true ∧
    beforeI.cands.any (fun c => c.id == sp.id && c.hot && !c.frozen &&
      !ReceiptExpiry.keepsAt (cleanupAt 353) beforeI c) = true ∧
    a.live.led.any (fun row => row.cid == sp.id && row.amount == 55 && !row.exposed) = true ∧
    Ledger.liveSum (Ledger.ageOut env cleanupCfg.cfg.window a.live.led) = 80 ∧
    Silence.preHorizon Kernel.current (cleanupAt 353) beforeA = true ∧
    Silence.preHorizon Kernel.current (cleanupAt 353) beforeI = true ∧
    cleanA.2 = .refusal .USER_SIG_INVALID "user_signature" ∧ cleanA.2 = cleanI.2 ∧
    registry cleanA.1 = ((registry a).erase sp.id).erase es.id ∧
    registry cleanA.1 = registry cleanI.1 ∧ (registry cleanA.1).length + 2 = 4 ∧
    cleanA.1.live = (prune a).live ∧ cleanI.1.live = (prune i).live ∧
    cleanA.1.live.world.node.lockedDown = false ∧ cleanI.1.live.world.node.lockedDown = false ∧
    Silence.preHorizon Kernel.current env cleanA.1.live.world.node = true ∧
    Silence.preHorizon Kernel.current env cleanI.1.live.world.node = true ∧
    Kernel.pending Kernel.current env cleanA.1.live.world.node =
      Kernel.pending Kernel.current env cleanI.1.live.world.node ∧
    cleanA.1.live.led = a.live.led.filter (·.cid != sp.id) ∧ cleanA.1.live.led = cleanI.1.live.led ∧
    Ledger.liveSum (Ledger.ageOut env cleanupCfg.cfg.window cleanA.1.live.led) = 25 ∧
    Ledger.liveSum (Ledger.ageOut env cleanupCfg.cfg.window cleanI.1.live.led) = 25 ∧
    verdict cleanA.1 = .accepted (Lifetime.spendOf cleanupCfg.ctx q) (Lifetime.escapeOf cleanupCfg.ctx q) ∧
    verdict cleanA.1 = verdict cleanI.1 ∧
    response cleanA.1 = some (.accepted (Lifetime.spendOf cleanupCfg.ctx q).id env.eff q.fireAt) ∧
    response cleanA.1 = response cleanI.1 ∧
    (accepted cleanA.1).world.node.cands.length = 4 ∧
    (accepted cleanA.1).world.node.cands.map (·.id) = (accepted cleanI.1).world.node.cands.map (·.id) ∧
    Ledger.liveSum (accepted cleanA.1).led = 50 ∧ (accepted cleanA.1).led = (accepted cleanI.1).led ∧
    (accepted cleanA.1).world.node.cands.any
      (fun c => c.id == (Lifetime.spendOf cleanupCfg.ctx q).id && c.frozen) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The same peer partial reaches the expired old spend on both runs. The lookup removes
only that candidate. Effective time drives this decision even at raw expiry equality. -/
@[req "NCH-24"]
theorem frozen_and_ordinary_receipts_agree_before_T :
    let a := cleanupStartingState true
    let i := cleanupStartingState false
    let q := cleanupPair 1 0 55 350
    let sp := Lifetime.spendOf cleanupCfg.ctx q
    let es := Lifetime.escapeOf cleanupCfg.ctx q
    let x : Kernel.Exp := ⟨Kernel.sighash sp.tx 0, 0, 2, true, sp.id⟩
    let env := cleanupAt 353
    let rawLive := { cleanupAt 352 with wall := sp.expiry, hw := Clocks.HighWater.sample 352 }
    let recv := fun now s => RetainedRelease.receivePeer Ledger.current cleanupCfg.cfg now s x
    let ids := fun (s : RetainedRelease.State) => s.live.world.node.cands.map (·.id)
    ([a, i].all fun s =>
      let n := s.live.world.node
      let due := recv env s
      let pending := recv rawLive s
      !n.lockedDown && Silence.preHorizon Kernel.current env n &&
      ReceiptExpiry.answer env n sp.id == .unknownCandidate &&
      ReceiptExpiry.answer rawLive n sp.id == .unknownCandidate &&
      due.live.world.node.cands == n.cands.filter (·.id != sp.id) &&
      ids pending == ids due && (ids due).contains es.id && (ids due).length == 3 &&
      due.live.world.node.pendingLog == n.pendingLog &&
      due.live.led == s.live.led.filter (·.cid != sp.id) &&
      pending.live.led == s.live.led &&
      Ledger.liveSum due.live.led == 25 && Ledger.liveSum pending.live.led == 80) = true ∧
    ids (recv env a) = ids (recv env i) ∧ (recv env a).live.led = (recv env i).live.led := by
  decide +kernel

@[req "SPN-50"]
theorem clawback_refusal_origin_controls_replay :
    let q := clawRequest 1059
    let room := clawStart { usage := { bytes := historyByteCap - (q.charge {}).bytes } }
    let policy : Silence.Resp := .refusal .PSBT_INCONSISTENT "psbt_consistency"
    let prevout : Silence.Resp := .refusal .PSBT_INCONSISTENT "prevout_ground_truth"
    let fresh := fun s eval => RetainedRelease.clawback rules ledgerCfg ingressAt s
      (fun _ => .ok q) {} clawId (fun _ _ => eval)
    let cached := fresh room (.refused true true policy)
    let refused := fresh room (.refused true false prevout)
    let retry := fresh cached.1 (.refused true false prevout)
    cached.1.clawReplay.lookup q.key = some (clawCand.id, policy) ∧
    cached.1.history.usage.bytes = historyByteCap ∧ retry.2 = policy ∧ retry.1.history = cached.1.history ∧
    refused.2 = prevout ∧ refused.1.clawReplay.lookup q.key = none ∧
    refused.1.history = cached.1.history := by decide

@[req "SPN-50"]
theorem clawback_early_refusal_releases_and_skips_cache :
    let q := clawRequest 1059
    let start := clawStart { usage := { bytes := historyByteCap - (q.charge {}).bytes } }
    let response : Silence.Resp := .refusal .USER_SIG_INVALID "user_signature"
    let attempt := RetainedRelease.clawback rules ledgerCfg ingressAt start
      (fun _ => .ok q) {} clawId (fun _ _ => .refused false true response)
    attempt.2 = response ∧ attempt.1.history = start.history ∧
    attempt.1.clawReplay.lookup q.key = none := by decide

@[req "SPN-43"]
theorem refresh_commits_only_after_principal_verification :
    let start := clawStart { usage := { bytes := historyByteCap - 2 } }
    let cost : Footprint := { entries := 1, bytes := 2 }
    let attempt := RetainedRelease.refreshFreshHistory ledgerCfg rules ingressAt start cost secondEscape.shape.inputs
    (attempt (fun _ => false)).any (fun (st, verified) => st.history == start.history && !verified) = true ∧
    (attempt (fun _ => true)).any (fun (st, verified) =>
      st.history.usage == start.history.usage.add cost && verified) = true := by decide

/-- The existing policy refusal applies even when checking every input of an empty list
returns true. The fresh reservations have room and the refusal origin would otherwise
qualify for replay. -/
@[req "SPN-24"]
theorem empty_principals_release_history_and_skip_replay :
    let start := clawStart
    let empty : Tx := { secondEscape with
      shape := { secondEscape.shape with inputs := [], sequences := [] }, signedInputs := [] }
    let spend : FreshMember := ⟨⟨[], [empty]⟩, [], {}, fun _ => 17⟩
    let escape : FreshMember := ⟨newFamily.freshMaterial, [], {}, fun _ => 18⟩
    let key : RetainedRelease.SpendKey := ⟨(clawRequest 1059).key, (clawRequest 1060).key, []⟩
    let (h, a) := RetainedRelease.spendAdmission start.history key [] [] spend escape [] 0
    let refresh := RetainedRelease.refreshFreshHistory ledgerCfg rules ingressAt start
      { entries := 1, bytes := 2 } empty.shape.inputs (fun _ => true)
    let original := clawRequest 1059
    let q := { original with tx := empty, preimage := { original.preimage with inputs := [] } }
    let refusal : Silence.Resp := .refusal .PSBT_INCONSISTENT "psbt_consistency"
    let claw := RetainedRelease.clawback rules ledgerCfg ingressAt start
      (fun _ => .ok q) {} clawId (fun _ _ => .refused true true refusal)
    a.finishRefusal h key true true 42 = some (start.history, none) ∧
    refresh.any (fun (st, verified) =>
      st.history == start.history && !verified && !RetainedRelease.cacheRefusal verified true) = true ∧
    claw.2 = refusal ∧ claw.1.history = start.history ∧ claw.1.clawReplay.lookup q.key = none := by decide

@[req "DUR-29"]
theorem unexpected_bookkeeping_failure_is_sticky :
    let a := aliasPass prior
    let h := bookkeepingFailed a.history
    let stopped := { a with history := h }
    h.journalFault = true ∧ bookkeepingFailed h = h ∧ h.journal = a.history.journal ∧
      exposeAlias stopped .automatic (stamp stopped) = none ∧
      exposeAlias stopped .clawback (stamp stopped) = none := by decide

end BtcPolicy.Exhibits.EscapeAccounting
