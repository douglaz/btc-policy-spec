import BtcPolicy.Coverage
import BtcPolicy.Encode
import BtcPolicy.Retirement

/-! Retained Escape accounting, separate from registry lifetimes. Transaction and block hashes
name exact byte strings in this model. Actual hashing, signature verification, runtime work,
and the connection to the full scheduler are outside this layer. -/

namespace BtcPolicy.EscapeAccounting
open BtcPolicy.Coverage (Coin Outpoint covers sumValues)

structure Shape where
  version : Nat
  lockTime : Nat
  sequences : List Nat
  inputs : List Outpoint
  scripts : List Nat
  deriving DecidableEq, Repr

structure Tx where
  txid : Nat
  shape : Shape
  signedInputs : List Coin
  outputs : List Coin
  delivered : Nat
  deriving DecidableEq, Repr

structure Family where
  id : Nat
  envelope : Shape
  claims : List Coin
  variants : List Tx
  deriving DecidableEq, Repr

@[req "DUR-22"]
def Family.contains (f : Family) (tx : Tx) : Bool := f.envelope == tx.shape

@[req "CHN-16"]
theorem envelope_covers_rung {f : Family} {tx : Tx}
    (exactShape : tx.shape = f.envelope) : f.contains tx = true := by simp [Family.contains, exactShape]

/-- A list of authorized transactions, from the root's immediate parent towards older blocks.
Every hop uses an input's creator txid. -/
@[req "DUR-22"]
def path (creator : Outpoint → Nat) (authorized : List Tx) : Shape → List Tx → Bool
  | _, [] => true
  | child, p :: rest =>
    authorized.contains p && child.inputs.any (fun o => creator o == p.txid) &&
      path creator authorized p.shape rest

structure View where
  chain : Chain.Anchor
  sequence : Nat
  confirmed : List Coin
  pending : List (Nat × Coin)
  resident : List Nat
  mined : List Nat
  authorized : List Tx
  confirmedValues : List Coin
  retainedValues : List Coin
  creator : Outpoint → Nat

@[req "WTC-10"]
def View.live (v : View) : List Coin :=
  v.confirmed ++ (v.pending.filter fun row =>
    v.resident.contains row.1 && v.authorized.any (fun tx => tx.txid == row.1)).map (·.2)

def View.present (v : View) (tx : Tx) : Bool :=
  v.mined.contains tx.txid || v.resident.contains tx.txid

@[req "DUR-22"]
def View.ancestors (v : View) (f : Family) (paths : List (List Tx)) : List Tx :=
  let supplied := paths.flatten
  if supplied.length ≤ 256 && (supplied.map (·.shape.inputs.length)).sum + paths.length ≤ 16384 then
    (paths.filter (path v.creator v.authorized f.envelope)).flatten
  else []

@[req "DUR-22"]
def View.grounds (v : View) (ancestors : List Tx) : List Coin :=
  v.live ++ v.confirmedValues ++ v.retainedValues ++
    (ancestors.filter v.present).flatMap (·.outputs)

def agrees (values : List Coin) (c : Coin) : Bool :=
  values.all fun d => d.1 != c.1 || d.2 == c.2

def groundedValue (values : List Coin) (c : Coin) : Bool :=
  values.contains c && agrees values c

/-- The verified Escape-role variants are the variants of checked material records. -/
@[req "DUR-22"]
def trustedOutput (values : List Coin) (tx : Tx) : List Outpoint :=
  if tx.signedInputs.all (groundedValue values) then tx.outputs.map (·.1) else []

def shares (xs ys : List Outpoint) : Bool := xs.any ys.contains

def fixedAgainstRoot (fixed : Tx) (root : Family) : Bool :=
  !root.contains fixed && shares fixed.shape.inputs root.envelope.inputs

def fixedConflict (left right : Tx) : Bool :=
  left.txid != right.txid && shares left.shape.inputs right.shape.inputs

/-- Proof search uses only proven proper ancestors or a root opposed to a fixed ancestor
whose shape places it outside the root envelope. -/
@[req "DUR-22"]
def exclude (left right : Family) (ls rs : List Tx) : Bool :=
  ls.any (fun x => fixedAgainstRoot x right || rs.any (fixedConflict x)) ||
    rs.any (fun x => fixedAgainstRoot x left)

def CanCoConfirm (branch : List Tx) (left right : Tx) : Prop :=
  left ∈ branch ∧ right ∈ branch ∧ ∀ a ∈ branch, ∀ b ∈ branch,
    ∀ o, o ∈ a.shape.inputs → o ∈ b.shape.inputs → a.txid = b.txid

private theorem shared_input {a b : List Outpoint} (h : shares a b = true) :
    ∃ o, o ∈ a ∧ o ∈ b := by simpa [shares, List.any_eq_true] using h

@[req "DUR-22"]
theorem conflict_sound {e f : Family} {ls rs branch : List Tx} {a b : Tx}
    (excluded : exclude e f ls rs = true) (ha : e.contains a = true) (hb : f.contains b = true)
    (leftClosure : ∀ x ∈ ls, x ∈ branch) (rightClosure : ∀ x ∈ rs, x ∈ branch)
    (identity : ∀ x ∈ branch, ∀ y ∈ branch, x.txid = y.txid → x.shape = y.shape)
    (valid : CanCoConfirm branch a b) : False := by
  obtain ⟨am, bm, unique⟩ := valid
  have ea : e.envelope = a.shape := by simpa [Family.contains] using ha
  have fb : f.envelope = b.shape := by simpa [Family.contains] using hb
  simp only [exclude, Bool.or_eq_true, List.any_eq_true] at excluded
  rcases excluded with ⟨x, hx, hroot | ⟨y, hy, hfixed⟩⟩ | ⟨y, hy, hroot⟩
  · simp only [fixedAgainstRoot, Bool.and_eq_true, Bool.not_eq_true'] at hroot
    obtain ⟨o, ho, hh⟩ := shared_input hroot.2
    have same := identity x (leftClosure x hx) b bm (unique x (leftClosure x hx) b bm o ho (fb ▸ hh))
    simpa [Family.contains, fb, same] using hroot.1
  · simp only [fixedConflict, Bool.and_eq_true, bne_iff_ne] at hfixed
    obtain ⟨o, ho, hh⟩ := shared_input hfixed.2
    exact hfixed.1 (unique x (leftClosure x hx) y (rightClosure y hy) o ho hh)
  · simp only [fixedAgainstRoot, Bool.and_eq_true, Bool.not_eq_true'] at hroot
    obtain ⟨o, ho, hh⟩ := shared_input hroot.2
    have same := identity y (rightClosure y hy) a am (unique y (rightClosure y hy) a am o ho (ea ▸ hh))
    simpa [Family.contains, ea, same] using hroot.1

inductive Role | hot | refresh | automatic | clawback
  deriving DecidableEq, Repr

inductive ClawbackRule | coverageExempt | coverageControlled
  deriving DecidableEq, Repr

inductive CohortRule | checkedMaterial | selectedIds
  deriving DecidableEq, Repr

@[req "DUR-36"] def currentClawback : ClawbackRule := .coverageExempt
@[req "DUR-10"] def currentCohort : CohortRule := .checkedMaterial

structure SignedMessage where
  /-- Authenticated exact variant bytes and user-signature binding. -/
  variant : Nat
  values : List Coin
  input : Nat
  userSig : Nat
  deriving DecidableEq, Repr

structure Partial where
  commitment : Nat
  tx : Tx
  role : Role
  input : Nat
  message : SignedMessage
  /-- The kernel's projection of the authenticated message. -/
  sighash : Nat × Nat
  signer : Nat
  /-- Symbolic identity of the authenticated signature bytes. -/
  signature : Nat := 0
  deriving DecidableEq, Repr

def Partial.bound (p : Partial) : Bool :=
  p.input < p.tx.shape.inputs.length && p.message.values == p.tx.signedInputs &&
    p.message.input == p.input && p.sighash == (p.tx.txid, p.input)

structure Mask where
  envelope : Shape
  retirementTxid : Nat
  block : Chain.Anchor
  tip : Chain.Anchor
  deriving DecidableEq, Repr

structure Footprint where
  records : Nat := 0
  inputs : Nat := 0
  entries : Nat := 0
  edges : Nat := 0
  bytes : Nat := 0
  deriving DecidableEq, Repr

structure CommitmentContext where
  vault : Encode.Bytes
  expiry : Nat
  policyVersion : Nat
  deriving DecidableEq, Repr

structure ReplayKey where
  context : CommitmentContext
  psbt : Encode.Bytes
  deriving DecidableEq, Repr

structure RefusalBinding where
  spend : Nat
  refusalKey : ReplayKey
  incoming : ReplayKey
  escape : Nat
  deriving DecidableEq, Repr

@[req "STO-7"]
def historyByteCap : Nat := 128 * 1024 * 1024

@[req "STO-7"]
def withinHistory (use : Footprint) : Bool :=
  use.records ≤ 4096 && use.inputs ≤ 262144 && use.entries ≤ 65536 &&
    use.edges ≤ 262144 && use.bytes ≤ historyByteCap

structure History where
  selected : List Nat := []
  reservedIds : List Nat := []
  /-- Escape ids with a paid selection slot. A spend id reservation alone is insufficient. -/
  reservedSelection : List Nat := []
  pendingRecords : List (Nat × Footprint) := []
  /-- Exact incoming Escape bindings retained under the matched Spend refusal's context. -/
  refusalBindings : List RefusalBinding := []
  records : List Family := []
  journal : List Partial := []
  retired : List Mask := []
  cohort : Option (List Nat) := none
  generation : Nat := 0
  reserved : List Partial := []
  reservedMasks : List Shape := []
  scanReservation : Nat := 0
  usage : Footprint := {}
  journalFault : Bool := false
  retirementFault : Bool := false
  deriving DecidableEq, Repr

def History.material (h : History) : List Family := h.records.filter (h.selected.contains ·.id)

def History.masked (h : History) (f : Family) : Bool := h.retired.any (·.envelope == f.envelope)

def Footprint.add (a b : Footprint) : Footprint :=
  ⟨a.records + b.records, a.inputs + b.inputs, a.entries + b.entries,
    a.edges + b.edges, a.bytes + b.bytes⟩

/-- The reserved footprint is supplied by the storage owner; recording a journal row never
allocates another slot. -/
@[req "STO-7"]
def reserve (h : History) (rows : List Partial) (masks : List Shape) (cost : Footprint) : Option History :=
  let used := h.usage.add cost
  if !h.journalFault && withinHistory used && rows.length + masks.length ≤ cost.bytes then
    some { h with usage := used, reserved := (h.reserved ++ rows).eraseDups,
                  reservedMasks := (h.reservedMasks ++ masks).eraseDups, generation := h.generation + 1 }
  else none

/-- Public storage admission reserves a reusable range buffer independently of a certificate,
exposure bit, or retirement outcome. A later certificate does not increase it. -/
@[req "STO-7"]
def reserveScan (h : History) (bytes : Nat) : Option History :=
  if bytes ≤ h.scanReservation then some h
  else (reserve h [] [] { bytes := bytes - h.scanReservation }).map fun next =>
    { next with scanReservation := bytes }

@[req "DUR-10"]
def select (h : History) (id : Nat) : History :=
  { h with selected := (h.selected ++ [id]).eraseDups, generation := h.generation + 1 }

/-- Charge one record and its actual references. Byte size beyond these occupied slots is
checked by the storage owner before this transition. -/
def Family.recordCharge (f : Family) : Footprint :=
  ⟨1, f.claims.length, f.variants.length, 0, 1 + f.claims.length + f.variants.length⟩

def Family.fitsRecord (f : Family) (cost : Footprint) : Bool :=
  let actual := f.recordCharge
  actual.records ≤ cost.records && actual.inputs ≤ cost.inputs && actual.entries ≤ cost.entries &&
    actual.bytes ≤ cost.bytes

@[req "SPN-32"]
def materialize (h : History) (f : Family) : Option History :=
  if h.records.contains f then some h
  else if h.journalFault || !withinHistory h.usage ||
      f.claims.map (·.1) != f.envelope.inputs || h.records.length ≥ 4096 ||
      (h.records.map (·.claims.length)).sum + f.claims.length > 262144 then none
  else (h.pendingRecords.find? fun (id, cost) => id == f.id && f.fitsRecord cost).map fun slot =>
    { h with
      pendingRecords := h.pendingRecords.erase slot
      records := h.records ++ [f]
      reservedMasks := (h.reservedMasks ++ [f.envelope]).eraseDups
      generation := h.generation + 1 }

private def reserveId (h : History) (fresh : Unit → Nat) : History × Nat :=
  let id := fresh ()
  ({ h with reservedIds := (h.reservedIds ++ [id]).eraseDups }, id)

private def reserveSelectionId (h : History) (fresh : Unit → Nat) : History × Nat :=
  let (h, id) := reserveId h fresh
  ({ h with reservedSelection := (h.reservedSelection ++ [id]).eraseDups }, id)

/-- Cached Spend refusal already has its evaluation result. Reserve only the incoming
Escape binding and selection slot before computing its id for retained history. -/
@[req "SPN-23"]
def prepareBinding (h : History) (bytes : Nat) (fresh : Unit → Nat) : Option (History × Nat) :=
  (reserve h [] [] { bytes := max 1 bytes }).map (reserveSelectionId · fresh)

structure FreshMaterial where
  claims : List Coin
  variants : List Tx

def Family.freshMaterial (f : Family) : FreshMaterial := ⟨f.claims, f.variants⟩

private def memberCharge (m : FreshMaterial) (rowCount records : Nat) (masks : List Shape)
    (cost : Footprint) : Footprint :=
  let inputs := max m.claims.length cost.inputs
  let entries := max m.variants.length cost.entries
  let slots := max rowCount (m.variants.map (·.shape.inputs.length)).sum
  { cost with records, inputs := if records == 0 then 0 else inputs, entries,
              bytes := max (records + inputs + entries + slots + masks.length) cost.bytes }

/-- The decoded material is available before computing its commitment. The ingress owner also
supplies the worst-case footprint for actual bytes, lineage and future obligations. -/
def freshCharge (m : FreshMaterial) (rowCount : Nat) (masks : List Shape) (cost : Footprint) : Footprint :=
  memberCharge m rowCount (max 1 cost.records) masks cost

private def reserveFresh (h : History) (masks : List Shape) (charged : Footprint) : Option History :=
  reserve h [] masks charged

private def bindFreshRows (h : History) (id : Nat) (rows : List (Nat → Partial)) : History :=
  let exact := rows.map fun row => { row id with commitment := id }
  { h with reserved := (h.reserved ++ exact).eraseDups }

/-- Reserve the full checked request footprint before computing the commitment or supplying
its exact rows. The decoded variants determine a lower bound on future journal slots. -/
@[req "SPN-23"]
def prepareFresh (h : History) (m : FreshMaterial) (rows : List (Nat → Partial))
    (masks : List Shape) (cost : Footprint) (fresh : Unit → Nat) : Option (History × Nat) :=
  let charged := freshCharge m rows.length masks cost
  (reserveFresh h masks charged).map fun reserved =>
    let (bound, id) := reserveSelectionId reserved fresh
    ({ bindFreshRows bound id rows with pendingRecords := bound.pendingRecords ++ [(id, charged)] }, id)

@[req "SPN-23"]
theorem fresh_capacity_refuses (h : History) (m : FreshMaterial) (rows : List (Nat → Partial)) (masks : List Shape)
    (cost : Footprint)
    (fresh : Unit → Nat)
    (full : withinHistory (h.usage.add (freshCharge m rows.length masks cost)) = false) :
    prepareFresh h m rows masks cost fresh = none := by simp [prepareFresh, reserveFresh, reserve, full]

/-- A decoded member's complete storage bound and the deferred bindings for its canonical
`CHN-24` commitment and exact journal rows. The Escape member's variants include its ladder. -/
structure FreshMember where
  material : FreshMaterial
  rows : List (Nat → Partial)
  cost : Footprint
  commitment : Unit → Nat

/-- Reserve both decoded members in a single admission before binding either id to history.
Both contribute journal, byte, variant and lineage obligations. The Escape owns the accounting
record, its input references and the selection slot. Equal bindings still go to the ordered
ingress gates. -/
@[req "SPN-23"]
def prepareFreshPair (h : History) (spend escape : FreshMember) (masks : List Shape) :
    Option (History × (Nat × Nat)) := do
  let spendCost := memberCharge spend.material spend.rows.length 0 [] spend.cost
  let escapeCost := memberCharge escape.material escape.rows.length 1 masks escape.cost
  let reserved ← reserveFresh h masks (spendCost.add escapeCost)
  let (withSpend, sp) := reserveId reserved spend.commitment
  let (bound, es) := reserveSelectionId withSpend escape.commitment
  let exact := bindFreshRows (bindFreshRows bound sp spend.rows) es escape.rows
  some ({ exact with pendingRecords := exact.pendingRecords ++ [(es, escapeCost)] }, (sp, es))

/-- The failure signal is for an unexpected failure of the history machinery. An ordinary
capacity refusal returns none at its admission gate and does not invoke this transition. -/
@[req "DUR-29"]
def bookkeepingFailed (h : History) : History :=
  if h.journalFault then h else { h with journalFault := true, generation := h.generation + 1 }

@[req "DUR-22"]
def countable (h : History) (f : Family) : Bool :=
  !h.masked f || h.journal.any (fun p => f.contains p.tx)

@[req "DUR-22"]
theorem rebirth_keeps_history {h next : History} {f : Family} (ok : materialize h f = some next) :
    h.records ⊆ next.records ∧ next.journal = h.journal ∧ next.retired = h.retired ∧
    next.cohort = h.cohort ∧ h.reserved ⊆ next.reserved ∧ next.selected = h.selected := by
  unfold materialize at ok
  split at ok
  · cases ok
    simp
  · split at ok
    · contradiction
    · cases found : h.pendingRecords.find? (fun (id, cost) => id == f.id && f.fitsRecord cost) with
      | none => simp [found] at ok
      | some slot =>
        simp only [found, Option.map_some, Option.some.injEq] at ok
        subst next
        exact ⟨fun _ hr => List.mem_append_left _ hr, rfl, rfl, rfl, List.Subset.refl _, rfl⟩

@[req "DUR-10"]
def cohortAt (rule : CohortRule) (h : History) : List Nat :=
  match rule with
  | .checkedMaterial => h.material.map (·.id)
  | .selectedIds => h.selected

structure Attempt where
  view : View
  history : History
  target : Family
  paths : Nat → List (List Tx)

def Attempt.ancestors (a : Attempt) (f : Family) : List Tx :=
  a.view.ancestors f (a.paths f.id)

def edgeCount (txs : List Tx) : Nat := (txs.map (·.shape.inputs.length)).sum

@[req "STO-7"]
def Attempt.comparisons (a : Attempt) : Nat :=
  let left := edgeCount (a.ancestors a.target)
  (a.history.material.map fun f =>
    let right := edgeCount (a.ancestors f)
    left * f.envelope.inputs.length + right * a.target.envelope.inputs.length + left * right).sum

@[req "DUR-22"]
def Attempt.compatible (a : Attempt) (f : Family) : Bool :=
  countable a.history f &&
    !(a.comparisons ≤ 1000000 && exclude a.target f (a.ancestors a.target) (a.ancestors f))

def Attempt.claims (a : Attempt) : List Coin :=
  a.target.claims ++ (a.history.material.filter a.compatible).flatMap Family.claims

def Attempt.grounds (a : Attempt) : List Coin :=
  a.view.grounds (a.history.material.flatMap a.ancestors ++ a.ancestors a.target)

def Attempt.exclusions (a : Attempt) : List Outpoint :=
  ((a.history.material.flatMap Family.variants).flatMap
    (trustedOutput a.grounds)) ++
  ((a.ancestors a.target).filter a.view.present).flatMap (·.shape.inputs)

def Attempt.counted (a : Attempt) : List Outpoint := (a.claims.map (·.1)).eraseDups

def Attempt.value (a : Attempt) (o : Outpoint) : Nat :=
  ((a.claims.find? (·.1 == o)).map (·.2)).getD 0

def Attempt.consistent (a : Attempt) : Bool :=
  a.target.claims.all (groundedValue a.grounds) &&
    a.claims.all (agrees (a.history.records.flatMap Family.claims ++ a.claims ++ a.grounds))

def Attempt.liveRemainder (a : Attempt) : List Coin :=
  a.view.live.filter fun c => !a.counted.contains c.1 && !a.exclusions.contains c.1

@[req "DUR-22"]
def denominatorAt (a : Attempt) : Option Nat :=
  if !a.consistent then none
  else
    let denominator := (a.counted.map a.value).sum + sumValues a.liveRemainder
    if denominator == 0 then none else some denominator

@[req "DUR-22"]
theorem counted_precedes_exclusions {a : Attempt} {c : Coin} (h : c ∈ a.claims) : c.1 ∈ a.counted := by
  simp only [Attempt.counted, List.mem_eraseDups, List.mem_map]
  exact ⟨c, h, rfl⟩

@[req "DUR-22"]
theorem live_value_preserved {a : Attempt} {c : Coin} (live : c ∈ a.view.live)
    (uncounted : c.1 ∉ a.counted) (unexcluded : c.1 ∉ a.exclusions) : c ∈ a.liveRemainder := by
  simp [Attempt.liveRemainder, live, uncounted, unexcluded]

private theorem checked_denominator {a : Attempt} {d : Nat} (h : denominatorAt a = some d) :
    a.consistent = true ∧ (a.counted.map a.value).sum ≤ d := by
  unfold denominatorAt at h
  split at h
  · contradiction
  · rename_i hc
    dsimp only at h
    split at h
    · contradiction
    · cases h
      exact ⟨by simpa using hc, Nat.le_add_right (a.counted.map a.value).sum (sumValues a.liveRemainder)⟩

private theorem checked_value {a : Attempt} {c : Coin} (consistent : a.consistent = true)
    (claim : c ∈ a.claims) : a.value c.1 = c.2 := by
  unfold Attempt.value
  cases h : a.claims.find? (·.1 == c.1) with
  | none => exact False.elim ((List.find?_eq_none.mp h) c claim (by simp))
  | some d =>
    have hd := List.mem_of_find?_eq_some h
    have ho : d.1 = c.1 := by simpa using List.find?_some h
    have hc : agrees (a.history.records.flatMap Family.claims ++ a.claims ++ a.grounds) c = true := by
      have all := (Bool.and_eq_true_iff.mp consistent).2
      exact List.all_eq_true.mp all c claim
    have matchValue := List.all_eq_true.mp hc d (by simp [hd])
    simpa [ho] using matchValue

private theorem subset_value_sum (value : Outpoint → Nat) {left right : List Outpoint}
    (nodup : left.Nodup) (subset : left ⊆ right) :
    (left.map value).sum ≤ (right.map value).sum := by
  induction left generalizing right with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp nodup
    have has := subset (List.mem_cons_self ..)
    have htail := ih hxs (right := right.erase x) (fun y hy =>
      (List.mem_erase_of_ne (fun eq : y = x => hx (eq ▸ hy))).mpr
        (subset (List.mem_cons_of_mem _ hy)))
    rw [((List.perm_cons_erase has).map value).sum_nat]
    simpa using Nat.add_le_add_left htail (value x)

@[req "DUR-22"]
theorem input_floor {a : Attempt} {d : Nat} {inputs : List Coin}
    (ok : denominatorAt a = some d) (nodup : (inputs.map (·.1)).Nodup)
    (included : inputs ⊆ a.claims) : sumValues inputs ≤ d := by
  obtain ⟨hc, hle⟩ := checked_denominator ok
  have eq : inputs.map (fun c => a.value c.1) = inputs.map (·.2) :=
    List.map_congr_left fun c hm => checked_value hc (included hm)
  have mono := subset_value_sum a.value nodup (right := a.counted) (by
    intro o ho
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp ho
    exact counted_precedes_exclusions (included hm))
  exact Nat.le_trans (by simpa [sumValues, List.map_map, Function.comp_def, eq] using mono) hle

@[req "DUR-22"]
theorem own_input_floor {a : Attempt} {d : Nat} (ok : denominatorAt a = some d)
    (nodup : (a.target.claims.map (·.1)).Nodup) : sumValues a.target.claims ≤ d :=
  input_floor ok nodup (fun _ hc => List.mem_append_left _ hc)

structure ViewStamp where
  tip : Chain.Anchor
  sequence : Nat
  ledger : Nat
  registry : Nat
  lineage : Nat
  selection : Nat
  deriving DecidableEq, Repr

structure OrdinaryPermit where
  /-- Applicable backend observation and ordinary registry generation for these rows. -/
  view : Chain.Anchor × Nat × Nat
  rows : List Partial
  deriving DecidableEq, Repr

structure Permit where
  stamp : ViewStamp
  rows : List Partial
  ordinary : Option OrdinaryPermit := none
  deriving DecidableEq, Repr

def controlled (rule : ClawbackRule) (role : Role) : Bool :=
  role == .automatic || (role == .clawback && rule == .coverageControlled)

@[req "DUR-29"]
def Attempt.currentView (a : Attempt) (checked now : ViewStamp) : Bool :=
  checked == now && now.ledger == a.history.generation && now.tip == a.view.chain &&
    now.sequence == a.view.sequence

@[req "DUR-24"]
def Attempt.ready (a : Attempt) (tx : Tx) (pct : Nat) : Bool :=
  !a.history.retirementFault && a.history.material.contains a.target && a.target.contains tx &&
    tx.signedInputs == a.target.claims && !a.history.masked a.target &&
    (denominatorAt a).any (fun d => covers tx.delivered d pct)

/-- Role-specific eligibility is supplied by the release owner. The history fence additionally
checks exact identity, a current permit and one pre-reserved slot per authorization row. -/
@[req "DUR-29"]
def authorize (rule : ClawbackRule) (cohortRule : CohortRule) (a : Attempt)
    (permit : Permit) (now : ViewStamp) (p : Partial) (pct : Nat) (roleEligible : Bool) :
    Option History :=
  let h := a.history
  if !roleEligible || h.journalFault || !p.bound || !permit.rows.contains p || !h.reserved.contains p then none
  else if controlled rule p.role &&
      !(p.commitment == a.target.id && a.currentView permit.stamp now && a.ready p.tx pct) then none
  else some { h with
    journal := if h.journal.contains p then h.journal else p :: h.journal
    cohort := if p.role == .automatic then h.cohort.or (some (cohortAt cohortRule h)) else h.cohort
    generation := h.generation + (if h.journal.contains p then 0 else 1) }

@[req "DUR-29"]
theorem reserve_before_egress {r : ClawbackRule} {c : CohortRule} {a : Attempt} {permit : Permit}
    {stamp : ViewStamp} {p : Partial} {pct : Nat} {roles : Bool} {next : History}
    (ok : authorize r c a permit stamp p pct roles = some next) :
    p ∈ a.history.reserved ∧ p ∈ next.journal ∧ a.history.journal ⊆ next.journal ∧
      a.history.retired = next.retired ∧ a.history.usage = next.usage := by
  unfold authorize at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i hr
    split at ok
    · contradiction
    · have reserved : p ∈ a.history.reserved := by simpa using (by
          intro h
          apply hr
          simp [h]
          : ¬ p ∉ a.history.reserved)
      cases ok
      refine ⟨reserved, ?_, ?_, rfl, rfl⟩
      · by_cases recorded : p ∈ a.history.journal <;> simp [recorded]
      · intro row old
        split
        · exact old
        · exact List.mem_cons_of_mem _ old

@[req "DUR-10"]
theorem first_automatic_cohort {c : CohortRule} {a : Attempt} {permit : Permit} {now : ViewStamp}
    {p : Partial} {pct : Nat} {next : History}
    (ok : authorize .coverageExempt c a permit now p pct true = some next)
    (auto : p.role = .automatic) (before : a.history.cohort = none) :
    next.cohort = some (cohortAt c a.history) := by
  unfold authorize at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      simp [auto, before]

/-- Certificate bytes in one view, checked before an atomic retirement commit. The block-local
inclusion premise belongs to the existing confirming-block operation. -/
structure Evidence where
  spender : Tx
  reply : Retirement.Confirmation
  scan : Watchtower.Scan
  parent : Option Chain.Hash
  view : Chain.View

@[req "WTC-10"]
def Attempt.scanBytes (a : Attempt) : Nat :=
  if a.history.usage.bytes ≤ historyByteCap then min a.history.scanReservation a.history.usage.bytes else 0

@[req "WTC-10"]
def Attempt.retirementPass (a : Attempt) : Retirement.Pass :=
  Retirement.start a.scanBytes (a.view.authorized.map (·.txid))

@[req "WTC-10"]
structure RetirementLook where
  view : View
  stamp : ViewStamp
  confirm : Nat → Option Retirement.Confirmation
  read : Chain.Height → Nat → Option Retirement.RangeRead
  coherent : Bool

def RetirementLook.plan (look : RetirementLook) : Retirement.Look :=
  ⟨look.view.chain, look.view.authorized.map (·.txid), look.confirm, look.read,
    look.coherent && look.stamp.tip == look.view.chain && look.stamp.sequence == look.view.sequence⟩

/-- Only the pass driver can supply the reads and name the accepted whole observation. -/
structure RetirementPreflight where
  private mk ::
  reads : Retirement.Result
  accepted : Option (ViewStamp × List Tx)

@[req "WTC-10"]
def Attempt.retirementLook (a : Attempt) (stamp : ViewStamp) (confirm : Nat → Option Retirement.Confirmation)
    (read : Chain.Height → Nat → Option Retirement.RangeRead) (coherent : Bool) : RetirementLook :=
  ⟨a.view, stamp, confirm, read, coherent⟩

@[req "WTC-10"]
def Attempt.observeRetirement (a : Attempt) (stamp : ViewStamp) (confirm : Nat → Option Retirement.Confirmation)
    (read : Chain.Height → Nat → Option Retirement.RangeRead) (coherent : Bool)
    (retry : Option RetirementLook) : RetirementPreflight :=
  let first := a.retirementLook stamp confirm read coherent
  let reads := Retirement.drive a.retirementPass first.plan (retry.map RetirementLook.plan)
  let observed := if reads.retry.isSome then retry else some first
  ⟨reads, reads.acceptedTip.bind fun _ => observed.map fun look => (look.stamp, look.view.authorized)⟩

/-- Match the certificate to the observed fields and check the captured scan itself. -/
def Evidence.fromRead (proof : Evidence) (pass : Retirement.Pass) (row : Retirement.Observed) : Bool :=
  row.txid == proof.reply.txid && row.evidence.any fun (reply, range) =>
    reply == proof.reply && range.parent == proof.parent &&
      range.scan.blocks == proof.scan.blocks && range.scan.spends == proof.scan.spends &&
      range.scan.after.tip == proof.scan.after.tip &&
      Retirement.planRange pass proof.view.tip.height reply == some range.scan.blocks.length &&
      Retirement.linkedTo (Retirement.rangeRoom pass.bytes) proof.view range.parent reply range.scan

/-- Check the accepted range at commit, including its exact length and named-tip links. -/
@[req "WTC-10"]
def Attempt.checkedRetirementLink (a : Attempt) (preflight : RetirementPreflight) (proof : Evidence)
    (now : ViewStamp) : Bool :=
  let reads := preflight.reads
  preflight.accepted == some (now, a.view.authorized) &&
    reads.pass.bytes ≤ a.scanBytes &&
    reads.accepted.any (proof.fromRead reads.pass)

private theorem Attempt.checkedRetirementRange {a : Attempt} {preflight : RetirementPreflight}
    {proof : Evidence} {now : ViewStamp} (ok : a.checkedRetirementLink preflight proof now = true) :
    ∃ row ∈ preflight.reads.accepted, ∃ range : Retirement.RangeRead,
      row.evidence = some (proof.reply, range) ∧ range.scan.blocks = proof.scan.blocks ∧
      Retirement.linkedTo (Retirement.rangeRoom preflight.reads.pass.bytes)
        proof.view range.parent proof.reply range.scan = true := by
  have rows := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨row, member, matched⟩ := List.any_eq_true.mp rows
  have observed := (Bool.and_eq_true_iff.mp matched).2
  cases returned : row.evidence with
  | none => simp [returned] at observed
  | some evidence =>
    obtain ⟨reply, range⟩ := evidence
    simp only [returned, Option.any, Bool.and_eq_true, beq_iff_eq] at observed
    obtain ⟨⟨⟨⟨⟨⟨rfl, _⟩, blocks⟩, _⟩, _⟩, _⟩, linked⟩ := observed
    exact ⟨row, member, range, returned, blocks, linked⟩

@[req "DUR-22"]
def retire (rule : Retirement.Boundary) (a : Attempt) (pass : RetirementPreflight) (proof : Evidence) (checked : ViewStamp)
    (now : ViewStamp) : Option History :=
  let h := a.history
  let f := a.target
  if a.currentView checked now && proof.view.tip == a.view.chain &&
      a.view.authorized.contains proof.spender && proof.spender.txid == proof.reply.txid &&
      !f.contains proof.spender && shares f.envelope.inputs proof.spender.shape.inputs &&
      h.material.contains f && h.reservedMasks.contains f.envelope &&
      !h.masked f && !(h.journal.any (fun p => f.contains p.tx)) &&
      a.checkedRetirementLink pass proof now &&
      Retirement.deepEnough rule proof.view.tip.height proof.reply.block.height then
    some { h with retired := ⟨f.envelope, proof.spender.txid, proof.reply.block, proof.view.tip⟩ :: h.retired,
                  generation := h.generation + 1 }
  else none

@[req "DUR-22"]
def retireCurrent := retire Retirement.current

@[req "DUR-22"]
theorem retired_alias_fence {rule : ClawbackRule} {cohortRule : CohortRule} {a : Attempt}
    {permit : Permit} {now : ViewStamp} {p : Partial} {pct : Nat} {roles : Bool}
    (masked : a.history.masked a.target = true) (automatic : p.role = .automatic) :
    authorize rule cohortRule a permit now p pct roles = none := by
  simp [authorize, controlled, Attempt.ready, automatic, masked]

@[req "DUR-36"]
theorem clawback_restores {cohortRule : CohortRule} {a : Attempt} {permit : Permit}
    {now : ViewStamp} {p : Partial} {pct : Nat} {roles : Bool} {next : History} {f : Family}
    (ok : authorize .coverageExempt cohortRule a permit now p pct roles = some next)
    (_role : p.role = .clawback)
    (belongs : f.contains p.tx = true) :
    countable next f = true ∧ next.masked f = a.history.masked f := by
  obtain ⟨_, hj, _, hr, _⟩ := reserve_before_egress ok
  have shown : next.journal.any (fun row => f.contains row.tx) = true :=
    List.any_eq_true.mpr ⟨p, hj, belongs⟩
  simp [countable, shown, History.masked, hr]

@[req "DUR-22"]
theorem retire_refuses_exposed {r : Retirement.Boundary} {a : Attempt} {cert : Evidence}
    {pass : RetirementPreflight} {checked now : ViewStamp} {p : Partial} (exposed : p ∈ a.history.journal)
    (belongs : a.target.contains p.tx = true) : retire r a pass cert checked now = none := by
  have shown : a.history.journal.any (fun row => a.target.contains row.tx) = true :=
    List.any_eq_true.mpr ⟨p, exposed, belongs⟩
  simp [retire, shown]

@[req "DUR-22"]
theorem retire_keeps_authority {r : Retirement.Boundary} {a : Attempt} {cert : Evidence}
    {pass : RetirementPreflight} {checked now : ViewStamp} {next : History} (ok : retire r a pass cert checked now = some next) :
    next.journal = a.history.journal ∧ a.history.retired ⊆ next.retired ∧ next.usage = a.history.usage := by
  unfold retire at ok
  dsimp only at ok
  split at ok
  · cases ok
    simp [List.subset_cons_of_subset]
  · contradiction

/-- The candidate enumeration is a separate work bound. Exhaustion here cannot change the
accounting records or their denominator. -/
@[req "WTC-10"]
def retirementCandidates (txids : List Nat) : List Nat := Retirement.candidates txids

@[req "WTC-10"]
theorem retirement_candidates_bounded (txids : List Nat) :
    (retirementCandidates txids).length ≤ 256 := by
  simpa [retirementCandidates, Retirement.candidates, Retirement.candidateCap] using
    Nat.min_le_left 256 txids.eraseDups.length

/-- Ancestry uses the checked range captured by the pass. The authentication premise covers
the certificate blocks, which the successful commit matched to that range. -/
@[req "DUR-22"]
theorem retired_spender_survives {a : Attempt} {cert : Evidence} {checked now : ViewStamp}
    {pass : RetirementPreflight} {next : History} {future : Chain.View} {included : Chain.Hash → Nat → Prop}
    (retired : retire .inclusiveTen a pass cert checked now = some next)
    (authenticated : Retirement.Authentic cert.view cert.scan.blocks)
    (activeTip : cert.view.activeAt cert.view.tip.height = some cert.view.tip.hash)
    (inBlock : included cert.reply.block.hash cert.reply.txid)
    (retainedPrefix : ∀ k, k ≤ cert.view.tip.height - 9 → future.activeAt k = cert.view.activeAt k) :
    ∃ b, future.activeAt cert.reply.block.height = some b ∧ included b cert.spender.txid := by
  unfold retire at retired
  dsimp only at retired
  split at retired
  · rename_i guard
    simp only [Bool.and_eq_true, beq_iff_eq] at guard
    have same : cert.spender.txid = cert.reply.txid := guard.1.1.1.1.1.1.1.1.2
    rw [same]
    obtain ⟨_, _, _, _, blocks, linked⟩ := Attempt.checkedRetirementRange guard.1.2
    exact Retirement.t10_preserves_transaction linked (by rwa [blocks]) activeTip inBlock guard.2 retainedPrefix
  · contradiction

/-- Missing observations do not prove removal. The caller supplies a coherent checked view
after reconciling anchor observations. No retirement removes journal or mask rows. -/
@[req "DUR-22"]
def observeAnchor (h : History) (mask : Mask) (active : Option Chain.Hash) (tip : Chain.Anchor) : History :=
  if h.retired.contains mask && (tip.height < mask.block.height || active.any (· != mask.block.hash)) then
    { h with retirementFault := true, generation := h.generation + 1 }
  else h

@[req "DUR-22"]
theorem observed_removal_latches {h : History} {mask : Mask} {hash : Chain.Hash} {tip : Chain.Anchor}
    (stored : mask ∈ h.retired) (removed : hash ≠ mask.block.hash) :
    (observeAnchor h mask (some hash) tip).retirementFault = true ∧
      (observeAnchor h mask (some hash) tip).retired = h.retired ∧
      (observeAnchor h mask (some hash) tip).journal = h.journal := by
  simp [observeAnchor, stored, removed]

@[req "STO-7"]
theorem history_capacity_uniform {first second : History} (same : first.usage = second.usage) :
    withinHistory first.usage = withinHistory second.usage := congrArg withinHistory same

@[req "DUR-36"]
theorem clawback_result {first second : Attempt} {lease₁ lease₂ : Permit} {now₁ now₂ : ViewStamp}
    {p : Partial} {pct : Nat} {cohort : CohortRule} {eligible : Bool}
    (role : p.role = .clawback) (reserved : first.history.reserved = second.history.reserved)
    (sameFault : first.history.journalFault = second.history.journalFault) (sameRows : lease₁.rows = lease₂.rows) :
    (authorize .coverageExempt cohort first lease₁ now₁ p pct eligible).isSome =
      (authorize .coverageExempt cohort second lease₂ now₂ p pct eligible).isSome := by
  simp only [authorize, controlled, role, reserved, sameFault, sameRows]
  split <;> rfl

@[req "DUR-24"]
theorem controlled_coverage {r : ClawbackRule} {c : CohortRule} {a : Attempt} {permit : Permit}
    {stamp : ViewStamp} {p : Partial} {pct : Nat} {roles : Bool} {next : History}
    (ok : authorize r c a permit stamp p pct roles = some next) (ctl : controlled r p.role = true) :
    a.target.contains p.tx = true ∧ p.tx.signedInputs = a.target.claims ∧
      a.history.masked a.target = false ∧ ∃ d, denominatorAt a = some d ∧ covers p.tx.delivered d pct = true := by
  unfold authorize at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i h
      have guard : (p.commitment == a.target.id && a.currentView permit.stamp stamp && a.ready p.tx pct) = true := by
        cases ready : (p.commitment == a.target.id && a.currentView permit.stamp stamp && a.ready p.tx pct) <;> simp_all
      simp only [Bool.and_eq_true, Attempt.ready, beq_iff_eq] at guard
      obtain ⟨_, ⟨⟨⟨⟨⟨_, _⟩, belongs⟩, values⟩, unmasked⟩, coverage⟩⟩ := guard
      refine ⟨belongs, values, by simpa using unmasked, ?_⟩
      cases den : denominatorAt a with
      | none => simp [den] at coverage
      | some d => exact ⟨d, rfl, by simpa [den] using coverage⟩

@[req "DUR-28"]
theorem compatible_input_floor {a : Attempt} {f : Family} {d : Nat}
    (ok : denominatorAt a = some d) (material : f ∈ a.history.material)
    (matchable : a.compatible f = true) (nodup : ((a.target.claims ++ f.claims).map (·.1)).Nodup) :
    sumValues a.target.claims + sumValues f.claims ≤ d := by
  have hf : f ∈ a.history.material.filter a.compatible := List.mem_filter.mpr ⟨material, matchable⟩
  have rest : a.target.claims ++ f.claims ⊆ a.claims := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, h⟩)
  simpa [sumValues] using input_floor ok nodup rest

/-- A branch containing a child must contain the exact transaction named by the child's input.
The creator map and exact txid binding are consensus correspondence premises of this layer. -/
def ParentClosed (v : View) (branch : List Tx) : Prop :=
  ∀ child ∈ branch, ∀ parent ∈ v.authorized,
    (∃ o ∈ child.shape.inputs, v.creator o = parent.txid) → parent ∈ branch

private theorem path_in_branch {v : View} {branch : List Tx} (closed : ParentClosed v branch)
    {root : Tx} (rootMem : root ∈ branch) {chain : List Tx}
    (links : path v.creator v.authorized root.shape chain = true) : chain ⊆ branch := by
  induction chain generalizing root with
  | nil => simp
  | cons p rest ih =>
    simp only [path, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at links
    have hp := closed root rootMem p (by simpa using links.1.1) links.1.2
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hp
    · exact ih hp links.2 ht

private theorem ancestors_in_branch {a : Attempt} {f : Family} {branch : List Tx} {root : Tx}
    (closed : ParentClosed a.view branch) (belongs : f.contains root = true)
    (rootMem : root ∈ branch) : a.ancestors f ⊆ branch := by
  intro tx hm
  unfold Attempt.ancestors View.ancestors at hm
  dsimp only at hm
  split at hm
  · simp only [List.mem_flatten, List.mem_filter] at hm
    obtain ⟨links, ⟨_, checked⟩, ht⟩ := hm
    have shape : f.envelope = root.shape := by simpa [Family.contains] using belongs
    rw [shape] at checked
    exact path_in_branch closed rootMem checked ht
  · simp at hm

@[req "DUR-22"]
theorem co_confirmable_not_excluded {a : Attempt} {f : Family} {branch : List Tx} {left right : Tx}
    (belongs₁ : a.target.contains left = true) (belongs₂ : f.contains right = true)
    (closed : ParentClosed a.view branch)
    (identity : ∀ x ∈ branch, ∀ y ∈ branch, x.txid = y.txid → x.shape = y.shape)
    (valid : CanCoConfirm branch left right) :
    exclude a.target f (a.ancestors a.target) (a.ancestors f) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact conflict_sound h belongs₁ belongs₂
    (ancestors_in_branch closed belongs₁ valid.1) (ancestors_in_branch closed belongs₂ valid.2.1) identity valid

@[req "DUR-28"]
theorem one_node_controlled {a b : Attempt} {pa pb : Partial} {p₁ p₂ : Permit} {s₁ s₂ : ViewStamp}
    {first second : History} {pct : Nat} {branch : List Tx}
    (releasedA : authorize .coverageExempt .checkedMaterial a p₁ s₁ pa pct true = some first)
    (releasedB : authorize .coverageExempt .checkedMaterial b p₂ s₂ pb pct true = some second)
    (autoA : pa.role = .automatic) (autoB : pb.role = .automatic)
    (retainedA : a.target ∈ b.history.material) (retainedB : b.target ∈ a.history.material)
    (masksGrow : a.history.retired ⊆ b.history.retired) (journalGrows : first.journal ⊆ b.history.journal)
    (closedA : ParentClosed a.view branch) (closedB : ParentClosed b.view branch)
    (identity : ∀ x ∈ branch, ∀ y ∈ branch, x.txid = y.txid → x.shape = y.shape)
    (valid : CanCoConfirm branch pa.tx pb.tx) (distinct : pa.tx.txid ≠ pb.tx.txid)
    (inputsA : (pa.tx.signedInputs.map (·.1)) = pa.tx.shape.inputs)
    (inputsB : (pb.tx.signedInputs.map (·.1)) = pb.tx.shape.inputs)
    (nodupA : pa.tx.shape.inputs.Nodup) (nodupB : pb.tx.shape.inputs.Nodup)
    (pctFloor : Coverage.floorPct ≤ pct)
    (positive : 0 < sumValues pa.tx.signedInputs + sumValues pb.tx.signedInputs)
    (conservation : pa.tx.delivered + pb.tx.delivered ≤ sumValues pa.tx.signedInputs + sumValues pb.tx.signedInputs) : False := by
  obtain ⟨hasA, valuesA, _, ⟨d₁, hd₁, coverA⟩⟩ := controlled_coverage releasedA (by simp [controlled, autoA])
  obtain ⟨hasB, valuesB, maskB, ⟨d₂, hd₂, coverB⟩⟩ := controlled_coverage releasedB (by simp [controlled, autoB])
  have maskBefore : a.history.masked b.target = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨m, hm, same⟩ := List.any_eq_true.mp h
    have invalid : b.history.masked b.target = true := List.any_eq_true.mpr ⟨m, masksGrow hm, same⟩
    simp [maskB] at invalid
  have countedB : countable a.history b.target = true := by simp [countable, maskBefore]
  have em := (reserve_before_egress releasedA).2.1
  have countedA : countable b.history a.target = true := by
    have h : b.history.journal.any (fun p => a.target.contains p.tx) = true :=
      List.any_eq_true.mpr ⟨pa, journalGrows em, hasA⟩
    simp [countable, h]
  have validSwap : CanCoConfirm branch pb.tx pa.tx := ⟨valid.2.1, valid.1, valid.2.2⟩
  have compatibleA : a.compatible b.target = true := by
    simp [Attempt.compatible, countedB, co_confirmable_not_excluded hasA hasB closedA identity valid]
  have compatibleB : b.compatible a.target = true := by
    simp [Attempt.compatible, countedA, co_confirmable_not_excluded hasB hasA closedB identity validSwap]
  have di : ∀ o, o ∈ pa.tx.shape.inputs → o ∈ pb.tx.shape.inputs → False :=
    fun o ha hb => distinct (valid.2.2 _ valid.1 _ valid.2.1 o ha hb)
  have noA : ((a.target.claims ++ b.target.claims).map (·.1)).Nodup := by
    rw [← valuesA, ← valuesB, List.map_append, inputsA, inputsB, List.nodup_append]
    exact ⟨nodupA, nodupB, fun o ha _ hb eq => di o ha (eq ▸ hb)⟩
  have noB : ((b.target.claims ++ a.target.claims).map (·.1)).Nodup := by
    rw [← valuesA, ← valuesB, List.map_append, inputsA, inputsB, List.nodup_append]
    exact ⟨nodupB, nodupA, fun o hb _ ha eq => di o (eq ▸ ha) hb⟩
  have floorA := compatible_input_floor hd₁ retainedB compatibleA noA
  have floorB := compatible_input_floor hd₂ retainedA compatibleB noB
  rw [← valuesA, ← valuesB] at floorA floorB
  exact Coverage.floor_single_sweep _ _ _ _ _ _ positive pctFloor conservation floorA
    (by simpa [Nat.add_comm] using floorB) coverA coverB

/-- What a finite intervening run must retain to reuse a prior cohort and authority. -/
structure History.Keeps (before after : History) : Prop where
  material : before.material ⊆ after.material
  journal : before.journal ⊆ after.journal
  masks : before.retired ⊆ after.retired
  cohort : ∀ ids, before.cohort = some ids → after.cohort = some ids

theorem History.Keeps.refl (h : History) : h.Keeps h :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, fun _ h => h⟩

theorem History.Keeps.trans {a b c : History} (first : a.Keeps b) (second : b.Keeps c) : a.Keeps c :=
  ⟨List.Subset.trans first.material second.material, List.Subset.trans first.journal second.journal,
    List.Subset.trans first.masks second.masks, fun ids on => second.cohort ids (first.cohort ids on)⟩

@[req "DUR-10"]
theorem select_keeps (h : History) (id : Nat) : h.Keeps (select h id) := by
  refine ⟨?_, List.Subset.refl _, List.Subset.refl _, fun _ h => h⟩
  intro f mem
  simpa [History.material, select, List.mem_filter, List.mem_eraseDups, List.mem_append] using
    (show f ∈ h.records ∧ (f.id ∈ h.selected ∨ f.id = id) from by
      have basis := List.mem_filter.mp mem
      exact ⟨basis.1, Or.inl (by simpa using basis.2)⟩)

@[req "SPN-32"]
theorem materialize_keeps {h next : History} {f : Family} (ok : materialize h f = some next) :
    h.Keeps next := by
  obtain ⟨kept, journal, retired, cohort, _, selectedIds⟩ := rebirth_keeps_history ok
  refine ⟨?_, journal.symm ▸ List.Subset.refl _, retired.symm ▸ List.Subset.refl _, ?_⟩
  · intro g mem
    obtain ⟨record, selected⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨kept record, selectedIds.symm ▸ selected⟩
  · intro ids before
    exact cohort.trans before

@[req "DUR-29"]
theorem authorize_keeps {r : ClawbackRule} {c : CohortRule} {a : Attempt} {permit : Permit}
    {now : ViewStamp} {p : Partial} {pct : Nat} {roleEligible : Bool} {next : History}
    (ok : authorize r c a permit now p pct roleEligible = some next) : a.history.Keeps next := by
  have common := reserve_before_egress ok
  unfold authorize at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      refine ⟨List.Subset.refl _, common.2.2.1, List.Subset.refl _, ?_⟩
      intro ids before
      simp [before]

@[req "DUR-22"]
theorem retire_keeps {r : Retirement.Boundary} {a : Attempt} {cert : Evidence}
    {pass : RetirementPreflight} {checked now : ViewStamp} {next : History}
    (ok : retire r a pass cert checked now = some next) :
    a.history.Keeps next := by
  have common := retire_keeps_authority ok
  unfold retire at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨List.Subset.refl _, List.Subset.refl _, common.2.1, fun _ h => h⟩
  · contradiction

@[req "STO-7"]
theorem reserve_keeps {h : History} {rows : List Partial} {masks : List Shape} {cost : Footprint}
    {next : History} (ok : reserve h rows masks cost = some next) : h.Keeps next := by
  unfold reserve at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, fun _ h => h⟩
  · contradiction

@[req "DUR-28"]
theorem one_node_first_cohort {a b : Attempt} {pa pb : Partial} {p₁ p₂ : Permit} {s₁ s₂ : ViewStamp}
    {first second : History} {pct : Nat} {branch : List Tx}
    (releasedA : authorize .coverageExempt .checkedMaterial a p₁ s₁ pa pct true = some first)
    (releasedB : authorize .coverageExempt .checkedMaterial b p₂ s₂ pb pct true = some second)
    (autoA : pa.role = .automatic) (autoB : pb.role = .automatic)
    (firstCut : a.history.cohort = none) (journey : first.Keeps b.history)
    (inA : a.target ∈ a.history.material) (inB : b.target ∈ a.history.material)
    (closedA : ParentClosed a.view branch) (closedB : ParentClosed b.view branch)
    (identity : ∀ x ∈ branch, ∀ y ∈ branch, x.txid = y.txid → x.shape = y.shape)
    (valid : CanCoConfirm branch pa.tx pb.tx) (distinct : pa.tx.txid ≠ pb.tx.txid)
    (inputsA : (pa.tx.signedInputs.map (·.1)) = pa.tx.shape.inputs)
    (inputsB : (pb.tx.signedInputs.map (·.1)) = pb.tx.shape.inputs)
    (nodupA : pa.tx.shape.inputs.Nodup) (nodupB : pb.tx.shape.inputs.Nodup)
    (pctFloor : Coverage.floorPct ≤ pct)
    (positive : 0 < sumValues pa.tx.signedInputs + sumValues pb.tx.signedInputs)
    (conservation : pa.tx.delivered + pb.tx.delivered ≤ sumValues pa.tx.signedInputs + sumValues pb.tx.signedInputs) :
    b.history.cohort = some (cohortAt .checkedMaterial a.history) ∧ False := by
  have cut := first_automatic_cohort releasedA autoA firstCut
  have kept := (authorize_keeps releasedA).trans journey
  exact ⟨journey.cohort _ cut,
    one_node_controlled releasedA releasedB autoA autoB (kept.material inA) inB kept.masks journey.journal
      closedA closedB identity valid distinct inputsA inputsB nodupA nodupB pctFloor positive conservation⟩

end BtcPolicy.EscapeAccounting
