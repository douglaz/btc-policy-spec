import BtcPolicy.EscapeAccounting
import BtcPolicy.LadderShape
import BtcPolicy.Lifecycle
import BtcPolicy.ClawHandler
import BtcPolicy.ReceiptExpiry
import BtcPolicy.Lifetime

/-! Checked retained transitions. The registry and Hot ledger keep their existing owners.
The retained gate builds the exact rows before asking the kernel to project their effects. -/

namespace BtcPolicy.RetainedRelease
open EscapeAccounting
open Clocks (Wall)

structure QueuedPartial where
  commitment : Nat
  rung : Nat
  recipient : Nat
  deadline : Wall
  row : Partial
  deriving DecidableEq

structure ClawReplay where
  index : List (ReplayKey × Nat) := []
  accepted : List ClawHandler.Entry := []
  refusals : List (ReplayKey × Nat × Silence.Resp) := []

structure State where
  live : Ledger.Sys
  history : History
  queued : List QueuedPartial := []
  clawReplay : ClawReplay := {}

/-- Raw intent ids are preserved separately from checked material. -/
@[req "DUR-10"]
def observeSelection (h : History) (node : Kernel.Node) : History :=
  let ids := (h.selected ++ node.selected.map (·.1)).eraseDups
  if ids == h.selected then h else { h with selected := ids, generation := h.generation + 1 }

@[req "DUR-10"]
theorem selection_does_not_materialize (h : History) (node : Kernel.Node) :
    (observeSelection h node).records = h.records ∧ (observeSelection h node).cohort = h.cohort := by
  unfold observeSelection
  dsimp only
  split <;> simp

/-- Receipt processing reads the currently reserved selection ids, including a reservation
made after staging. Observing selection creates no checked accounting material. -/
@[req "DUR-5"]
def receipt (g : Ledger.Guards) (cfg : Ledger.Config) (r : Kernel.Rules) (env : Kernel.Env)
    (s : State) (cid sender : Nat) : State :=
  let env := { env with reservedSelection := s.history.reservedSelection }
  let live := (Ledger.sysStep g cfg r env s.live (.receipt cid sender)).1
  let history := if Kernel.commits env s.live.world.node cid sender
    then observeSelection s.history live.world.node else s.history
  { s with live, history }

@[req "DUR-6"]
theorem receipt_without_decision_keeps_history (g : Ledger.Guards) (cfg : Ledger.Config)
    (r : Kernel.Rules) (env : Kernel.Env) (s : State) (cid sender : Nat)
    (h : Kernel.commits env s.live.world.node cid sender = false) :
    (receipt g cfg r env s cid sender).history = s.history := by
  have h' : Kernel.commits { env with reservedSelection := s.history.reservedSelection }
      s.live.world.node cid sender = false := h
  simp [receipt, h']

inductive FrozenPrune | ordinary | protect
  deriving DecidableEq

@[req "SPN-43"]
def currentFrozenPrune : FrozenPrune := .ordinary

/-- Use the ordinary prune result for all other candidates and the pending log. The
refund reads the retained registry, so a protected resident still backs its charge. -/
private def pruneProtectingFrozen (g : Ledger.Guards) (cfg : Ledger.Config)
    (env : Kernel.Env) (live : Ledger.Sys) : Ledger.Sys :=
  let before := live.world.node
  let ordinary := Kernel.prune env before
  let cands := before.cands.filter fun c => (c.hot && c.frozen) || ordinary.cands.contains c
  let node := { ordinary with cands }
  let checked := Ledger.checked g.release env cfg.window live.led .prune
  { world := { live.world with node }
    led := Ledger.markExposed node
      (Ledger.refundAtPrune g.refund env node (Ledger.kept g.release checked live.led false)) }

@[req "SPN-43"]
theorem protected_prune_keeps_frozen (g : Ledger.Guards) (cfg : Ledger.Config)
    (env : Kernel.Env) (live : Ledger.Sys) (c : Kernel.Cand)
    (resident : c ∈ live.world.node.cands) (hot : c.hot = true) (frozen : c.frozen = true)
    (release : g.release = .acceptedAdmission) (refund : g.refund = .onCollection) :
    c ∈ (pruneProtectingFrozen g cfg env live).world.node.cands ∧
      (Ledger.holds live.led c.id = true →
        Ledger.holds (pruneProtectingFrozen g cfg env live).led c.id = true) := by
  have kept : c ∈ (pruneProtectingFrozen g cfg env live).world.node.cands := by
    simp [pruneProtectingFrozen, resident, hot, frozen]
  refine ⟨kept, fun charged => ?_⟩
  have found : ((pruneProtectingFrozen g cfg env live).world.node.cands.any (·.id == c.id)) = true :=
    List.any_eq_true.mpr ⟨c, kept, by simp⟩
  obtain ⟨row, rowIn, rowId⟩ := List.any_eq_true.mp charged
  have id : row.cid = c.id := beq_iff_eq.mp rowId
  let node := (pruneProtectingFrozen g cfg env live).world.node
  change Ledger.holds (Ledger.markExposed node (Ledger.refundAtPrune g.refund env node
    (Ledger.kept g.release (Ledger.checked g.release env cfg.window live.led .prune)
      live.led false))) c.id = true
  rw [Ledger.holds_markExposed]
  exact List.any_eq_true.mpr ⟨row, List.mem_filter.mpr
    ⟨by simp [Ledger.kept, release, rowIn], by simp [refund, id, node, found]⟩, rowId⟩

private def pruneAt (rule : FrozenPrune) (g : Ledger.Guards) (cfg : Ledger.Config)
    (r : Kernel.Rules) (env : Kernel.Env) (s : State) : State :=
  let live := if rule == .protect && !s.live.world.node.lockedDown
    then pruneProtectingFrozen g cfg env s.live
    else (Ledger.sysStep g cfg r env s.live .prune).1
  { s with live }

private theorem pruneAt_id (rule : FrozenPrune) (g : Ledger.Guards) (cfg : Ledger.Config)
    (r : Kernel.Rules) (env : Kernel.Env) (s : State) :
    (pruneAt rule g cfg r env s).live.world.node.id = s.live.world.node.id := by
  unfold pruneAt
  split <;> rfl

@[req "SPN-41"]
def prune (g : Ledger.Guards) (cfg : Ledger.Config) (r : Kernel.Rules)
    (env : Kernel.Env) (s : State) : State :=
  pruneAt currentFrozenPrune g cfg r env s

@[req "SPN-41"]
theorem prune_retains_history (g : Ledger.Guards) (cfg : Ledger.Config) (r : Kernel.Rules)
    (env : Kernel.Env) (s : State) : (prune g cfg r env s).history = s.history := rfl

structure CachedSpendRefusal where
  spend : Nat
  key : ReplayKey
  escapeBinding : Option (ReplayKey × Nat)
  response : Nat
  deriving DecidableEq

inductive CapacityBinding | unbound | paired
  deriving DecidableEq

@[req "SPN-23"]
def currentCapacityBinding : CapacityBinding := .paired

def CapacityBinding.pair (rule : CapacityBinding) (canonical : Unit → Nat × Nat) :
    Option (Nat × Nat) :=
  match rule with
  | .unbound => none
  | .paired => some (canonical ())

inductive CachedBinding
  | refused (pair : Nat × Nat) (response : Nat)
  | capacity (pair : Option (Nat × Nat))
  deriving DecidableEq

inductive RefusalBindingRetention | release | retain
  deriving DecidableEq

@[req "SPN-23"]
def currentRefusalBindingRetention : RefusalBindingRetention := .release

/-- The caller has already written the incoming arm intent and matched the exact Spend.
The refusal response stands for its entire retained value. The binding is for the new
nonce intent. A successful provisional reservation is released before returning the
recorded refusal. This continuation does not verify the Escape or stage the new Carrier. -/
@[req "SPN-23"]
def bindCachedRefusalWith (rule : CapacityBinding) (h : History) (old : CachedSpendRefusal) (incoming : ReplayKey)
    (bindingBytes : Nat) (freshEscape : Unit → Nat) : History × CachedBinding :=
  let hit := ((old.escapeBinding.filter (fun (key, _) => key == incoming)).map (·.2)).orElse fun _ =>
    (h.refusalBindings.find? fun b =>
      b.spend == old.spend && b.refusalKey == old.key && b.incoming == incoming).map (·.escape)
  match hit with
  | some es => (h, .refused (old.spend, es) old.response)
  | none => match prepareBinding h (max bindingBytes incoming.psbt.length) freshEscape with
    | none => (h, .capacity (rule.pair fun _ => (old.spend, freshEscape ())))
    | some (reserved, es) =>
      let after := match currentRefusalBindingRetention with
        | .release => h
        | .retain =>
          { reserved with refusalBindings :=
              ⟨old.spend, old.key, incoming, es⟩ :: reserved.refusalBindings }
      (after, .refused (old.spend, es) old.response)

@[req "SPN-23"]
def bindCachedRefusal := bindCachedRefusalWith currentCapacityBinding

/-- The acceptance index needs the exact bytes and commitment context of both members and
the ordered rung bytes. A Spend evaluation refusal has only the Spend key. -/
structure SpendKey where
  spend : ReplayKey
  escape : ReplayKey
  rungs : List Encode.Bytes
  deriving DecidableEq

structure AcceptedSpend where
  key : SpendKey
  pair : Nat × Nat
  response : Silence.Resp

inductive SpendAdmission
  | acceptedReplay (pair : Nat × Nat) (response : Silence.Resp)
  | refusedReplay (pair : Nat × Nat) (response : Nat)
  | fresh (pair : Nat × Nat) (provisional : History) (principalInputCount : Nat)
  | capacity (pair : Option (Nat × Nat))
  deriving DecidableEq

/-- Gates 19 through 20a, after the earlier gates have passed. Only a successful fresh
reservation passes history, ids and the principal variant's input count to evaluation.
The first Spend variant is its principal. The exact-acceptance continuation
reapplies its schedule with the stored ids, and a matched refusal retains its own verdict. -/
@[req "SPN-23"]
def spendAdmissionWith (rule : CapacityBinding) (h : History) (key : SpendKey)
    (accepted : List AcceptedSpend) (refusals : List CachedSpendRefusal)
    (spend escape : FreshMember) (masks : List Shape) (bindingBytes : Nat) : History × SpendAdmission :=
  match accepted.find? (·.key == key) with
  | some hit => (h, .acceptedReplay hit.pair hit.response)
  | none => match refusals.find? (·.key == key.spend) with
    | some hit =>
      let (next, binding) := bindCachedRefusalWith rule h hit key.escape bindingBytes escape.commitment
      match binding with
      | .refused pair response => (next, .refusedReplay pair response)
      | .capacity pair => (h, .capacity pair)
    | none => match prepareFreshPair h spend escape masks with
      | some (next, pair) =>
        let inputCount := (spend.material.variants.head?.map (·.shape.inputs.length)).getD 0
        (h, .fresh pair next inputCount)
      | none => (h, .capacity (rule.pair fun _ => (spend.commitment (), escape.commitment ())))

@[req "SPN-23"]
def spendAdmission := spendAdmissionWith currentCapacityBinding

/-- `SPN-23`'s "Binding at the arm hook", decided 2026-12-03. `afterComputation` is the
withdrawn 2026-10-02 rule: an intent names a pair only once `SPN-23` has computed it, so a refusal
at gate 13, 14 or 16 names none. `exactAtArm` looks the request up at gate 12. -/
inductive ArmBinding | afterComputation | exactAtArm
  deriving DecidableEq

@[req "DUR-4"]
def currentArmBinding : ArmBinding := .exactAtArm

/-- The gate 12 lookup reads the retained entries gates 19 and 20 read: a retained acceptance key
over the spend, the Escape and every rung, or a recorded Spend refusal whose incoming Escape has an
exact retained binding, which reads no rung, as gate 20 does. A ladder of more than
`Classification.maxRungs` rungs is a miss. It reserves and computes nothing, so a request only
gate 20a would bind is a miss. It takes no PIN, budget state or clock. -/
@[req "DUR-4"]
def armBindingWith (rule : ArmBinding) (h : History) (key : SpendKey)
    (accepted : List AcceptedSpend) (refusals : List CachedSpendRefusal) : Option (Nat × Nat) :=
  match rule with
  | .afterComputation => none
  | .exactAtArm =>
    if Classification.maxRungs < key.rungs.length then none else
    match accepted.find? (·.key == key) with
    | some hit => some hit.pair
    | none => (refusals.find? (·.key == key.spend)).bind fun old =>
      ((((old.escapeBinding.filter (fun (k, _) => k == key.escape)).map (·.2)).orElse fun _ =>
        (h.refusalBindings.find? fun b =>
          b.spend == old.spend && b.refusalKey == old.key && b.incoming == key.escape).map
            (·.escape)).map fun es => (old.spend, es))

@[req "DUR-4"]
def armBinding := armBindingWith currentArmBinding

/-- The guard under each value: the withdrawn rule binds nothing at gate 12, and the current one
names a retained acceptance's pair for a ladder within the bound. -/
@[req "DUR-4"]
theorem arm_binding_versions (h : History) (a : AcceptedSpend) (refusals : List CachedSpendRefusal)
    (fits : a.key.rungs.length ≤ Classification.maxRungs) :
    armBindingWith .afterComputation h a.key [a] refusals = none ∧
    armBindingWith .exactAtArm h a.key [a] refusals = some a.pair := by
  refine ⟨rfl, ?_⟩
  simp [armBindingWith, List.find?, Nat.not_lt.2 fits]

/-- Project a staged refusal at gate 13, 14 or 16 carrying the gate 12 binding, and release its
in-flight marker. Selection takes `DUR-10`'s existing-entry-or-reserved-slot rule, and the refused
Carrier opens nothing. The reply is the supplied refusal; the projection starts once gate 12 has
run. -/
@[req "SPN-5"]
def stageArmRefusal (binding : Option (Nat × Nat)) (cfg : Lifetime.Cfg) (ingress : Kernel.Env)
    (st : Lifetime.St) (marker cid : Nat) (duress : Bool) (expiry : Wall) (response : Silence.Resp) :
    Lifetime.St × Silence.Resp :=
  let w := st.sys.world
  let node := Kernel.refuse cfg.r ingress w.node cid duress expiry binding true
  let staged := { st with sys := { st.sys with world := { w with node } } }
  (Lifetime.step cfg staged (.exit marker .refused), response)

inductive PrincipalInputs | nonempty | vacuous
  deriving DecidableEq

@[req "STO-7"]
def currentPrincipalInputs : PrincipalInputs := .nonempty

/-- A supplied signature verdict certifies every input checked against the decoded principal.
An empty list supplies no user authority even if the verifier's loop reports success. -/
@[req "STO-7"]
def principalVerified (inputCount : Nat) (allValid : Bool) : Bool :=
  allValid && (inputCount != 0 || currentPrincipalInputs == .vacuous)

inductive EarlyHistory | release | retain
  deriving DecidableEq

@[req "STO-7"]
def currentEarlyHistory : EarlyHistory := .release

/-- The gate facts distinguish verification on every principal input from subsequent
evaluation. The history snapshots represent one exclusive reservation under the store lock. -/
@[req "STO-7"]
def settleWith (rule : EarlyHistory) (before provisional : History) (verified : Bool) : History :=
  if verified || rule == .retain then provisional else before

@[req "STO-7"]
def settle := settleWith currentEarlyHistory

/-- An originating check can qualify for replay only on the committed side of the boundary. -/
inductive RefusalCache | verifiedOnly | byOrigin
  deriving DecidableEq

@[req "SPN-24"]
def currentRefusalCache : RefusalCache := .verifiedOnly

@[req "SPN-24"]
def cacheRefusalWith (rule : RefusalCache) (verified eligibleOrigin : Bool) : Bool :=
  (verified || rule == .byOrigin) && eligibleOrigin

@[req "SPN-24"]
def cacheRefusal := cacheRefusalWith currentRefusalCache

/-- Project a fresh Spend's evaluation refusal. The special matched Spend refusal path
continues to use `bindCachedRefusalWith`. -/
@[req "SPN-24"]
def SpendAdmission.finishRefusal (a : SpendAdmission) (h : History) (key : SpendKey)
    (allValid eligibleOrigin : Bool) (response : Nat) : Option (History × Option CachedSpendRefusal) :=
  match a with
  | .fresh (sp, es) provisional inputCount =>
    let verified := principalVerified inputCount allValid
    let cached := if cacheRefusal verified eligibleOrigin then some ⟨sp, key.spend, some (key.escape, es), response⟩
      else none
    some (settle h provisional verified, cached)
  | _ => none

inductive BackendSelection | released | reserved
  deriving DecidableEq

@[req "DUR-10"]
def currentBackendSelection : BackendSelection := .released

/-- Gate 21 keeps the canonical pair in the admitted nonce intent. Release the fresh
reservation before a receipt can use the holder decision's selection capacity. The reply is
the supplied backend refusal, and the projection starts after the preceding gates passed. -/
@[req "SPN-21"]
def SpendAdmission.stageBackendWith (rule : BackendSelection) (a : SpendAdmission) (h : History)
    (cfg : Lifetime.Cfg) (ingress : Kernel.Env) (st : Lifetime.St) (marker cid : Nat)
    (duress : Bool) (expiry : Wall) (response : Silence.Resp) : Option (History × Lifetime.St × Silence.Resp) := do
  let .fresh (sp, es) _ _ := a | none
  let history := match rule with
    | .released => h
    | .reserved => ((reserve h [] [] { bytes := 1 }).map fun next =>
        { next with reservedSelection := (next.reservedSelection ++ [es]).eraseDups }).getD h
  let w := st.sys.world
  let node := Kernel.refuse cfg.r ingress w.node cid duress expiry (some (sp, es)) true
  let staged := { st with sys := { st.sys with world := { w with node } } }
  some (history, Lifetime.step cfg staged (.exit marker .refused), response)

@[req "SPN-21"]
def SpendAdmission.stageBackend := SpendAdmission.stageBackendWith currentBackendSelection

@[req "STO-7"]
theorem spend_capacity_keeps_history {rule : CapacityBinding} {h : History} {key : SpendKey}
    {accepted : List AcceptedSpend} {refusals : List CachedSpendRefusal} {spend escape : FreshMember}
    {masks : List Shape} {bindingBytes : Nat} {pair : Option (Nat × Nat)}
    (failed : (spendAdmissionWith rule h key accepted refusals spend escape masks bindingBytes).2 =
      .capacity pair) :
    (spendAdmissionWith rule h key accepted refusals spend escape masks bindingBytes).1 = h := by
  unfold spendAdmissionWith at failed ⊢
  split
  · rfl
  · split
    · split
      rename_i next binding bound
      cases binding <;> simp_all
    · split <;> simp_all

/-- Project the gate 20a exit using the already admitted nonce's ingress sample and release
its in-flight marker. Evaluation and replay continuations own their respective exits. -/
@[req "SPN-5"]
def SpendAdmission.stageCapacity (a : SpendAdmission) (cfg : Lifetime.Cfg) (ingress : Kernel.Env)
    (st : Lifetime.St) (marker cid : Nat) (duress : Bool) (expiry : Wall) :
    Option (Lifetime.St × Silence.Resp) :=
  match a with
  | .capacity pair =>
    let staged := Lifetime.step cfg st (.kernel ingress (.refuse cid duress expiry pair .HISTORY_CAPACITY))
    some (Lifetime.step cfg staged (.exit marker .refused),
      .refusal .HISTORY_CAPACITY "retained_history_capacity")
  | _ => none

@[req "SPN-23"]
theorem capacity_binding_versions (key : SpendKey) (spend escape : FreshMember) :
    let h : History := { usage := { records := 4096 } }
    spendAdmissionWith .unbound h key [] [] spend escape [] 0 = (h, .capacity none) ∧
    spendAdmissionWith .paired h key [] [] spend escape [] 0 =
      (h, .capacity (some (spend.commitment (), escape.commitment ()))) := by
  constructor <;> rfl

def memberShape (ctx : Ingress.Ctx) (scriptId : Encode.Bytes → Nat)
    (m : Ingress.Member) : Shape :=
  let ins := (Ingress.tx ctx m).inputs
  ⟨m.version, 0, ins.map (fun _ => Ingress.escapeSequence),
    ins, (LadderShape.scripts m).map scriptId⟩

/-- The version, locktime and sequence fields are read from checked Escape bytes. The normal
form of locktime and sequence is justified by the base validation and each ladder step. -/
@[req "CHN-16"]
theorem accepted_rung_shape {ctx : Ingress.Ctx} {scriptId : Encode.Bytes → Nat} {t n : Nat} {fits : Bool}
    {q : RungIngress.Request} {sp es : Kernel.Cand} (ok : LadderShape.check ctx t n fits q = .accepted sp es)
    (m : Ingress.Member) (hm : m ∈ q.rungs.map (·.member)) :
    memberShape ctx scriptId m = memberShape ctx scriptId q.escape.member := by
  obtain ⟨⟨_, checked⟩, _, _⟩ := LadderShape.accepted_valid ok
  obtain ⟨_, edge⟩ := LadderShape.chain_step checked m hm
  have inputs := LadderShape.tx_inputs ctx edge.outpoints
  simp [memberShape, edge.version, edge.sameScripts, inputs]

/-- Authenticated decode at the post-preflight gate, before computing a commitment.
The PSBT decodes to this exact transaction. The nonce has already been admitted. -/
structure ClawRequest where
  nonce : Nat
  psbt : Encode.Bytes
  preimage : Encode.Commitment
  tx : Tx

def ClawRequest.key (q : ClawRequest) : ReplayKey :=
  ⟨⟨q.preimage.walletId, q.preimage.expiry, q.preimage.policyVersion⟩, q.psbt⟩

inductive ClawEvaluation
  | signed (cand : Kernel.Cand) (rows : List Partial)
  /-- Record whether the principal signature check passed and whether the originating
  check would otherwise qualify for replay under SPN-24. -/
  | refused (verified eligibleOrigin : Bool) (response : Silence.Resp)

def ClawReplay.lookup (log : ClawReplay) (key : ReplayKey) : Option (Nat × Silence.Resp) :=
  ((log.index.find? (fun entry => entry.1 == key)).bind fun (_, cid) =>
    (ClawHandler.lookup log.accepted ⟨.clawback, cid, key.psbt⟩).map (cid, ·)).orElse fun _ =>
      (log.refusals.find? (fun entry => entry.1 == key)).map (·.2)

def ClawRequest.charge (q : ClawRequest) (cost : Footprint) : Footprint :=
  let inputs := q.tx.shape.inputs.length
  -- A singleton reserves lineage and journal space without an Escape accounting record.
  { cost with
    records := 0
    inputs := 0
    entries := max 1 cost.entries
    bytes := max (q.psbt.length + inputs + 1) cost.bytes }

def ClawRequest.exactRows (q : ClawRequest) (self : Nat) (c : Kernel.Cand) (rows : List Partial) : Bool :=
  c.tx.id == q.tx.txid && c.tx.inputs == q.tx.shape.inputs && c.expiry == Wall.sample q.preimage.expiry &&
    rows.map (·.input) == List.range q.tx.shape.inputs.length &&
    rows.all (fun p => p.commitment == c.id && p.tx == q.tx && p.role == .clawback &&
      p.message.userSig == c.baseSig && p.signer == self && p.bound)

/-- This transition takes a history whose charge has already committed.
The original registration owns the verdict and preserves the life of a resident singleton. -/
@[req "SPN-51"]
private def registerClawback (r : Kernel.Rules) (cfg : Ledger.Config) (env : Kernel.Env) (s : State)
    (committed : History) (q : ClawRequest) (c : Kernel.Cand) (rows : List Partial) : State × Silence.Resp :=
  let s := { s with history := committed }
  let n := s.live.world.node
  if !q.exactRows n.id c rows then (s, .refused .PSBT_INCONSISTENT) else
    let response := Silence.respond r cfg env s.live (.clawback c)
    let registration := ClawbackIngress.register env n c
    if registration.2.isSome then (s, response)
    else
      let log := s.clawReplay
      let accepted := ClawHandler.retain log.accepted ⟨.clawback, c.id, q.psbt⟩ response
      ({ s with live := { s.live with world := { s.live.world with node := registration.1 } },
                history := { s.history with reserved := (s.history.reserved ++ rows).eraseDups },
                clawReplay := { log with index := (q.key, c.id) :: log.index, accepted } }, response)

@[req "SPN-51"]
theorem clawback_projects_when_reserved {r : Kernel.Rules} {cfg : Ledger.Config} {env : Kernel.Env}
    {s : State} {q : ClawRequest} {c : Kernel.Cand} {rows : List Partial} {committed : History}
    (exact : q.exactRows s.live.world.node.id c rows = true) :
    (registerClawback r cfg env s committed q c rows).2 = Silence.respond r cfg env s.live (.clawback c) := by
  simp only [registerClawback, exact, Bool.not_true, Bool.false_eq_true, if_false]
  split <;> rfl

/-- After the ordered pin-less gates and a replay miss, the fresh path uses periodic pruning. -/
@[req "SPN-43"]
def pruneFreshMiss (cfg : Ledger.Config) (r : Kernel.Rules) (env : Kernel.Env) (s : State) : State :=
  prune Ledger.current cfg r env s

/-- The retained Refresh projection starts on a fresh miss after the preceding gates.
The history owner supplies the complete singleton footprint. The verifier reads the
pruned registry and supplies the principal signature verdict; later gates own registration. -/
@[req "SPN-43"]
def refreshFreshHistory (cfg : Ledger.Config) (r : Kernel.Rules) (env : Kernel.Env) (s : State)
    (cost : Footprint) (inputs : List Outpoint) (verify : List Kernel.Cand → Bool) : Option (State × Bool) := do
  let provisional ← reserve s.history [] [] cost
  let pruned := pruneFreshMiss cfg r env s
  let verified := principalVerified inputs.length (verify pruned.live.world.node.cands)
  some ({ pruned with history := settle s.history provisional verified }, verified)

/-- Lockdown precedes the callback for the ordered expiry and decode checks. A replay hit supplies
the stored commitment to the primary lookup. A miss reserves the complete applicable footprint,
then prunes before verification and signing. Evaluation and registration see the pruned registry.
The decoder binds the preimage and transaction to the bytes. The evaluator owns authentication
and refusal origin under SPN-24. Response encoding and relay are external. -/
@[req "SPN-50"]
def clawback (r : Kernel.Rules) (cfg : Ledger.Config) (env : Kernel.Env) (s : State)
    (decode : Unit → Except Silence.Resp ClawRequest) (cost : Footprint)
    (commitId : Encode.Bytes → Nat) (evaluate : List Kernel.Cand → Nat → ClawEvaluation) : State × Silence.Resp :=
  if s.live.world.node.lockedDown then (s, .refusal .FRAUD_SUSPECTED "lockdown")
  else match decode () with
    | .error refusal => (s, refusal)
    | .ok q => match s.clawReplay.lookup q.key with
      | some (_, response) => (s, response)
      | none => match reserve s.history [] [] (q.charge cost) with
        | none => (s, .refusal .HISTORY_CAPACITY "retained_history_capacity")
        | some reserved =>
          let pruned := pruneFreshMiss cfg r env s
          let cid := commitId (Encode.encode q.preimage)
          match evaluate pruned.live.world.node.cands cid with
          | .signed c rows =>
            if principalVerified q.tx.shape.inputs.length true then
              registerClawback r cfg env pruned reserved q { c with id := cid } rows
            else
              (pruned, .refusal .PSBT_INCONSISTENT "psbt_consistency")
          | .refused allValid eligibleOrigin response =>
            let verified := principalVerified q.tx.shape.inputs.length allValid
            let state := { pruned with history := settle s.history reserved verified }
            let log := state.clawReplay
            if cacheRefusal verified eligibleOrigin then
              ({ state with clawReplay := { log with refusals := (q.key, cid, response) :: log.refusals } }, response)
            else (state, response)

@[req "DUR-36"]
theorem clawback_locked (r : Kernel.Rules) (cfg : Ledger.Config) (env : Kernel.Env) (s : State)
    (decode : Unit → Except Silence.Resp ClawRequest) (cost : Footprint)
    (commitId : Encode.Bytes → Nat) (evaluate : List Kernel.Cand → Nat → ClawEvaluation)
    (locked : s.live.world.node.lockedDown = true) :
    clawback r cfg env s decode cost commitId evaluate = (s, .refusal .FRAUD_SUSPECTED "lockdown") := by
  simp [clawback, locked]

@[req "DUR-36"]
theorem clawback_response_eq {r : Kernel.Rules} {cfg : Ledger.Config} {env : Kernel.Env}
    {left right : State} {q : ClawRequest} {cost : Footprint}
    {commitId : Encode.Bytes → Nat} {evaluate : List Kernel.Cand → Nat → ClawEvaluation}
    (locked : left.live.world.node.lockedDown = right.live.world.node.lockedDown)
    (signer : left.live.world.node.id = right.live.world.node.id)
    (used : left.history.usage = right.history.usage)
    (fault : left.history.journalFault = right.history.journalFault)
    (replay : left.clawReplay.lookup q.key = right.clawReplay.lookup q.key)
    (evaluated : evaluate (pruneFreshMiss cfg r env left).live.world.node.cands
        (commitId (Encode.encode q.preimage)) =
      evaluate (pruneFreshMiss cfg r env right).live.world.node.cands
        (commitId (Encode.encode q.preimage)))
    (prior : ∀ c, Silence.respond r cfg env (pruneFreshMiss cfg r env left).live (.clawback c) =
      Silence.respond r cfg env (pruneFreshMiss cfg r env right).live (.clawback c)) :
    (clawback r cfg env left (fun _ => .ok q) cost commitId evaluate).2 =
      (clawback r cfg env right (fun _ => .ok q) cost commitId evaluate).2 := by
  cases latched : right.live.world.node.lockedDown
  · cases hit : right.clawReplay.lookup q.key with
    | some entry =>
      obtain ⟨cid, response⟩ := entry
      simp [clawback, locked, latched, replay, hit]
    | none =>
      by_cases room : (!right.history.journalFault &&
          withinHistory (right.history.usage.add (q.charge cost))) = true
      · cases evaluation : evaluate (pruneFreshMiss cfg r env right).live.world.node.cands
            (commitId (Encode.encode q.preimage)) with
        | signed c rows =>
          simp [clawback, locked, latched, replay, hit, reserve, used, fault, room, evaluated, evaluation]
          by_cases verified : principalVerified q.tx.shape.inputs.length true = true
          · simp only [verified, if_true]
            have prunedSigner : (pruneFreshMiss cfg r env left).live.world.node.id =
                (pruneFreshMiss cfg r env right).live.world.node.id := by
              simpa only [pruneFreshMiss, prune, pruneAt_id] using signer
            by_cases exact : q.exactRows (pruneFreshMiss cfg r env right).live.world.node.id
                { c with id := commitId (Encode.encode q.preimage) } rows = true
            · rw [clawback_projects_when_reserved (by simpa only [prunedSigner] using exact),
                  clawback_projects_when_reserved exact, prior]
            · simp [registerClawback, prunedSigner, exact]
          · simp [verified]
        | refused allValid eligibleOrigin response =>
          cases cached : cacheRefusal (principalVerified q.tx.shape.inputs.length allValid) eligibleOrigin <;>
            simp [clawback, locked, latched, replay, hit, reserve, used, fault, room, evaluated, evaluation, cached]
      · simp [clawback, locked, latched, replay, hit, reserve, used, fault, room]
  · simp [clawback, locked, latched]

/-! Checked release and assembly. The history owner supplies a coherent current read independently
of any permit or batch. The kernel is the scheduler projection for accepted proposals. -/

inductive AccountingRule | retained | historical
  deriving DecidableEq, Repr

@[req "DUR-22"] def currentAccounting : AccountingRule := .retained

/-- Exact authenticated transaction and user-signature evidence for this resident rung.
`variant` names the authenticated encoding used in the exact message domain. -/
structure Variant where
  rung : Kernel.Rung
  tx : Tx
  variant : Nat
  role : Role
  localSignatures : List Nat := []
  deriving DecidableEq, Repr

def Variant.message (v : Variant) (input : Nat) : SignedMessage :=
  ⟨v.variant, v.tx.signedInputs, input, v.rung.userSig⟩

def Variant.row (v : Variant) (commitment signer input : Nat)
    (signature : Nat := v.localSignatures[input]?.getD 0) : Partial :=
  ⟨commitment, v.tx, v.role, input, v.message input, Kernel.sighash v.rung.tx input, signer, signature⟩

/-- The current values/generations are independent of the request's previously checked permit.
The observer also owns exact authentication, the lineage evidence and the two views' provenance. -/
structure Observation where
  stamp : ViewStamp
  view : View
  backend : Sweep.Backend
  variantAt : Nat → Nat → Option Variant
  singletonRole : Nat → Option Role := fun _ => none
  /-- `DUR-29`'s ordinary release observation, supplied independently of Sweep. The tuple carries
  the tip, mempool sequence and applicable registry generation for the candidate's successful
  ordinary prevout preflight. A missing or failed required read supplies no observation. This
  field abstracts the direct evidence; it does not establish `WTC-24` ancestry or acceptance. -/
  ordinaryView : Nat → Option (Chain.Anchor × Nat × Nat) := fun _ => none
  paths : Nat → List (List Tx)

def Observation.authorized (o : Observation) : List Nat := o.view.authorized.map (·.txid)

def Observation.sameBackendView (o : Observation) : Bool :=
  o.stamp.tip == o.view.chain && o.stamp.sequence == o.view.sequence &&
    o.backend.tip == o.stamp.tip && o.backend.sequence == o.stamp.sequence

def Observation.coherent (o : Observation) (h : History) : Bool :=
  o.sameBackendView && o.stamp.ledger == h.generation &&
    o.view.live == (Sweep.snapshot o.authorized o.backend).read &&
    o.view.resident == o.backend.mempool.map (·.1) && o.view.mined == o.backend.mined.map (·.1)

def Observation.attempt (o : Observation) (h : History) (f : Family) : Attempt :=
  ⟨o.view, h, f, o.paths⟩

def roleMatches (o : Observation) (c : Kernel.Cand) (role : Role) : Bool :=
  if c.isEscape then role == .automatic
  else if c.hot then role == .hot
  else o.singletonRole c.id == some role && (role == .refresh || (role == .clawback && c.pair.isNone))

def Observation.exactAt (o : Observation) (bk : Sweep.Book) (c : Kernel.Cand) (k : Nat) : Option Variant := do
  let rung ← c.ladder[k]?
  let v ← o.variantAt c.id k
  if v.rung == rung && v.tx.txid == rung.tx.id && v.tx.shape.inputs == rung.tx.inputs &&
      v.tx.signedInputs == rung.tx.inputs.map (fun i => (i, bk.value i)) &&
      v.tx.outputs == (bk.outputs rung.tx.id).map (fun i => (i, bk.value i)) &&
      v.tx.delivered == bk.delivered rung.tx.id && roleMatches o c v.role then some v
  else none

def readFor (o : Observation) (n : Kernel.Node) (c : Kernel.Cand) : Ladder.Read :=
  ({ A := o.authorized, reg := n, ob := some o.backend, median := RungRelease.medianOf o.backend,
     rungs := RungRelease.rungsOf n } : Ladder.Read).own c.id (c.above.map Kernel.Rung.tx)

def policyDenominator (rule : AccountingRule) (cfg : Sweep.Cfg) (rd : Ladder.Read)
    (b : Sweep.Backend) (a : Attempt) (tx : Kernel.Tx) : Option Nat :=
  match rule with
  | .retained => denominatorAt a
  | .historical =>
    some (Coverage.denominator cfg.denominator cfg.external (Ladder.passAt cfg rd b) (Sweep.escapeOf cfg.book tx))

structure CheckedLadder where
  attempt : Attempt
  variants : List Variant
  floor : Nat

def checkLadder (rule : AccountingRule) (cfg : PreRelease.Cfg) (o : Observation) (h : History)
    (n : Kernel.Node) (c : Kernel.Cand) : Option CheckedLadder := do
  let target ← h.material.find? (·.id == c.id)
  let a := o.attempt h target
  let inputs := c.tx.inputs ++ o.view.authorized.flatMap (·.shape.inputs)
  if !c.isEscape || h.journalFault || h.retirementFault || h.masked target ||
      !inputs.all (fun i => o.view.creator i == cfg.sweep.creator i) then none else do
    let variants ← (List.range c.ladder.length).mapM (o.exactAt cfg.sweep.book c)
    let value ← policyDenominator rule cfg.sweep (readFor o n c) o.backend a c.tx
    if value == 0 then none else some ⟨a, variants, value⟩

def CheckedLadder.covers (l : CheckedLadder) (v : Variant) (pct : Nat) : Bool :=
  l.attempt.target.contains v.tx && v.tx.signedInputs == l.attempt.target.claims &&
    Coverage.covers v.tx.delivered l.floor pct

def ancestryAt (cfg : Sweep.Cfg) (o : Observation) (c : Kernel.Cand) (m : Nat) (tx : Kernel.Tx) : Bool :=
  let txs := c.ladder.map (·.tx)
  Ladder.ancestryTx cfg o.authorized o.backend tx
    (Ladder.replacesOf txs (PreRelease.membership o.backend txs) m)

/-- Rung selection and the release cursor consume the checked floor, fee and ancestry rules.
An empty interval never yields a proposal. -/
@[req "DUR-27"]
def choose (cfg : Ladder.Cfg) (o : Observation) (n : Kernel.Node) (c : Kernel.Cand)
    (l : CheckedLadder) : Option (Kernel.Track × List Nat) := do
  let vs := fun v : Variant => PreRelease.maxVsize cfg.pre n.t v.rung.tx
  if l.variants.any (fun v => vs v == 0) then none else do
    let meets := fun k => l.variants[k]?.any fun v =>
      Ladder.required cfg.pre.floor (RungRelease.medianOf o.backend) * vs v ≤
        Ladder.feeOf cfg.pre.sweep.book v.rung.tx
    let adm := fun k => l.variants[k]?.any fun v =>
      PreRelease.feeOk cfg.pre (vs v) v.rung.tx && l.covers v cfg.pre.sweep.pct
    let k ← Ladder.select l.variants.length meets adm c.track.latch
    let v ← l.variants[k]?
    if !ancestryAt cfg.pre.sweep o c k v.rung.tx then none else
      let lowest := ((List.range l.variants.length).find? adm).getD 0
      let cursor : Cursor.Candidate :=
        ⟨c.track.floor, k, lowest, l.variants.length - 1⟩
      match Cursor.pass cfg.anchor cfg.quota c.tx.inputs.length cursor with
      | (none, _) => none
      | (some (lo, hi), next) =>
        -- As in Ladder.relOf, the interval uses rung admissibility. The ancestry
        -- check above belongs to the selected replacement, with its resident base.
        let indices := (List.range' lo (hi + 1 - lo)).filter fun m => adm m && (m != 0 || !c.released)
        if indices.isEmpty then none else some (⟨k, next.floor⟩, indices)

inductive ReleasePass | base | ladder
  deriving DecidableEq, Repr

def ReleasePass.event : ReleasePass → Kernel.Event
  | .base => .firePass
  | .ladder => .ladderPass

structure Proposal where
  cid : Nat
  track : Kernel.Track
  indices : List Nat
  rows : List (Nat × Partial) -- rung index and exact row

def project (p : Partial) : Kernel.Exp :=
  ⟨p.sighash, p.input, p.signer, p.role == .hot, p.commitment⟩

def candidateProposal (rule : AccountingRule) (cfg : Ladder.Cfg) (r : Kernel.Rules)
    (env : Kernel.Env) (o : Observation) (node : Kernel.Node) (h : History)
    (pass : ReleasePass) (c : Kernel.Cand) : Option Proposal := do
  if !(Kernel.due r env node c && Kernel.releaseAuthorized r node c) then none else do
    let (track, indices) ←
      if c.isEscape then do
        if !(node.sweepActive && node.selected.any (fun e => e.1 == c.id && e.2)) then none else do
          let ladder ← checkLadder rule cfg.pre o h node c
          let (track, indices) ← choose cfg o node c ladder
          match pass with
          | .base =>
            if indices.contains 0 then
              some ({ c.track with floor := max c.track.floor 1 }, [0])
            else none
          | .ladder => if c.hot then none else some (track, indices)
      else
        if pass == .base && !c.released && c.track.floor == 0 &&
            Cursor.affordableRungs cfg.quota c.tx.inputs.length > 0 then
          some ({ c.track with floor := 1 }, [0])
        else none
    let groups ← indices.mapM fun k => do
      let v ← o.exactAt cfg.pre.sweep.book c k
      if v.rung.tx.inputs.isEmpty || v.localSignatures.length != v.rung.tx.inputs.length then none else
        some ((List.range v.rung.tx.inputs.length).map fun j => (k, v.row c.id node.id j))
    some ⟨c.id, track, indices, groups.flatten⟩

/-- The registry's release state tracks each candidate lifetime. The journal keeps exact
authority across lifetimes, including when a fresh permit queues an already recorded row. -/
def rowAllowed (rule : AccountingRule) (o : Observation) (h : History) (permit : Permit)
    (pct : Nat) (p : Partial) : Bool :=
  p.bound && h.reserved.contains p &&
    if p.role != .automatic then
      permit.ordinary.any (fun ordinary =>
        o.ordinaryView p.commitment == some ordinary.view && ordinary.rows.contains p) &&
        (p.role != .clawback || currentClawback == .coverageExempt ||
          (o.coherent h && permit.stamp == o.stamp &&
            (h.material.find? (·.id == p.commitment)).any (fun f => (o.attempt h f).ready p.tx pct)))
    else if rule == .retained then
      (h.material.find? (·.id == p.commitment)).any fun f =>
        (authorize currentClawback currentCohort (o.attempt h f) permit o.stamp p pct true).isSome
    else permit.rows.contains p

/-- The ordinary Hot row check in `SEC-9` matches the reserved row and supplied ordinary
observation. It does not consume the automatic Escape's evidence or an assembly verdict.
The candidate's due and release authority checks are in `candidateProposal`. -/
@[req "SEC-9"]
theorem hot_row_checks (rule : AccountingRule) (o : Observation) (h : History) (permit : Permit)
    (pct : Nat) (p : Partial) (hot : p.role = .hot) :
    rowAllowed rule o h permit pct p =
      (p.bound && h.reserved.contains p && permit.ordinary.any (fun ordinary =>
        o.ordinaryView p.commitment == some ordinary.view && ordinary.rows.contains p)) := by
  have notClawback : (Role.hot != Role.clawback) = true := rfl
  simp [rowAllowed, hot, notClawback]

def queueDeadline (n : Kernel.Node) (c : Kernel.Cand) : Wall :=
  c.windowClose.getD (match c.hot, c.fireAt with
    | true, some fire => c.expiry.earlier (fire.plus n.combineSlack)
    | _, _ => c.expiry)

def queueRows (n : Kernel.Node) (peers : List Nat) (p : Proposal) : List QueuedPartial :=
  (n.cands.find? (·.id == p.cid)).toList.flatMap fun c =>
    p.rows.flatMap fun (k, row) =>
      (peers.filter (· != n.id)).map fun recipient => ⟨row.commitment, k, recipient, queueDeadline n c, row⟩

private def publish (state : State) (proposed : Ledger.Sys) (effects : List Kernel.Effect)
    (plans : List Proposal) (peers : List Nat) : Option (State × List Kernel.Exp) :=
  let entries := plans.flatMap fun p => p.rows.map (·.2)
  let sent := Federation.fanout state.live.world effects
  if entries.map project == sent then
    let journal := (entries.filter fun p => !state.history.journal.contains p).eraseDups ++ state.history.journal
    let cohort := if entries.any (fun p => p.role == .automatic) then
      state.history.cohort.or (some (cohortAt currentCohort state.history))
      else state.history.cohort
    let history := { state.history with
      journal := journal
      cohort := cohort
      generation := state.history.generation + (if entries.all state.history.journal.contains then 0 else 1) }
    some ({ state with live := proposed, history,
                        queued := state.queued ++ plans.flatMap (queueRows state.live.world.node peers) }, sent)
  else none

@[req "SPN-38"]
theorem publish_records_before_fanout {s : State} {proposed : Ledger.Sys} {effects : List Kernel.Effect}
    {plans : List Proposal} {peers : List Nat} {next : State} {sent : List Kernel.Exp}
    (ok : publish s proposed effects plans peers = some (next, sent)) :
    sent = Federation.fanout s.live.world effects ∧ next.live = proposed ∧
    s.history.journal ⊆ next.history.journal ∧
    ∀ x ∈ sent, ∃ p ∈ next.history.journal, project p = x := by
  unfold publish at ok
  dsimp only at ok
  split at ok
  · rename_i binds
    cases ok
    refine ⟨rfl, rfl, fun _ old => List.mem_append_right _ old, ?_⟩
    intro x hx
    rw [← beq_iff_eq.mp binds] at hx
    obtain ⟨p, member, rfl⟩ := List.mem_map.mp hx
    refine ⟨p, ?_, rfl⟩
    by_cases old : p ∈ s.history.journal
    · exact List.mem_append_right _ old
    · exact List.mem_append_left _ (List.mem_eraseDups.mpr
        (List.mem_filter.mpr ⟨member, by simp [old]⟩))
  · contradiction

/-- Each failed plan is removed before projection. Caller-provided withheld, quota-starved,
and ladder values are overwritten. All accepted rows come from the authenticated rung and
the local signer; the permit only confirms those exact rows have already been reserved. -/
def releasePlans (rule : AccountingRule) (lc : Ladder.Cfg) (r : Kernel.Rules)
    (env : Kernel.Env) (s : State) (pass : ReleasePass) (o : Observation) (permit : Permit) : List Proposal :=
  let n := s.live.world.node
  let intact := !s.history.journalFault && !(r.poison == .asserted && n.poisoned)
  let checked := o.coherent s.history && permit.stamp == o.stamp
  -- Already signed singleton work uses its applicable current observation. The Lockdown gate
  -- for new signing was at ingress, and an automatic snapshot fault cannot withhold these rows.
  let plan := fun h (c : Kernel.Cand) =>
    if (n.cands.filter (·.id == c.id)).length != 1 then none
    else (candidateProposal rule lc r env o n h pass c).filter fun p =>
      p.rows.all (fun (_, row) => rowAllowed rule o h permit lc.pre.sweep.pct row)
  let others := if intact then (n.cands.filter (!·.isEscape)).filterMap (plan s.history) else []
  let h := { s.history with journal := (others.flatMap fun p => p.rows.map (·.2)) ++ s.history.journal }
  if intact then n.cands.filterMap (fun c =>
    if c.isEscape then (if checked then plan h c else none) else others.find? (·.cid == c.id)) else []

def releaseEnv (env : Kernel.Env) (n : Kernel.Node) (plans : List Proposal) : Kernel.Env :=
  let ready := plans.map (·.cid)
  { env with
    withheld := (n.cands.filter fun c => c.isEscape && !ready.contains c.id).map (·.id)
    starved := (n.cands.filter fun c => !ready.contains c.id).map (·.id)
    ladder := plans.map fun p => (p.cid, p.track, p.indices) }

@[req "SPN-38"]
def releaseWith (rule : AccountingRule) (lc : Ladder.Cfg) (g : Ledger.Guards)
    (cfg : Ledger.Config) (r : Kernel.Rules) (env : Kernel.Env) (s : State)
    (pass : ReleasePass) (o : Observation) (permit : Permit) : Option (State × List Kernel.Exp) :=
  let plans := releasePlans rule lc r env s pass o permit
  let checkedEnv := releaseEnv env s.live.world.node plans
  let projected := Ledger.sysStep g cfg r checkedEnv s.live pass.event
  publish s projected.1 projected.2 plans lc.pre.sweep.keys

@[req "SPN-38"]
def releaseStep := releaseWith currentAccounting

def JournalCovers (h : History) (x : Kernel.Exp) : Prop :=
  ∃ row ∈ h.journal, project row = x

@[req "DUR-29"]
theorem released_world_has_journal {rule : AccountingRule} {lc : Ladder.Cfg} {g : Ledger.Guards}
    {cfg : Ledger.Config} {r : Kernel.Rules} {env : Kernel.Env} {s next : State}
    {pass : ReleasePass} {o : Observation} {permit : Permit} {sent : List Kernel.Exp}
    (ok : releaseWith rule lc g cfg r env s pass o permit = some (next, sent))
    (initial : ∀ x ∈ s.live.world.exposure, x.signer = s.live.world.node.id → JournalCovers s.history x) :
    ∀ x ∈ next.live.world.exposure, x.signer = s.live.world.node.id → JournalCovers next.history x := by
  obtain ⟨published, state, keeps, included⟩ := publish_records_before_fanout ok
  intro x exposed localRow
  rw [state] at exposed
  have belongs : x ∈ s.live.world.exposure ∨ x ∈ sent := by
    cases pass <;>
      simp only [ReleasePass.event, Ledger.sysStep, Ledger.refusedByBudget, Bool.false_eq_true, if_false]
        at exposed published
    all_goals
      rcases Federation.step_exposure r _ s.live.world _ exposed with old | queued | peer | external
      · exact .inl old
      · apply Or.inr
        rw [published]
        exact List.mem_flatMap.mpr ⟨x, queued, List.mem_cons_self ..⟩
      · obtain ⟨_, _, _, _, impossible, _⟩ := peer
        cases impossible
      · obtain ⟨_, _, _, _, impossible⟩ := external
        cases impossible
  rcases belongs with old | sentHere
  · obtain ⟨row, was, binds⟩ := initial x old localRow
    exact ⟨row, keeps was, binds⟩
  · exact included x sentHere

/-- Project one endpoint attempt the existing scheduler is due to make. The argument binds the
exact dispatch to its queued message and carries the scheduler's clock sample. -/
@[req "DUR-29"]
def transport (r : Kernel.Rules) (s : State) (now : Wall) (slot : Nat)
    (message : QueuedPartial) : Option QueuedPartial :=
  let n := s.live.world.node
  if !(r.poison == .asserted && n.poisoned) && !s.history.journalFault &&
      now.atOrBefore message.deadline && message.row.signer == n.id && message.row.bound &&
      message.commitment == message.row.commitment &&
      s.queued[slot]? == some message && s.history.journal.contains message.row then some message else none

@[req "DUR-29"]
theorem transport_exact {r : Kernel.Rules} {s : State} {now : Wall} {slot : Nat}
    {offered sent : QueuedPartial} (ok : transport r s now slot offered = some sent) :
    s.queued[slot]? = some sent ∧ sent.row ∈ s.history.journal ∧ sent.commitment = sent.row.commitment := by
  unfold transport at ok
  dsimp only at ok
  split at ok
  · rename_i guards
    cases ok
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at guards
    exact ⟨guards.1.2, guards.2, guards.1.1.2⟩
  · contradiction

/-- The single-candidate expiry lookup and its ledger update apply on retained receipts too.
The caller supplies the authenticated peer row at the receipt boundary. -/
@[req "NCH-24"]
def receivePeer (g : Ledger.Guards) (cfg : Ledger.Config) (env : Kernel.Env) (s : State)
    (x : Kernel.Exp) : State :=
  if x.signer == s.live.world.node.id then s else
    { s with live := ReceiptExpiry.sysRecv g cfg env s.live x.msg x.input x.signer x.cid }

theorem receipt_keeps_journal (g : Ledger.Guards) (cfg : Ledger.Config) (env : Kernel.Env)
    (s : State) (x : Kernel.Exp) :
    (receivePeer g cfg env s x).history.journal = s.history.journal := by
  unfold receivePeer
  split <;> rfl

structure StoredWitness where
  lifetime : Nat
  rung : Nat
  row : Partial

/-- Projection of one node's canonical PSBTs. The registry owner supplies the current
lifetime for each commitment, with a fresh identity at every birth even under the same
commitment. Rows carry the exact bytes from ingress or the first accepted receipt for
their slot in that lifetime. The projection may retain old rows for comparison. -/
structure WitnessStore where
  node : Nat
  currentLifetime : Nat → Option Nat
  rows : List StoredWitness := []

/-- Capture an authenticated, admitted row. `NCH-25` says a duplicate "never displaces
the first". A new lifetime starts with empty slots. -/
@[req "NCH-25"]
def WitnessStore.retain (store : WitnessStore) (rung : Nat) (row : Partial) : WitnessStore :=
  match store.currentLifetime row.commitment with
  | none => store
  | some lifetime =>
    if store.rows.any (fun p => p.lifetime == lifetime && p.rung == rung &&
        p.row.commitment == row.commitment && p.row.input == row.input && p.row.signer == row.signer)
    then store else { store with rows := store.rows ++ [⟨lifetime, rung, row⟩] }

@[req "NCH-25"]
def exactPossession (store : WitnessStore) (self cid rung : Nat) (v : Variant)
    (held : List Authority.Sig) : List Partial :=
  if store.node != self then [] else
    match store.currentLifetime cid with
    | none => []
    | some lifetime => store.rows.filterMap fun p =>
      let row := p.row
      if p.lifetime == lifetime && p.rung == rung &&
          row == v.row cid row.signer row.input row.signature && row.bound &&
          held.contains ⟨row.sighash, row.input, row.signer⟩
      then some row else none

def localRecorded (h : History) (self cid : Nat) (row : Partial) : Bool :=
  row.signer != self || (row.commitment == cid && h.journal.contains row)

/-- Use the current resident's exact held rows and require exact journal membership for
local witnesses. -/
@[req "DUR-29"]
def eligiblePossession (h : History) (store : WitnessStore) (self cid rung : Nat)
    (v : Variant) (held : List Authority.Sig) : List Partial :=
  (exactPossession store self cid rung v held).filter (localRecorded h self cid)

@[req "DUR-29"]
theorem eligible_local_recorded {h : History} {store : WitnessStore} {self cid rung : Nat}
    {held : List Authority.Sig} {v : Variant} {row : Partial}
    (eligible : row ∈ eligiblePossession h store self cid rung v held) (localSigner : row.signer = self) :
    row.commitment = cid ∧ row ∈ h.journal := by
  have recorded := (List.mem_filter.mp eligible).2
  simpa [localRecorded, localSigner] using recorded

/-- The symbolic signature projection retains input and signer after checking the canonical
row and, on the journaled path, the exact local journal row. -/
def projectPossession (rows : List Partial) : List Authority.Sig :=
  rows.map fun p => ⟨p.sighash, p.input, p.signer⟩

inductive FinalizationRank | eligible | held
  deriving DecidableEq

@[req "DUR-28"]
def currentFinalizationRank : FinalizationRank := .eligible

@[req "DUR-28"]
def projectedRank (rule : FinalizationRank) (cfg : RungAssembly.Cfg) (n : Kernel.Node)
    (c : Kernel.Cand) (h : History) (held : List Authority.Sig) (store : WitnessStore)
    (l : CheckedLadder) : Option Nat :=
  RungAssembly.finalAtWith cfg n c fun k => projectPossession ((l.variants[k]?.map fun v =>
    match rule with
    | .eligible => eligiblePossession h store n.id c.id k v held
    | .held => exactPossession store n.id c.id k v held).getD [])

def selectWitnesses (keys : List Nat) (t : Nat) (v : Variant) (rows : List Partial) : List Partial :=
  (List.range v.rung.tx.inputs.length).flatMap fun input =>
    ((keys.eraseDups).filterMap fun signer => rows.find? fun row =>
      row.input == input && row.signer == signer).take t

structure AssemblyPermit where
  stamp : ViewStamp
  pass : Nat
  node : Nat
  commitment : Nat
  index : Nat
  exact : Variant
  witnesses : List Partial
  deriving DecidableEq

structure AssemblyState where
  projected : RungAssembly.State
  passAt : Nat → Option Nat := fun _ => none
  prepared : List AssemblyPermit := []
  broadcasts : List AssemblyPermit := []

/-- At the driver boundary, advance the node's pass identity on entry to each fire or
ladder pass, including a pass that has no more releases to queue. `sw` is the driver's
current sweep projection. The pass identity is independent of the clocks and view. -/
@[req "SPN-39"]
def beginPass (st : AssemblyState) (i : Nat) (sw : Sweep.State) : AssemblyState :=
  { st with projected := { st.projected with sw }
            passAt := fun j => if j == i then some ((st.passAt j).getD 0 + 1) else st.passAt j }

@[req "DUR-29"]
def assembleWithRank (rankRule : FinalizationRank) (rule : AccountingRule)
    (cfg : RungAssembly.Cfg) (r : Kernel.Rules) (st : AssemblyState)
    (t : Sweep.Trace) (h : History) (o : Observation) (store : WitnessStore)
    (weights : Variant → List Partial → List Nat)
    (i cid m : Nat) : Option (AssemblyState × AssemblyPermit) := do
  let pass ← st.passAt i
  let sw := st.projected.sw
  let n := (sw.fed.worlds i).node
  let c ← RungAssembly.escapeAt n cid
  if !(o.coherent h && sw.obs i == some o.backend) then none else do
    let l ← checkLadder rule cfg.lc.pre o h n c
    let held := RungAssembly.heldAt sw t i
    if projectedRank rankRule cfg n c h held store l != some m then none else do
      let v ← l.variants[m]?
      let tx := v.rung.tx
      let selected := selectWitnesses cfg.lc.pre.sweep.keys n.t v (eligiblePossession h store n.id c.id m v held)
      let witness := weights v selected
      let vs := Assembly.exactVsize { cfg.asm with witnesses := fun _ => witness } tx
      if Authority.quorum cfg.lc.pre.sweep.keys n.t tx (projectPossession selected) &&
          l.covers v cfg.lc.pre.sweep.pct && witness.length == tx.inputs.length &&
          0 < vs && PreRelease.feeOk cfg.lc.pre vs tx &&
          ancestryAt cfg.lc.pre.sweep o c m tx && Assembly.packageOk cfg.asm o.backend tx &&
          Lifecycle.quiet o.backend c m then
        let p := ⟨o.stamp, pass, i, cid, m, v, selected⟩
        some ({ st with projected := RungAssembly.apply r st.projected (.assemble i cid m),
                        prepared := p :: st.prepared }, p)
      else none

/-- Successful retained assembly uses the projected rank at the actual resident's latch
and selects witnesses from that rung's eligible possession. The alternate rank only
changes the walk. -/
@[req "DUR-28"]
theorem assemble_uses_projected_rank {rankRule : FinalizationRank} {rule : AccountingRule}
    {cfg : RungAssembly.Cfg} {r : Kernel.Rules} {st next : AssemblyState} {t : Sweep.Trace}
    {h : History} {o : Observation} {store : WitnessStore} {weights : Variant → List Partial → List Nat}
    {i cid m : Nat} {permit : AssemblyPermit}
    (ok : assembleWithRank rankRule rule cfg r st t h o store weights i cid m = some (next, permit)) :
    let sw := st.projected.sw
    let n := (sw.fed.worlds i).node
    let held := RungAssembly.heldAt sw t i
    ∃ c l v, RungAssembly.escapeAt n cid = some c ∧ checkLadder rule cfg.lc.pre o h n c = some l ∧
      projectedRank rankRule cfg n c h held store l = some m ∧ l.variants[m]? = some v ∧
      st.passAt i = some permit.pass ∧ permit.exact = v ∧
      permit.witnesses = selectWitnesses cfg.lc.pre.sweep.keys n.t v (eligiblePossession h store n.id c.id m v held) := by
  unfold assembleWithRank at ok
  obtain ⟨pass, entered, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c, hc, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · contradiction
  obtain ⟨l, hl, ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i ranked
  obtain ⟨v, hv, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · cases ok
    exact ⟨c, l, v, hc, hl, by simpa [bne_iff_ne] using ranked, hv, entered, rfl, rfl⟩
  · contradiction

@[req "DUR-29"]
def assembleWith := assembleWithRank currentFinalizationRank

@[req "DUR-29"]
def assemble := assembleWith currentAccounting

@[req "DUR-29"]
def sendOk (rule : AccountingRule) (cfg : RungAssembly.Cfg) (r : Kernel.Rules) (env : Kernel.Env) (st : AssemblyState)
    (h : History) (saved : AssemblyPermit) (o : Observation) : Bool :=
  let n := (st.projected.sw.fed.worlds saved.node).node
  st.passAt saved.node == some saved.pass && st.prepared.contains saved && saved.stamp == o.stamp && o.coherent h &&
    !h.journalFault && !h.retirementFault &&
    !(r.poison == .asserted && n.poisoned) &&
    n.sweepActive && n.selected.any (fun e => e.1 == saved.commitment && e.2) &&
    saved.witnesses.all (localRecorded h n.id saved.commitment) &&
    RungAssembly.sendOk r env st.projected saved.node saved.commitment saved.index &&
    (RungAssembly.escapeAt n saved.commitment).any (fun c =>
      Lifecycle.quiet o.backend c saved.index &&
      (o.exactAt cfg.lc.pre.sweep.book c saved.index) == some saved.exact &&
      (checkLadder rule cfg.lc.pre o h n c).any (fun l => l.covers saved.exact cfg.lc.pre.sweep.pct))

@[req "DUR-29"]
def sendWith (rule : AccountingRule) (cfg : RungAssembly.Cfg) (r : Kernel.Rules) (env : Kernel.Env) (st : AssemblyState)
    (h : History) (saved : AssemblyPermit) (o : Observation) : Option AssemblyState :=
  if sendOk rule cfg r env st h saved o then
    some { st with
      projected := RungAssembly.apply r st.projected (.send saved.node env saved.commitment saved.index)
      broadcasts := saved :: st.broadcasts
      prepared := st.prepared.filter fun p => p.node != saved.node || p.commitment != saved.commitment }
  else none

@[req "DUR-29"]
def send := sendWith currentAccounting

@[req "DUR-29"]
theorem send_records_exact_witnesses {rule : AccountingRule} {cfg : RungAssembly.Cfg}
    {r : Kernel.Rules} {env : Kernel.Env} {st next : AssemblyState} {h : History}
    {saved : AssemblyPermit} {o : Observation}
    (ok : sendWith rule cfg r env st h saved o = some next) :
    next.broadcasts = saved :: st.broadcasts ∧
    ∀ p ∈ saved.witnesses, p.signer = (st.projected.sw.fed.worlds saved.node).node.id →
      p.commitment = saved.commitment ∧ p ∈ h.journal := by
  unfold sendWith at ok
  split at ok
  · rename_i checked
    cases ok
    refine ⟨rfl, ?_⟩
    have rows : saved.witnesses.all
        (localRecorded h (st.projected.sw.fed.worlds saved.node).node.id saved.commitment) = true := by
      simp only [sendOk, Bool.and_eq_true] at checked
      exact checked.1.1.2
    intro p member localSigner
    have recorded := List.all_eq_true.mp rows p member
    simpa [localRecorded, localSigner] using recorded
  · contradiction

@[req "DUR-29"]
theorem send_refuses_changed_view (cfg : RungAssembly.Cfg) (r : Kernel.Rules) (env : Kernel.Env)
    (st : AssemblyState) (h : History) (saved : AssemblyPermit) (now : Observation)
    (changed : saved.stamp ≠ now.stamp) : send cfg r env st h saved now = none := by
  simp [send, sendWith, sendOk, changed]

@[req "SPN-39"]
theorem send_refuses_later_pass (cfg : RungAssembly.Cfg) (r : Kernel.Rules) (env : Kernel.Env)
    (st : AssemblyState) (h : History) (saved : AssemblyPermit) (now : Observation) (sw : Sweep.State)
    (assembledHere : st.passAt saved.node = some saved.pass) :
    send cfg r env (beginPass st saved.node sw) h saved now = none := by
  simp [send, sendWith, sendOk, beginPass, assembledHere]

end BtcPolicy.RetainedRelease
