import BtcPolicy.EscapeDest
import BtcPolicy.EvictionOrigin
import BtcPolicy.Exhibits.Fixtures
/-! The exhibits of the law "Escape destination" (`BtcPolicy.EscapeDest`), on runs of section 30's layer
(`ReceiptLifecycle.Execution`) from `ReceiptLifecycle.Fresh`: honest nodes 1, 2 and 3 of `Exhibits.EndToEnd`, each at
threshold 2, keys 1, 2 and 3, the request `Exhibits.Ingress.req0` (its hot spend `sp0`, its Escape `es0`) checked by
`RungIngress.check` (`RungIngress.check_ofPlain`), and the vault over `Exhibits.CommonRun.book`.

**Rule and configuration values.** The runs take `rE`, the kernel's rule values as they stand written out field by
field, `gE`, the Hot ledger's guard values written out, and a configuration whose coverage, ancestry and cursor choices
are written out, so that the workflow's flips of the `current` values do not reach these exhibits. A claw-back here is
checked by `RungIngress.CheckedTrace` under `Classification.current`; the claw-back the useful run registers has no
vault-derived output, so it is checked under either value of that parameter, and no exhibit here discharges the value.
Every member here has outputs of one destination class, so no exhibit reads `Classification.classify`'s mixed arm.

**What is decided.** `useful_run`: every premise of `EscapeDest.escape_submitted` and
`EscapeDest.clawback_submitted_quiet` on one quiet run, with a real Escape submission (node 1's rung send of the
Escape's base) and a real claw-back submission (node 1's kernel send of a checked claw-back); `escape_on_run` and
`clawback_on_run` apply the two theorems there. `eviction_keeps`: a run with an evicting delivery and a re-registration
after it, where the invariant holds of the re-registered records (`EscapeDest.layer_strong`). `rebirth_sends_hot`: the
premise `Kernel.Registration.preserve` is needed; under the withdrawn `rebirth`, with one commitment id shared by a
spend and an Escape, a checked run submits a hot-class transaction as an Escape (`rebirth_not_escape`), and under the
rule as it stands the same schedule is not legal.

**Controls.** `tools/check_retained_controls.py` flips `EscapeDest.currentGate` to its twin `withHot` and
`EscapeDest.currentClaw` to its twin `keepChange`, and requires exactly `third_descriptor_refused` and `change_refused`
to be decided false. `withHot_submits` and `keepChange_submits` decide the twins' runs, which submit an Escape paying a
hot descriptor and a claw-back keeping vault change.

**After an eviction** (`BtcPolicy.EvictionOrigin`). `clawback_run_evicts`: a run whose claw-back is evicted at node 1,
re-registered there under the same id, assembled again and sent, which `EscapeDest.clawback_submitted_quiet` does not
reach; `clawback_after_eviction` applies `EvictionOrigin.clawback_submitted` there. `reregistered_unassembled`: the same
run without the second assembly submits nothing. The control flips `EvictionOrigin.currentEvict` to its twin `keeps` and
requires exactly `evicted_unsent` to be decided false; `keeps_submits` decides the twin's run. -/

namespace BtcPolicy.Exhibits.EscapeDest
open BtcPolicy.Clocks BtcPolicy.Kernel
open BtcPolicy.Sweep (Backend)
open BtcPolicy.Kernel.RegistrationCases (env0 envFire envLate envAt)
open BtcPolicy.Exhibits.Ingress (ctx0 req0 sp0 es0 spendPsbt escPsbt rung checked_pair)
open BtcPolicy.Exhibits.EndToEnd (honest v st0 st0_fresh fire assemble send part envHeld)

/-! ## Rule values, configuration and members, written out -/

/-- The kernel's rule values as they stand, written out field by field. -/
def rE : Rules :=
  { retire := .byMono, reauth := .beforeSend, poison := .asserted, defeat := .terminalFlag,
    traversal := .always, dynamics := .dynamic, registration := .preserve, refusedOpening := .acceptedOnly,
    inheritance := .inherit, intentRetention := .tombstones, ingressTime := .duressOnly, startSeed := .ratchet,
    hotDomain := .notClosed, acceptRead := .registered, entryTarget := .escapeRole, expiryRead := .registered,
    closeTime := .ratchet, driverTime := .ratchet, clampOn := .priorArm, holdCheck := .hotClock,
    pendingSource := .record }

/-- The same with the withdrawn registration rule. -/
def rReb : Rules := { rE with registration := .rebirth }

/-- The Hot ledger's guard values as they stand, written out, and a cap no acceptance here reaches. -/
def gE : Ledger.Guards := { settlement := .retainOnMempool, release := .acceptedAdmission, refund := .onCollection }
def lcfgE : Ledger.Config := { cap := 1000000, window := 600 }

/-- A claw-back over the vault's coin paying the escape wallet only. -/
def clawM : Ingress.Member := rung 97 Ingress.escapeSequence
def qC : Ingress.ClawbackRequest := { member := clawM, expiry := 300 }
/-- A claw-back that keeps vault change: 50 to the escape wallet, 47 back to the vault. -/
def burnM : Ingress.Member :=
  ⟨{ escPsbt with txOutputs := [⟨[10, 0], 50⟩, ⟨[12, 0], 47⟩], outputHints := [false, false] }, 2, 0, none⟩
def qB : Ingress.ClawbackRequest := { member := burnM, expiry := 300 }
/-- An Escape that pays a hot descriptor, a third one: 50 to an allowlisted hot output, 48 back to the vault. -/
def hotEsM : Ingress.Member :=
  ⟨{ escPsbt with txOutputs := [⟨[11, 1], 50⟩, ⟨[12, 0], 48⟩], outputHints := [false, false] }, 2, 0, none⟩
def qH : RungIngress.Request :=
  { spend := req0.spend, escape := ⟨hotEsM, 0⟩, expiry := 250, fireAt := req0.fireAt }

def clawTx : Tx := Ingress.tx ctx0 clawM
def burnTx : Tx := Ingress.tx ctx0 burnM
def hotEsTx : Tx := Ingress.tx ctx0 hotEsM

/-- The book of the common run with each transaction here delivering what the Escape delivers: the book is a
configuration input. -/
def bookE : Sweep.Book :=
  { CommonRun.book with
    delivered := fun tx =>
      if tx == es0.tx.id || tx == sp0.tx.id || tx == clawTx.id || tx == burnTx.id || tx == hotEsTx.id then 499800
      else 0 }
def witE (x : Nat) : List Nat :=
  if x == es0.tx.id || x == sp0.tx.id || x == clawTx.id || x == burnTx.id || x == hotEsTx.id then [476] else []
def scfgE : Sweep.Cfg :=
  { pct := Coverage.floorPct, keys := [1, 2, 3], book := bookE, creator := fun _ => 7,
    denominator := .restoreAll, external := .countedWhenSpent, ancestry := .overResident }
def preE : PreRelease.Cfg := { sweep := scfgE, legacyLen := fun _ => 100, floor := 1 }
def lcE : Ladder.Cfg := { pre := preE, quota := 600, anchor := .onF }
def cfgE : RungAssembly.Cfg := { lc := lcE, witnesses := witE, test := Assembly.core [] }

def b0 : Backend := CommonRun.inst v
def stE : Lifecycle.State := { cs := { sw := (st0 b0).sw } }
def X0 : ReceiptLifecycle.State := { ls := stE, leds := fun _ => [] }

theorem X0_fresh : ReceiptLifecycle.Fresh honest X0 :=
  ⟨⟨⟨(st0_fresh b0).1, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩

/-- The claw-back candidate `Ingress.checkClawback` builds for `qC`. -/
def xC : Cand :=
  { id := ctx0.commitId (Encode.encode (Ingress.clawCommitment ctx0 qC)), tx := clawTx, hot := false,
    quorum := false, frozen := false, terminal := false, settled := false, broadcast := false,
    released := false, heldSigners := [], packageOk := false, fireAt := none,
    windowClose := none, expiry := Wall.sample qC.expiry }

/-- An acceptance of request `r` at node `i`: the pair `RungIngress.check` hands the kernel. -/
def acc (r : RungIngress.Request) (i cid : Nat) (d : Bool) (env : Env := env0) : Sweep.Step :=
  match RungIngress.check ctx0 true r with
  | .accepted sp es => .fed (.process i env (.accept cid d (Wall.sample 200) sp es))
  | _ => .fed (.process i env .tick)

/-! ## Running a schedule on section 30's layer -/

def run (r : Rules) (ss : List RungAssembly.Step) : ReceiptLifecycle.Trace × ReceiptLifecycle.State :=
  ReceiptLifecycle.record cfgE.lc.pre.sweep.keys gE lcfgE r [] X0 (ss.map fun s => (s, none))
def legal (r : Rules) (ss : List RungAssembly.Step) : Bool :=
  ReceiptLifecycle.legal cfgE gE lcfgE r honest [] X0 (ss.map fun s => (s, none))
def fedT (r : Rules) (ss : List RungAssembly.Step) : Federation.Trace := ReceiptQuota.fedT gE lcfgE (run r ss).1
def quiet (r : Rules) (ss : List RungAssembly.Step) : Bool := ReceiptLifecycle.quietRun gE lcfgE r (run r ss).1

/-- Each fire pass with the verdict computed at its own state, then the rung steps after the first `n` sweep steps. -/
def sched (r : Rules) (raw : List Sweep.Step) (n : Nat) (rung : List RungAssembly.Step) : List RungAssembly.Step :=
  let f := LadderRelease.fill lcE r [] stE.cs.sw raw
  (f.take n).map .base ++ rung ++ (f.drop n).map .base

theorem execution_of {r : Rules} {ss : List RungAssembly.Step} (h : legal r ss = true) :
    ReceiptLifecycle.Execution cfgE gE lcfgE r honest (run r ss).1 (run r ss).2 :=
  ReceiptLifecycle.execution_of_legal (.init X0 X0_fresh) h

/-- Whether every acceptance of a run is `RungIngress.check`'s on one of the requests, and every claw-back `xC`. -/
def checkedB (c : Ingress.Ctx) (qs : List RungIngress.Request) (t : Federation.Trace) : Bool :=
  (Ingress.acceptPairs t).all (fun p => qs.any fun q => RungIngress.check c true q == .accepted p.1 p.2) &&
    (Ingress.clawCands t).all (· == xC)

theorem checked_of {c : Ingress.Ctx} {qs : List RungIngress.Request} {t : Federation.Trace}
    (h : checkedB c qs t = true) (hx : Ingress.checkClawback c Classification.current qC = some xC) :
    RungIngress.CheckedTrace c t := by
  simp only [checkedB, Bool.and_eq_true] at h
  refine RungIngress.checkedTrace_of c t qs [qC] h.1 ?_
  rw [List.all_eq_true]
  intro x hx'
  have : x = xC := by simpa using List.all_eq_true.1 h.2 x hx'
  subst this
  simp [hx]

/-! ## The useful run: an Escape and a claw-back submitted -/

def envArm : Env := envAt 95 30
/-- Nodes 1 and 2 take the checked request under the duress PIN, relay it and arm at their holder decisions. -/
def armDuress : List Sweep.Step :=
  [acc (RungIngress.Request.ofPlain req0) 1 10 true, acc (RungIngress.Request.ofPlain req0) 2 10 true,
   .fed (.emit 1 10), .fed (.emit 2 10), .fed (.deliver 1 envArm ⟨2, 10⟩), .fed (.deliver 2 envArm ⟨1, 10⟩)]
/-- Each reads the vault and fires, which releases the Escape; node 2's partial reaches node 1. -/
def escRaw : List Sweep.Step :=
  armDuress ++ [.observe 1 b0, fire 1 envFire, .observe 2 b0, fire 2 envFire,
    .fed (.deliverPartial 1 envFire (part es0 2))]
/-- Then both take the checked claw-back, read the vault and fire; node 2's partial reaches node 1, which assembles
and sends it. -/
def clawRaw : List Sweep.Step :=
  [.fed (.process 1 envFire (.clawback xC)), .fed (.process 2 envFire (.clawback xC)),
   .observe 1 b0, .observe 2 b0, fire 1 envFire, fire 2 envFire,
   .fed (.deliverPartial 1 envFire (part xC 2)), assemble 1 xC.id envFire, send 1 xC.id envFire]
/-- After the Escape's release, node 1 assembles the Escape's base as rung 0 and sends it. -/
def useful : List RungAssembly.Step :=
  sched rE (escRaw ++ clawRaw) escRaw.length [.assemble 1 es0.id 0, .send 1 envFire es0.id 0]

/-- **Every premise at once.** The useful run is legal on section 30's layer from its fresh start, every step quiet,
every acceptance `RungIngress.check`'s on `req0` and the one claw-back `Ingress.checkClawback`'s on `qC`; node 1
submits the Escape on the rung path and the claw-back on the kernel path. The claw-back member has no vault-derived
output. -/
@[req "CHN-14"]
theorem useful_run :
    legal rE useful = true ∧ quiet rE useful = true ∧
      checkedB ctx0 [RungIngress.Request.ofPlain req0] (fedT rE useful) = true ∧
      Ingress.checkClawback ctx0 .required qC = some xC ∧
      (run rE useful).2.ls.subs = [(1, false, clawTx), (1, true, es0.tx)] ∧
      (Ingress.outputs ctx0 clawM).all (fun o => !Classification.inVault o) = true := by
  decide +kernel

/-- A claw-back shape `CHN-35`'s rule as it stands admits is admitted under either value. -/
theorem shape_of_required {s : List Nat} {lt : Nat} {outs : List Classification.Output} (rule : Classification.NoChange)
    (h : Classification.validateRequestShape .required (.clawback s lt outs) = true) :
    Classification.validateRequestShape rule (.clawback s lt outs) = true := by
  cases rule
  · exact h
  · simp only [Classification.validateRequestShape, Classification.clawbackOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, by first | rfl | trivial⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- So a claw-back the check takes under the rule as it stands it takes under either value, with the same candidate:
the useful run is checked whatever `Classification.current` holds. -/
theorem checkClawback_of_required {ctx : Ingress.Ctx} {q : Ingress.ClawbackRequest} {c : Cand}
    (rule : Classification.NoChange) (h : Ingress.checkClawback ctx .required q = some c) :
    Ingress.checkClawback ctx rule q = some c := by
  have hreq : Ingress.clawbackFault ctx .required q.member = none := by
    unfold Ingress.checkClawback at h
    split at h
    · cases h
    · split at h
      · cases h
      · assumption
  have hf : Ingress.clawbackFault ctx rule q.member = Ingress.clawbackFault ctx .required q.member := by
    rw [hreq]
    unfold Ingress.clawbackFault at hreq ⊢
    obtain ⟨hu, hr⟩ := Ingress.orElse_none hreq
    obtain ⟨he, hr⟩ := Ingress.orElse_none hr
    rw [hu, he]
    have hs : Classification.validateRequestShape .required (.clawback (q.member.psbt.txInputs.map (·.sequence))
        q.member.lockTime (Ingress.outputs ctx q.member)) = true := by
      cases hv : Classification.validateRequestShape .required (.clawback (q.member.psbt.txInputs.map (·.sequence))
          q.member.lockTime (Ingress.outputs ctx q.member))
      · rw [hv] at hr; cases hr
      · rfl
    simp [shape_of_required rule hs]
  unfold Ingress.checkClawback at h ⊢
  rw [hf]
  exact h

theorem useful_checked : RungIngress.CheckedTrace ctx0 (fedT rE useful) :=
  checked_of useful_run.2.2.1 (checkClawback_of_required _ useful_run.2.2.2.1)

/-- **The Escape half on that run** (`EscapeDest.escape_submitted`): node 1's Escape submission is an honest node's rung
send of an Escape-role resident that is not hot, and its transaction is a checked member's that pays as the law reads
it. -/
@[req "CHN-14"]
theorem escape_on_run :
    1 ∈ honest ∧ ∃ m, es0.tx = Ingress.tx ctx0 m ∧ EscapeDest.Checked ctx0 m ∧ EscapeDest.EscapePays ctx0 m := by
  have h := useful_run
  obtain ⟨hi, -, m, hm, hk, hp⟩ := EscapeDest.escape_submitted (r := rE) rfl (execution_of h.1) useful_checked
    (i := 1) (t := es0.tx) (by rw [h.2.2.2.2.1]; simp)
  exact ⟨hi, m, hm, hk, hp⟩

/-- **The claw-back half on that run** (`EscapeDest.clawback_submitted_quiet`): node 1's kernel-path submission is of a
resident that is not Escape-role, a hot spend or a claw-back record, a claw-back's transaction a checked member's with
the no-change verdict under the rule as it stands; the resident here is the claw-back record. -/
@[req "CHN-35"]
theorem clawback_on_run :
    1 ∈ honest ∧ ∃ T₁ T₂ st₀ env cid lab,
      ReceiptLifecycle.forget gE lcfgE (run rE useful).1 =
        T₂ ++ (st₀, .base (.fed (.process 1 env (.send cid))), lab) :: T₁ ∧
      ∃ c ∈ (st₀.cs.sw.fed.worlds 1).node.cands, c.id = cid ∧ c.tx = clawTx ∧ c.isEscape = false ∧
        ((Assembly.classOf c = .spend ∧ c.hot = true) ∨
          (Assembly.classOf c = .clawback ∧ ∃ m, clawTx = Ingress.tx ctx0 m ∧ EscapeDest.Checked ctx0 m ∧
            (Classification.current = .required → EscapeDest.NoChange ctx0 m))) := by
  have h := useful_run
  exact EscapeDest.clawback_submitted_quiet (r := rE) rfl (execution_of h.1)
    (ReceiptLifecycle.quietRun_quiet h.2.1) useful_checked (by rw [h.2.2.2.2.1]; simp)

/-! ## An eviction and a re-registration -/

/-- The request at a later expiry: another commitment for both members. -/
def reqC : Ingress.Request := { req0 with expiry := 400 }
/-- Nodes 1 and 2 take `req0`; signer 3's key is copied and a partial made with it reaches node 1 at wall 201, past the
pair's signed expiry, so node 1's lookup evicts its spend; node 1 then takes the request at a later expiry. -/
def evSched : List RungAssembly.Step :=
  [.base (acc (RungIngress.Request.ofPlain req0) 1 10 false), .base (acc (RungIngress.Request.ofPlain req0) 2 10 false),
   .base (.fed (.extract 3)), .base (.fed (.forge (part sp0 3))), .base (.fed (.deliverPartial 1 envLate (part sp0 3))),
   .base (acc (RungIngress.Request.ofPlain reqC) 1 30 false)]

/-- **The invariant across an eviction and a re-registration** (`EscapeDest.layer_strong`). The run is legal and
checked; its fifth step is a delivery node 1's lookup evicts on, which removes the spend; the re-registration births the
new pair beside the Escape that stayed. Every resident of node 1 at the end, the re-registered Escape included, is
`EscapeDest.Strong`. -/
@[req "CHN-32"]
theorem eviction_keeps :
    legal rE evSched = true ∧
      ((run rE evSched).1.map fun a => ReceiptLifecycle.evictsStep a.1 a.2.1) =
        [false, true, false, false, false, false] ∧
      checkedB ctx0 [RungIngress.Request.ofPlain req0, RungIngress.Request.ofPlain reqC] (fedT rE evSched) = true ∧
      (((run rE evSched).2.ls.cs.sw.fed.worlds 1).node.cands.map (·.id)) =
        [(Ingress.cand ctx0 reqC reqC.spend true reqC.fireAt).id, (Ingress.cand ctx0 reqC reqC.escape false none).id,
          es0.id] ∧
      ∀ c ∈ ((run rE evSched).2.ls.cs.sw.fed.worlds 1).node.cands, EscapeDest.Strong ctx0 c := by
  have h : legal rE evSched = true ∧
      ((run rE evSched).1.map fun a => ReceiptLifecycle.evictsStep a.1 a.2.1) =
        [false, true, false, false, false, false] ∧
      checkedB ctx0 [RungIngress.Request.ofPlain req0, RungIngress.Request.ofPlain reqC] (fedT rE evSched) = true ∧
      (((run rE evSched).2.ls.cs.sw.fed.worlds 1).node.cands.map (·.id)) =
        [(Ingress.cand ctx0 reqC reqC.spend true reqC.fireAt).id, (Ingress.cand ctx0 reqC reqC.escape false none).id,
          es0.id] ∧ Ingress.clawCands (fedT rE evSched) = [] := by
    decide +kernel
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hc : RungIngress.CheckedTrace ctx0 (fedT rE evSched) := by
    simp only [checkedB, Bool.and_eq_true] at h
    exact RungIngress.checkedTrace_of ctx0 _ _ [] h.2.2.1.1 (by rw [h.2.2.2.2]; rfl)
  exact EscapeDest.layer_strong (execution_of h.1) hc (by decide)

/-! ## A claw-back sent after an eviction -/

def envPast : Env := envAt 301 240
/-- An earlier wall than `envPast`'s, the one the run began at, with the HotClock not running back. -/
def envAfter : Env := envAt 120 241
/-- Nodes 1 and 2 take the checked claw-back `xC`, read the vault and fire; node 2's partial reaches node 1, which
assembles the claw-back; signer 3's key is copied and a partial made with it reaches node 1 at wall 301, past the
claw-back's signed expiry of 300, so node 1's lookup evicts the claw-back it assembled. -/
def toEviction : List Sweep.Step :=
  [.fed (.process 1 envFire (.clawback xC)), .fed (.process 2 envFire (.clawback xC)),
   .observe 1 b0, .observe 2 b0, fire 1 envFire, fire 2 envFire,
   .fed (.deliverPartial 1 envFire (part xC 2)), assemble 1 xC.id envFire,
   .fed (.extract 3), .fed (.forge (part xC 3)), .fed (.deliverPartial 1 envPast (part xC 3))]
/-- Then node 1, at the earlier wall of `envAfter`, takes the same claw-back, which births a new record under the same
id, reads the vault and fires, and node 2's partial reaches it again. -/
def toRebirth : List Sweep.Step :=
  toEviction ++ [.fed (.process 1 envAfter (.clawback xC)), .observe 1 b0, fire 1 envAfter,
    .fed (.deliverPartial 1 envAfter (part xC 2))]
/-- Node 1's records after a schedule of sweep steps: the id, the transaction, the class and the package test of each. -/
def records (raw : List Sweep.Step) : List (Nat × Tx × Assembly.Cls × Bool) :=
  ((run rE (sched rE raw raw.length [])).2.ls.cs.sw.fed.worlds 1).node.cands.map fun c =>
    (c.id, c.tx, Assembly.classOf c, c.packageOk)
/-- A schedule of sweep steps alone, its fire passes filled. -/
def base (raw : List Sweep.Step) : List RungAssembly.Step := sched rE raw raw.length []
/-- Then node 1 assembles the new record and sends it. -/
def evictedClaw : List RungAssembly.Step := base (toRebirth ++ [assemble 1 xC.id envAfter, send 1 xC.id envAfter])

set_option maxRecDepth 20000 in
/-- **A claw-back sent after an eviction.** The run is legal on section 30's layer from its fresh start and checked; its
eleventh step, and no other, is an evicting delivery: before it node 1 holds the claw-back with its package test standing,
after it no record, and node 1 has submitted nothing. Registered again, the claw-back has no package test until it is
assembled again, and node 1's one submission is its send after that. Some step is not quiet, so
`EscapeDest.clawback_submitted_quiet` does not reach the run, and no quiet prefix of it holds the send. -/
@[req "CHN-35"]
theorem clawback_run_evicts :
    legal rE evictedClaw = true ∧
      ((run rE evictedClaw).1.map fun a => ReceiptLifecycle.evictsStep a.1 a.2.1) =
        List.replicate 6 false ++ [true] ++ List.replicate 10 false ∧
      ((run rE evictedClaw).1.all fun a => ReceiptLifecycle.Quiet gE lcfgE rE a.1 a.2.1) = false ∧
      checkedB ctx0 [] (fedT rE evictedClaw) = true ∧
      records (toEviction.take 10) = [(xC.id, clawTx, .clawback, true)] ∧ records toEviction = [] ∧
      (run rE (base toEviction)).2.ls.subs = [] ∧
      records toRebirth = [(xC.id, clawTx, .clawback, false)] ∧
      records (toRebirth ++ [assemble 1 xC.id envAfter]) = [(xC.id, clawTx, .clawback, true)] ∧
      (run rE evictedClaw).2.ls.subs = [(1, false, clawTx)] := by
  decide +kernel

/-- **The claw-back half of the law on that run** (`EvictionOrigin.clawback_submitted`): node 1's submission after the
eviction is a kernel send of a resident that is not Escape-role, a hot spend or a claw-back record, a claw-back's
transaction a checked member's with the no-change verdict under the rule as it stands. The one resident before that send
is the claw-back record (`clawback_run_evicts`). -/
@[req "CHN-35"]
theorem clawback_after_eviction :
    1 ∈ honest ∧ ∃ T₁ T₂ st₀ env cid lab,
      (run rE evictedClaw).1 = T₂ ++ (st₀, .base (.fed (.process 1 env (.send cid))), lab) :: T₁ ∧
      ∃ c ∈ (st₀.ls.cs.sw.fed.worlds 1).node.cands, c.id = cid ∧ c.tx = clawTx ∧ c.isEscape = false ∧
        ((Assembly.classOf c = .spend ∧ c.hot = true) ∨
          (Assembly.classOf c = .clawback ∧ ∃ m, clawTx = Ingress.tx ctx0 m ∧ EscapeDest.Checked ctx0 m ∧
            (Classification.current = .required → EscapeDest.NoChange ctx0 m))) := by
  have h := clawback_run_evicts
  exact EvictionOrigin.clawback_submitted (r := rE) rfl (execution_of h.1)
    (checked_of h.2.2.2.1 (checkClawback_of_required _ useful_run.2.2.2.1)) (by rw [h.2.2.2.2.2.2.2.2.2]; simp)

set_option maxRecDepth 20000 in
/-- **The assembly before the eviction does not count** (`EvictionOrigin.reassembled_after_eviction`). The same run
without its second assembly is legal, and node 1's send of the re-registered claw-back submits nothing. -/
@[req "DUR-29"]
theorem reregistered_unassembled :
    legal rE (base (toRebirth ++ [send 1 xC.id envAfter])) = true ∧
      (run rE (base (toRebirth ++ [send 1 xC.id envAfter]))).2.ls.subs = [] := by
  decide +kernel

/-! ## The withdrawn registration rule -/

/-- A request at another expiry, and a check context whose commitment id is 8 on that request's Escape commitment and 7
on every other: the spend and the Escape of `req0` share id 7. -/
def reqB : Ingress.Request := { req0 with expiry := 201 }
def escB : Encode.Bytes := Encode.encode (Ingress.commitment ctx0 reqB reqB.escape)
def ctxX : Ingress.Ctx := { ctx0 with commitId := fun b => if b == escB then 8 else 7 }
def spA : Cand := Ingress.cand ctxX req0 req0.spend true req0.fireAt
def esA : Cand := Ingress.cand ctxX req0 req0.escape false none
def spB : Cand := Ingress.cand ctxX reqB reqB.spend true reqB.fireAt
def esB : Cand := Ingress.cand ctxX reqB reqB.escape false none
/-- Nodes 1 and 2 take `req0` (ids 7 and 7), then `reqB` (ids 7 and 8) under the normal PIN, and relay `reqB`, whose
holder decision opens every record under 7 and 8 and selects the Escape 8. `req0`'s hot record under 7 is Escape-role
and has no selection entry, so it is release-authorized; past its Hold both fire, node 2's partial reaches node 1, which
assembles it as rung 0 of id 7 and sends it. -/
def rebRaw : List Sweep.Step :=
  [.fed (.process 1 env0 (.accept 10 false (Wall.sample 200) spA esA)),
   .fed (.process 2 env0 (.accept 10 false (Wall.sample 200) spA esA)),
   .fed (.process 1 env0 (.accept 20 false (Wall.sample 200) spB esB)),
   .fed (.process 2 env0 (.accept 20 false (Wall.sample 200) spB esB)),
   .fed (.emit 1 20), .fed (.emit 2 20), .fed (.deliver 1 env0 ⟨2, 20⟩), .fed (.deliver 2 env0 ⟨1, 20⟩),
   .observe 1 b0, .observe 2 b0, fire 1 envHeld, fire 2 envHeld, .fed (.deliverPartial 1 envHeld (part spA 2))]
def rebSched (r : Rules) : List RungAssembly.Step :=
  sched r rebRaw rebRaw.length [.assemble 1 7 0, .send 1 envHeld 7 0]

/-- **The premise `Kernel.Registration.preserve` is needed.** Under the withdrawn `rebirth`, the schedule is legal on
section 30's layer, every acceptance is `RungIngress.check`'s under `ctxX` on `req0` or `reqB`, there is no
claw-back, and node 1's one submission is an Escape submission of `req0`'s spend, which is hot-class. Under the rule as
it stands the same schedule is not legal: `Kernel.pairAdmits` refuses a pair whose two ids are one. -/
@[req "SPN-32"]
theorem rebirth_sends_hot :
    spA.id = esA.id ∧ legal rReb (rebSched rReb) = true ∧
      checkedB ctxX [RungIngress.Request.ofPlain req0, RungIngress.Request.ofPlain reqB] (fedT rReb (rebSched rReb)) =
        true ∧ Ingress.clawCands (fedT rReb (rebSched rReb)) = [] ∧
      (run rReb (rebSched rReb)).2.ls.subs = [(1, true, Ingress.tx ctxX req0.spend)] ∧
      Ingress.classOf ctxX req0.spend = some .hot ∧ legal rE (rebSched rE) = false := by
  decide +kernel

/-- That submission is no checked member's transaction: one identity is one class (`Threshold.class_eq`), and the
spend is hot. So `EscapeDest.escape_submitted`'s conclusion fails on a run that satisfies every other premise. -/
@[req "SPN-32"]
theorem rebirth_not_escape :
    ReceiptLifecycle.Execution cfgE gE lcfgE rReb honest (run rReb (rebSched rReb)).1 (run rReb (rebSched rReb)).2 ∧
      RungIngress.CheckedTrace ctxX (fedT rReb (rebSched rReb)) ∧
      (1, true, Ingress.tx ctxX req0.spend) ∈ (run rReb (rebSched rReb)).2.ls.subs ∧
      ¬ ∃ m, Ingress.tx ctxX req0.spend = Ingress.tx ctxX m ∧ EscapeDest.Checked ctxX m := by
  have h := rebirth_sends_hot
  refine ⟨execution_of h.2.1, ?_, by rw [h.2.2.2.2.1]; simp, ?_⟩
  · have hb := h.2.2.1
    simp only [checkedB, Bool.and_eq_true] at hb
    exact RungIngress.checkedTrace_of ctxX _ _ [] hb.1 (by rw [h.2.2.2.1]; rfl)
  · rintro ⟨m, hm, hw, hc, -⟩
    have hsw : req0.spend.frame.WF := Ingress.frame_wf (Ingress.accepted_validates checked_pair.1).1
    have := Threshold.class_eq (ctx := ctxX) Ingress.code_injective hsw hw (congrArg Tx.id hm)
    rw [h.2.2.2.2.2.1, hc] at this
    cases this

/-! ## Controls -/

/-- A run whose acceptance is the gate's verdict on `qH`, whose Escape pays a hot descriptor: under the gate as it
stands the request is refused and the run is empty; under the twin both nodes take it under the duress PIN, arm, fire,
and node 1 assembles and sends the Escape. -/
def hotRaw (sp es : Cand) : List Sweep.Step :=
  [.fed (.process 1 env0 (.accept 40 true (Wall.sample 200) sp es)),
   .fed (.process 2 env0 (.accept 40 true (Wall.sample 200) sp es)),
   .fed (.emit 1 40), .fed (.emit 2 40), .fed (.deliver 1 envArm ⟨2, 40⟩), .fed (.deliver 2 envArm ⟨1, 40⟩),
   .observe 1 b0, fire 1 envFire, .observe 2 b0, fire 2 envFire, .fed (.deliverPartial 1 envFire (part es 2))]
def hotSched (g : EscapeDest.Gate) : List RungAssembly.Step :=
  match EscapeDest.checkBy g ctx0 qH with
  | .accepted sp es => sched rE (hotRaw sp es) 11 [.assemble 1 es.id 0, .send 1 envFire es.id 0]
  | _ => []

set_option maxRecDepth 20000 in
/-- **No Escape pays a third descriptor** (the control `escape-dest-class`). On the run built from the gate as it stands
(`EscapeDest.currentGate`), no Escape submission is `qH`'s Escape. Red under `withHot`. -/
@[req "CHN-14"]
theorem third_descriptor_refused :
    legal rE (hotSched EscapeDest.currentGate) = true ∧
      (run rE (hotSched EscapeDest.currentGate)).2.ls.subs.all (fun x => !x.2.1 || x.2.2 != hotEsTx) = true := by
  decide +kernel

/-- The twin's run: legal, and node 1 submits as an Escape a transaction of hot class, which `RungIngress.check`
refuses. -/
@[req "CHN-14"]
theorem withHot_submits :
    legal rE (hotSched .withHot) = true ∧ (run rE (hotSched .withHot)).2.ls.subs = [(1, true, hotEsTx)] ∧
      Ingress.classOf ctx0 hotEsM = some .hot ∧
      (match RungIngress.check ctx0 true qH with | .accepted _ _ => false | _ => true) = true := by
  decide +kernel

/-- A run whose claw-back is the rule's verdict on `qB`, which keeps vault change: under the rule as it stands it is
refused and the run is empty; under the twin both nodes take it, fire, and node 1 assembles and sends it. -/
def burnRaw (c : Cand) : List Sweep.Step :=
  [.fed (.process 1 envFire (.clawback c)), .fed (.process 2 envFire (.clawback c)),
   .observe 1 b0, .observe 2 b0, fire 1 envFire, fire 2 envFire,
   .fed (.deliverPartial 1 envFire (part c 2)), assemble 1 c.id envFire, send 1 c.id envFire]
def burnSched (k : EscapeDest.ClawRule) : List RungAssembly.Step :=
  match EscapeDest.clawCheckBy k ctx0 qB with
  | some c => sched rE (burnRaw c) 9 []
  | none => []

set_option maxRecDepth 20000 in
/-- **No claw-back keeps vault change** (the control `escape-dest-change`). On the run built from the rule as it stands
(`EscapeDest.currentClaw`), no submission is `qB`'s transaction. Red under `keepChange`. -/
@[req "CHN-35"]
theorem change_refused :
    legal rE (burnSched EscapeDest.currentClaw) = true ∧
      (run rE (burnSched EscapeDest.currentClaw)).2.ls.subs.all (fun x => x.2.2 != burnTx) = true := by
  decide +kernel

/-- The twin's run: legal, and node 1 submits a claw-back with a vault-derived output, which the claw-back check under
`CHN-35`'s rule as it stands refuses. -/
@[req "CHN-35"]
theorem keepChange_submits :
    legal rE (burnSched .keepChange) = true ∧ (run rE (burnSched .keepChange)).2.ls.subs = [(1, false, burnTx)] ∧
      (Ingress.outputs ctx0 burnM).any Classification.inVault = true ∧
      Ingress.checkClawback ctx0 .required qB = none := by
  decide +kernel

/-- A send under the evicted id, with no registration since the eviction. -/
def evictedSend : List RungAssembly.Step := base (toEviction ++ [send 1 xC.id envAfter])
/-- The state after a schedule, with evicting deliveries under each value of `EvictionOrigin.Evict`. -/
def runEvict (ev : EvictionOrigin.Evict) (ss : List RungAssembly.Step) : ReceiptLifecycle.State :=
  EvictionOrigin.runBy ev cfgE.lc.pre.sweep.keys gE lcfgE rE X0 (ss.map fun s => (s, none))

set_option maxRecDepth 20000 in
/-- **No claw-back leaves an eviction alive** (the control `eviction-origin`). On the run whose evicting delivery is the
layer's (`EvictionOrigin.currentEvict`), which is legal, node 1's send after the eviction of the claw-back it assembled
before it submits nothing. Red under `keeps`. -/
@[req "DUR-29"]
theorem evicted_unsent :
    legal rE evictedSend = true ∧
      (runEvict EvictionOrigin.currentEvict evictedSend).ls.subs.all (fun x => x.2.2 != clawTx) = true := by
  decide +kernel

/-- Under the layer's value that run is the layer's own. -/
theorem runEvict_removes (ss : List RungAssembly.Step) : runEvict .removes ss = (run rE ss).2 :=
  EvictionOrigin.runBy_removes ..

/-- The twin's run: an evicting delivery that removes nothing leaves the assembled claw-back resident, and node 1's
send submits it. -/
@[req "DUR-29"]
theorem keeps_submits : (runEvict .keeps evictedSend).ls.subs = [(1, false, clawTx)] := by
  decide +kernel

end BtcPolicy.Exhibits.EscapeDest
