import BtcPolicy.HotAdmission
import BtcPolicy.Exhibits.Fixtures
/-! The exhibits of the law "Hot admission bound" (`BtcPolicy.HotAdmission`): its rung-bearing restatement on a
ledgered federation run, and its restatement on runs of section 30's layer (`ReceiptLifecycle.Execution`) from
`ReceiptLifecycle.Fresh` with empty ledgers, honest nodes 1, 2 and 3, the request `Exhibits.Ingress.req0` (its hot
spend `sp0` of outflow 55, its Escape `es0`), a window cap of 60, equal to the per-transaction cap of the check's
configuration, so one spend of 55 fills it, and a window of 600.

**Rule and configuration values.** The runs take `rA`, the kernel's rule values as they stand written out field by
field, `gA`, the Hot ledger's guard values as they stand written out, and a lifecycle configuration whose coverage,
ancestry and cursor choices are written out, so that the workflow's flips of the `current` values do not reach these
exhibits. Every acceptance is `RungIngress.check`'s, and no run takes a claw-back, so `Classification.current` is not
read. No node's HotClock runs backward on a run here (`ascending`).

**What is decided.** `rung_run`, `rung_bound`: a ledgered run whose acceptances register a two-rung ladder, checked by
the rung-bearing ingress and not by `Ingress.check` (`rung_not_plain`), with `HotAdmission.fed_bridge_rung` applied;
`rung_counted_agrees`: there no delivery evicts and the two counts agree (`HotAdmission.counted_iff`). `life_run`,
`life_bound`: a run of section 30's layer with an evicting delivery and its refund, and `HotAdmission.life_bridge`
applied to a cohort counted at nodes 1 and 3, node 1's count possible only because the eviction refunded the earlier
charge. `ledgerless_counts_evicted`: on that run `Admission.Counted` counts at node 1 a reservation the run refunded,
`HotAdmission.Counted` does not. `old_count_breaks_bound`: on another legal, checked run of section 30's layer, every
premise of the bound holds with `Admission.Counted` as the count and its conclusion is false; this is why the bound
there takes `HotAdmission.Counted`. `pruneOnly_breaks_bound`: the same with the keep test that ignores eviction.

**Controls.** `tools/check_retained_controls.py` flips `HotAdmission.currentSpend` to its twin `rungTx`,
`HotAdmission.currentCount` to `pruneOnly` and `HotAdmission.currentEvict` to `retain`, and requires exactly
`rung_rows_checked`, `evicted_uncounted` and `refund_admits_later` respectively to be decided false.
`rungTx_breaks_amount` and `retain_refuses_later` decide the twins' runs. -/

namespace BtcPolicy.Exhibits.HotAdmission
open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.FedSilence
open BtcPolicy.Sweep (Backend)
open BtcPolicy.Kernel.RegistrationCases (env0 envLate envAt)
open BtcPolicy.Exhibits.Ingress (ctx0 req0 spendPsbt sp0 es0 checked_pair)
open BtcPolicy.Exhibits.EndToEnd (honest v st0 st0_fresh part)
open BtcPolicy.Exhibits.RungIngress (lreq)
open BtcPolicy.Exhibits.RungRelease (esR)

/-! ## Rule values, configuration and helpers, written out -/

/-- The kernel's rule values as they stand, written out field by field. -/
def rA : Rules :=
  { retire := .byMono, reauth := .beforeSend, poison := .asserted, defeat := .terminalFlag,
    traversal := .always, dynamics := .dynamic, registration := .preserve, refusedOpening := .acceptedOnly,
    inheritance := .inherit, intentRetention := .tombstones, ingressTime := .duressOnly, startSeed := .ratchet,
    hotDomain := .notClosed, acceptRead := .registered, entryTarget := .escapeRole, expiryRead := .registered,
    closeTime := .ratchet, driverTime := .ratchet, clampOn := .priorArm, holdCheck := .hotClock,
    pendingSource := .record }

/-- The Hot ledger's guard values as they stand, written out; a window cap of 60, the check configuration's
`hot_max_per_tx` (`POL-17`: "`hot_max_per_tx ≤ hot_max_per_window`"), which one spend of 55 fills. -/
def gA : Ledger.Guards := { settlement := .retainOnMempool, release := .acceptedAdmission, refund := .onCollection }
def lcfgA : Ledger.Config := { cap := 60, window := 600 }

/-- A ledger's rows as commitment and amount. -/
def rows (L : LFed) (i : Nat) : List (Nat × Nat) := (L.leds i).map fun row => (row.cid, row.amount)

/-- Every HotClock sample at least the one before it. -/
def ascending : List (Env × Event) → Bool
  | a :: b :: l => a.1.mono.notAfter b.1.mono && ascending (b :: l)
  | _ => true

/-! ## The rung-bearing restatement on a ledgered federation run -/

def F0 : LFed := { fed := Federation.Cases.fed0, leds := fun _ => [] }
/-- Node `i` takes `lreq`'s pair: `sp0` and the Escape `esR`, which retains two rungs. -/
def accL (i : Nat) : Federation.Step := .process i env0 (.accept 10 false (Wall.sample 200) sp0 esR)
def runL : List Federation.Step := [accL 1, accL 2, accL 3]
def nowL : Nat → Mono := fun _ => Mono.sample 5

/-- **The run.** `RungIngress.check` accepts `lreq` with the two-rung Escape `esR`; nodes 1, 2 and 3 take the pair on a
legal ledgered run whose acceptances are all that check's and which takes no claw-back; each ends charging 55 under
`sp0`'s id; no delivery evicts; the samples are at or before 5. -/
@[req "POL-20"]
theorem rung_run :
    RungIngress.check ctx0 true lreq = .accepted sp0 esR ∧ esR.above.length = 2 ∧
      llegal gA lcfgA rA Federation.Cases.honest F0 runL = true ∧
      (Ingress.acceptPairs (ltrace gA lcfgA rA [] F0 runL)).all
        (fun p => [lreq].any fun q => RungIngress.check ctx0 true q == .accepted p.1 p.2) = true ∧
      Ingress.clawCands (ltrace gA lcfgA rA [] F0 runL) = [] ∧
      ([1, 2, 3].map fun i => rows (lrun gA lcfgA rA F0 runL) i) =
        [[(sp0.id, 55)], [(sp0.id, 55)], [(sp0.id, 55)]] ∧
      kernelStep gA lcfgA (lrun gA lcfgA rA F0 []) (accL 1) = accL 1 ∧
      ReceiptExpiry.unevicted gA lcfgA rA F0 runL = true ∧
      (∀ i ∈ Federation.Cases.honest, ∀ x ∈ Admission.nodeTrace i runL, x.1.mono.notAfter (nowL i) = true) := by
  decide +kernel

theorem rung_checked : RungIngress.CheckedTrace ctx0 (ltrace gA lcfgA rA [] F0 runL) :=
  RungIngress.checkedTrace_of ctx0 _ [lreq] [] rung_run.2.2.2.1 (by rw [rung_run.2.2.2.2.1]; rfl)

/-- The run is not checked by `Ingress.check`, whose acceptance registers no rung: `HotAdmission.fed_bridge_rung`
covers a run `Admission.fed_bridge` does not. -/
@[req "SPN-32"]
theorem rung_not_plain : ¬ Ingress.CheckedTrace ctx0 (ltrace gA lcfgA rA [] F0 runL) := by
  intro h
  have hm := Admission.mem_ltrace gA lcfgA rA (accL 1) [accL 2, accL 3] [] [] F0
  rw [rung_run.2.2.2.2.2.2.1] at hm
  obtain ⟨q, hq⟩ := h.1 _ hm 1 env0 10 false (Wall.sample 200) sp0 esR rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, hes⟩ := Ingress.accepted_validates hq
  have hl := congrArg (fun c : Cand => c.above.length) hes
  simp only [rung_run.2.1] at hl
  simp [Ingress.cand] at hl

theorem rung_counted : ∀ i ∈ Federation.Cases.honest, Admission.Counted gA lcfgA rA F0 runL i sp0.id (nowL i) := by
  intro i hi
  simp only [Federation.Cases.honest, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨[], runL.drop 1, env0, 10, false, Wall.sample 200, sp0, esR, rfl, rfl,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨runL.take 1, runL.drop 2, env0, 10, false, Wall.sample 200, sp0, esR, rfl, rfl,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨runL.take 2, runL.drop 3, env0, 10, false, Wall.sample 200, sp0, esR, rfl, rfl,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- **The bound on the rung-bearing run** (`HotAdmission.fed_bridge_rung`), every premise discharged, `q = 3`. -/
@[req "POL-20"]
theorem rung_bound : 3 * Ledgers.outflow [(sp0.id, 55)] ≤ Federation.Cases.honest.length * lcfgA.cap :=
  HotAdmission.fed_bridge_rung (g := gA) (cfg := lcfgA) (r := rA) (F := F0) (ss := runL) (t := [])
    (honest := Federation.Cases.honest) (ctx := ctx0) rfl rfl (fun _ _ => rfl) rung_checked Ingress.code_injective 3
    [(sp0.id, 55)] (by decide)
    (fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨true, req0, sp0, es0, checked_pair.1, rfl, checked_pair.2.2.2.1⟩)
    nowL rung_run.2.2.2.2.2.2.2.2
    (fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨Federation.Cases.honest, by decide, by decide, fun i hi => ⟨hi, rung_counted i hi⟩⟩)

/-- **Off eviction the two counts agree** (`HotAdmission.counted_iff`): on this run no delivery evicts, and
`HotAdmission.Counted` holds wherever `Admission.Counted` does. -/
@[req "POL-20"]
theorem rung_counted_agrees :
    ∀ i ∈ Federation.Cases.honest, HotAdmission.Counted gA lcfgA rA F0 runL i sp0.id (nowL i) :=
  fun i hi => (HotAdmission.counted_iff rung_run.2.2.2.2.2.2.2.1 i sp0.id (nowL i)).2 (rung_counted i hi)

/-- The run's acceptances built from the rung-bearing check under each value of `HotAdmission.RungSpend`. -/
def runBy (k : HotAdmission.RungSpend) : List Federation.Step :=
  match HotAdmission.checkSpendBy k ctx0 true lreq with
  | .accepted sp es => [1, 2, 3].map fun i => .process i env0 (.accept 10 false (Wall.sample 200) sp es)
  | _ => []

set_option maxRecDepth 20000 in
/-- **Every row is a checked spend's** (the control `admission-rung`). On the run built from the check as it stands
(`HotAdmission.currentSpend`), each node charges 55 under `sp0`'s id, the cohort amount. Red under `rungTx`. -/
@[req "POL-20"]
theorem rung_rows_checked :
    ([1, 2, 3].map fun i => rows (lrun gA lcfgA rA F0 (runBy HotAdmission.currentSpend)) i) =
      [[(sp0.id, 55)], [(sp0.id, 55)], [(sp0.id, 55)]] := by
  decide +kernel

/-- The twin's run: the kernel is handed a spend whose transaction is the Escape's first rung's, and no ledger charges
the checked spend's 55. -/
@[req "POL-20"]
theorem rungTx_breaks_amount :
    ([1, 2, 3].map fun i => rows (lrun gA lcfgA rA F0 (runBy .rungTx)) i) ≠
      [[(sp0.id, 55)], [(sp0.id, 55)], [(sp0.id, 55)]] := by
  decide +kernel

/-! ## The restatement on section 30's run -/

def bookA : Sweep.Book :=
  { CommonRun.book with delivered := fun tx => if tx == es0.tx.id || tx == sp0.tx.id then 499800 else 0 }
def witA (x : Nat) : List Nat := if x == es0.tx.id || x == sp0.tx.id then [476] else []
def scfgA : Sweep.Cfg :=
  { pct := Coverage.floorPct, keys := [1, 2, 3], book := bookA, creator := fun _ => 7,
    denominator := .restoreAll, external := .countedWhenSpent, ancestry := .overResident }
def preA : PreRelease.Cfg := { sweep := scfgA, legacyLen := fun _ => 100, floor := 1 }
def lcA : Ladder.Cfg := { pre := preA, quota := 600, anchor := .onF }
def cfgA : RungAssembly.Cfg := { lc := lcA, witnesses := witA, test := Assembly.core [] }
def b0 : Backend := CommonRun.inst v
def stA : Lifecycle.State := { cs := { sw := (st0 b0).sw } }
def X0 : ReceiptLifecycle.State := { ls := stA, leds := fun _ => [] }

theorem X0_fresh : ReceiptLifecycle.Fresh honest X0 :=
  ⟨⟨⟨(st0_fresh b0).1, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩

/-- Node `i` takes request `q` at sample `env`, signed expiry `E`: the pair `RungIngress.check` hands the kernel. -/
def acc (q : RungIngress.Request) (i cid : Nat) (env : Env) (E : Nat) : Federation.Step :=
  match RungIngress.check ctx0 true q with
  | .accepted sp es => .process i env (.accept cid false (Wall.sample E) sp es)
  | _ => .process i env .tick

/-- The request at a later expiry: another commitment for both members, the same outflow. -/
def reqC : Ingress.Request := { req0 with expiry := 400 }
def spC : Cand := Ingress.cand ctx0 reqC reqC.spend true reqC.fireAt
def esC : Cand := Ingress.cand ctx0 reqC reqC.escape false none

/-- Nodes 1 and 2 take `req0` at HotClock 5; key 3 is copied and a partial of `sp0` made with it reaches node 1 at wall
201, HotClock 140, past `sp0`'s signed expiry 200, so node 1's lookup evicts `sp0` and the ledger refunds its unexposed
charge; nodes 1 and 3 then take `reqC` at wall 202, HotClock 141. -/
def fs : List Federation.Step :=
  [acc (RungIngress.Request.ofPlain req0) 1 10 env0 200, acc (RungIngress.Request.ofPlain req0) 2 10 env0 200,
   .extract 3, .forge (part sp0 3), .deliverPartial 1 envLate (part sp0 3),
   acc (RungIngress.Request.ofPlain reqC) 1 30 (envAt 202 141) 400,
   acc (RungIngress.Request.ofPlain reqC) 3 31 (envAt 202 141) 400]
def sched : List RungAssembly.Step := fs.map fun s => .base (.fed s)
def run : ReceiptLifecycle.Trace × ReceiptLifecycle.State :=
  ReceiptLifecycle.record cfgA.lc.pre.sweep.keys gA lcfgA rA [] X0 (sched.map fun s => (s, none))
def nowB : Nat → Mono := fun _ => Mono.sample 141
def fin : LFed := ReceiptExpiry.xrun gA lcfgA rA X0.lf fs

/-- **The run.** Legal on section 30's layer; its fifth step is a delivery node 1's lookup evicts on; every acceptance
on its federation history is `RungIngress.check`'s on `req0` or `reqC`, with no claw-back; its federation steps are
`fs`; it ends with node 1 charging `spC`, node 2 `sp0` and node 3 `spC`, 55 each; no node's HotClock runs backward,
and every sample is at or before 141. -/
@[req "POL-18"]
theorem life_run :
    ReceiptLifecycle.legal cfgA gA lcfgA rA honest [] X0 (sched.map fun s => (s, none)) = true ∧
      (run.1.map fun a => ReceiptLifecycle.evictsStep a.1 a.2.1) = [false, false, true, false, false, false, false] ∧
      (Ingress.acceptPairs (ReceiptQuota.fedT gA lcfgA run.1)).all
        (fun p => [RungIngress.Request.ofPlain req0, RungIngress.Request.ofPlain reqC].any
          fun q => RungIngress.check ctx0 true q == .accepted p.1 p.2) = true ∧
      Ingress.clawCands (ReceiptQuota.fedT gA lcfgA run.1) = [] ∧
      ReceiptLifecycle.fedSteps run.1 = fs ∧
      rows { fin with leds := run.2.leds } 1 = [(spC.id, 55)] ∧ rows { fin with leds := run.2.leds } 2 = [(sp0.id, 55)] ∧
      rows { fin with leds := run.2.leds } 3 = [(spC.id, 55)] ∧
      (honest.all fun i => ascending (Admission.nodeTrace i fs)) = true ∧
      (∀ i ∈ honest, ∀ x ∈ Admission.nodeTrace i fs, x.1.mono.notAfter (nowB i) = true) ∧
      Ingress.check ctx0 true reqC = .accepted spC esC ∧ spC.tx.outflow = 55 ∧ spC.id ≠ sp0.id := by
  decide +kernel

theorem life_execution : ReceiptLifecycle.Execution cfgA gA lcfgA rA honest run.1 run.2 :=
  ReceiptLifecycle.execution_of_legal (.init X0 X0_fresh) life_run.1

theorem life_checked : RungIngress.CheckedTrace ctx0 (ReceiptQuota.fedT gA lcfgA run.1) :=
  RungIngress.checkedTrace_of ctx0 _ _ [] life_run.2.2.1 (by rw [life_run.2.2.2.1]; rfl)

theorem life_start : HotAdmission.start run.1 run.2 = X0 :=
  HotAdmission.start_record cfgA.lc.pre.sweep.keys gA lcfgA rA (sched.map fun s => (s, none)) [] X0

/-- `spC` is `HotAdmission.Counted` at nodes 1 and 3, each term decided: an admitted, fresh acceptance at the state the
run reached (at node 1, after the refund), at HotClock 141 inside the interval ending at 141, kept by the keep test
after it. -/
@[req "POL-20"]
theorem life_counted :
    HotAdmission.Counted gA lcfgA rA X0.lf fs 1 spC.id (nowB 1) ∧
      HotAdmission.Counted gA lcfgA rA X0.lf fs 3 spC.id (nowB 3) := by
  refine ⟨⟨fs.take 5, fs.drop 6, envAt 202 141, 30, false, Wall.sample 400, spC, esC, by decide +kernel, rfl,
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    ⟨fs.take 6, [], envAt 202 141, 31, false, Wall.sample 400, spC, esC, by decide +kernel, rfl,
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩⟩

/-- **The bound on section 30's run** (`HotAdmission.life_bridge`), every premise discharged: the cohort `spC`, counted
at nodes 1 and 3, `q = 2`, the cut list the three nodes. -/
@[req "POL-20"]
theorem life_bound : 2 * Ledgers.outflow [(spC.id, 55)] ≤ honest.length * lcfgA.cap := by
  have h := life_run
  have hfs : ReceiptLifecycle.fedSteps run.1 = fs := h.2.2.2.2.1
  refine HotAdmission.life_bridge (g := gA) rfl rfl life_execution (nodes := honest) (fun i _ => by rw [life_start]; rfl)
    life_checked Ingress.code_injective 2 [(spC.id, 55)] (by decide +kernel)
    (fun s hs => ?_) nowB (by rw [hfs]; exact h.2.2.2.2.2.2.2.2.2.1) (fun s hs => ?_)
  · simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨true, reqC, spC, esC, h.2.2.2.2.2.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · simp only [List.mem_singleton] at hs
    subst hs
    rw [life_start, hfs]
    refine ⟨[1, 3], by decide, by decide, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨by decide, life_counted.1⟩
    · exact ⟨by decide, life_counted.2⟩

/-- **What the existing count reads on this run.** Every term of `Admission.Counted` holds for `sp0` at node 1, read on
the run's start and federation steps, since it reads `FedSilence.lrun`, where the delivery refunds nothing; on the run
node 1's lookup evicted `sp0` and the ledger refunded it, node 1's cut does not count it, and so `sp0` is not
`HotAdmission.Counted` there (`HotAdmission.x_counts_at_cut`). -/
@[req "POL-18"]
theorem ledgerless_counts_evicted :
    Admission.Counted gA lcfgA rA X0.lf fs 1 sp0.id (nowB 1) ∧
      ¬ HotAdmission.Counted gA lcfgA rA X0.lf fs 1 sp0.id (nowB 1) ∧
      countsAt lcfgA.window sp0.id { led := run.2.leds 1, now := nowB 1 } = false ∧
      countsAt lcfgA.window sp0.id { led := (lrun gA lcfgA rA X0.lf fs).leds 1, now := nowB 1 } = true := by
  have hclock : ∀ x ∈ Admission.nodeTrace 1 fs, x.1.mono.notAfter (nowB 1) = true :=
    life_run.2.2.2.2.2.2.2.2.2.1 1 (by decide)
  have hcut : countsAt lcfgA.window sp0.id { led := fin.leds 1, now := nowB 1 } = false := by decide +kernel
  refine ⟨⟨[], fs.drop 1, env0, 10, false, Wall.sample 200, sp0, es0, by decide +kernel, rfl,
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩, fun hc => ?_,
    by decide +kernel, by decide +kernel⟩
  have := HotAdmission.x_counts_at_cut (g := gA) rfl rfl hclock hc
  rw [show ReceiptExpiry.xrun gA lcfgA rA X0.lf fs = fin from rfl, hcut] at this
  cases this

set_option maxRecDepth 20000 in
/-- **The count follows the eviction's refund** (the control `admission-count`). After node 1's acceptance of `sp0`,
the keep test the count reads (`HotAdmission.currentCount`) fails at the evicting delivery. Red under `pruneOnly`,
which reads prune passes alone. -/
@[req "POL-18"]
theorem evicted_uncounted :
    HotAdmission.Keeps HotAdmission.currentCount gA lcfgA rA 1 sp0.id env0.mono
      (ReceiptExpiry.xrun gA lcfgA rA X0.lf (fs.take 1)) (fs.drop 1) = false := by
  decide +kernel

/-- **The twin's count breaks the bound.** With the keep test reading prune passes alone, `sp0` and `spC` are both
counted at node 1 on this run's checked trace, the ids differ, and with the cut list `[1]` and `q = 1`,
`1 × (55 + 55) ≤ 1 × 60` is false. -/
@[req "POL-20"]
theorem pruneOnly_breaks_bound :
    RungIngress.CheckedTrace ctx0 (HotAdmission.xtrace gA lcfgA rA [] X0.lf fs) ∧
      HotAdmission.CountedBy .pruneOnly gA lcfgA rA X0.lf fs 1 sp0.id (nowB 1) ∧
      HotAdmission.CountedBy .pruneOnly gA lcfgA rA X0.lf fs 1 spC.id (nowB 1) ∧
      ([(sp0.id, 55), (spC.id, 55)].map (·.1)).Nodup ∧
      ¬ (1 * Ledgers.outflow [(sp0.id, 55), (spC.id, 55)] ≤ [1].length * lcfgA.cap) := by
  have htr := (HotAdmission.to_xtrace life_execution).2.2
  rw [life_start, life_run.2.2.2.2.1] at htr
  refine ⟨by rw [htr]; exact life_checked,
    ⟨[], fs.drop 1, env0, 10, false, Wall.sample 200, sp0, es0, by decide +kernel, rfl,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    ⟨fs.take 5, fs.drop 6, envAt 202 141, 30, false, Wall.sample 400, spC, esC, by decide +kernel, rfl,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide⟩

set_option maxRecDepth 20000 in
/-- **The eviction refunds** (the control `admission-refund`). On the run under the receipt as it stands
(`HotAdmission.currentEvict`), node 1's cut counts `spC`, which fits only because the eviction refunded `sp0`. Red under
`retain`. -/
@[req "POL-18"]
theorem refund_admits_later :
    countsAt lcfgA.window spC.id
      { led := (HotAdmission.xrunBy HotAdmission.currentEvict gA lcfgA rA X0.lf fs).leds 1, now := nowB 1 } = true := by
  decide +kernel

/-- The twin's run: the eviction refunds nothing, node 1 keeps charging `sp0`, and its budget refuses `spC`. -/
@[req "POL-18"]
theorem retain_refuses_later :
    rows (HotAdmission.xrunBy .retain gA lcfgA rA X0.lf fs) 1 = [(sp0.id, 55)] ∧
      countsAt lcfgA.window spC.id
        { led := (HotAdmission.xrunBy .retain gA lcfgA rA X0.lf fs).leds 1, now := nowB 1 } = false := by
  decide +kernel

/-! ## The existing count on a run with eviction -/

/-- A request whose spend pays 50 to the allowlist and 45 back to the vault; `req0` at expiries 400 and 500. -/
def reqA : Ingress.Request :=
  { req0 with spend := { req0.spend with psbt := { spendPsbt with txOutputs := [⟨[12, 0], 45⟩, ⟨[11, 1], 50⟩] } } }
def reqB : Ingress.Request := { req0 with expiry := 400 }
def reqX : Ingress.Request := { req0 with expiry := 500 }
def spA : Cand := Ingress.cand ctx0 reqA reqA.spend true reqA.fireAt
def esA : Cand := Ingress.cand ctx0 reqA reqA.escape false none
def spB : Cand := Ingress.cand ctx0 reqB reqB.spend true reqB.fireAt
def esB : Cand := Ingress.cand ctx0 reqB reqB.escape false none
def spX : Cand := Ingress.cand ctx0 reqX reqX.spend true reqX.fireAt
def esX : Cand := Ingress.cand ctx0 reqX reqX.escape false none
/-- A spend under `spX`'s commitment id with an outflow of 6: no check produced it. -/
def spU : Cand := { spX with tx := { spX.tx with outflow := 6 } }

/-- Node 1 takes the checked spend of 50; a partial made with a copied key reaches it at wall 201, past that spend's
expiry, so its lookup evicts it and the ledger refunds it; node 1 takes the checked spend of 55, which fits only
because of the refund; then it is handed `spU`, which the run's budget refuses (55 + 6 > 60). -/
def fsK : List Federation.Step :=
  [.process 1 env0 (.accept 10 false (Wall.sample 200) spA esA),
   .extract 3, .forge (part spA 3), .deliverPartial 1 envLate (part spA 3),
   .process 1 (envAt 202 141) (.accept 30 false (Wall.sample 400) spB esB),
   .process 1 (envAt 203 142) (.accept 40 false (Wall.sample 500) spU esX)]
def schedK : List RungAssembly.Step := fsK.map fun s => .base (.fed s)
def runK : ReceiptLifecycle.Trace × ReceiptLifecycle.State :=
  ReceiptLifecycle.record cfgA.lc.pre.sweep.keys gA lcfgA rA [] X0 (schedK.map fun s => (s, none))
def nowK : Mono := Mono.sample 142

/-- The run, decided: legal, its fourth step evicts, its federation history checked by `RungIngress.check` on `reqA` or
`reqB` with no claw-back, its federation steps `fsK`, node 1's HotClock not running backward; node 1 ends charging
`spB`'s 55 alone, while `FedSilence.lrun` over the same steps still charges 50 under `spA` before the last
acceptance, which it admits (`old_count_breaks_bound`). -/
@[req "POL-20"]
theorem old_count_run :
    ReceiptLifecycle.legal cfgA gA lcfgA rA honest [] X0 (schedK.map fun s => (s, none)) = true ∧
      (runK.1.map fun a => ReceiptLifecycle.evictsStep a.1 a.2.1) = [false, false, true, false, false, false] ∧
      (Ingress.acceptPairs (ReceiptQuota.fedT gA lcfgA runK.1)).all
        (fun p => [RungIngress.Request.ofPlain reqA, RungIngress.Request.ofPlain reqB].any
          fun q => RungIngress.check ctx0 true q == .accepted p.1 p.2) = true ∧
      Ingress.clawCands (ReceiptQuota.fedT gA lcfgA runK.1) = [] ∧
      ReceiptLifecycle.fedSteps runK.1 = fsK ∧
      ascending (Admission.nodeTrace 1 fsK) = true ∧
      rows { X0.lf with leds := runK.2.leds } 1 = [(spB.id, 55)] ∧
      rows (lrun gA lcfgA rA X0.lf (fsK.take 5)) 1 = [(spA.id, 50)] ∧
      Ingress.check ctx0 true reqA = .accepted spA esA ∧ spA.tx.outflow = 50 ∧
      Ingress.check ctx0 true reqX = .accepted spX esX ∧ spX.tx.outflow = 55 ∧ spU.id = spX.id ∧
      (∀ x ∈ Admission.nodeTrace 1 fsK, x.1.mono.notAfter nowK = true) := by
  decide +kernel

/-- **The bound with the existing count is false on section 30's run.** A run of the layer from a fresh start with
empty ledgers, its federation history checked by `RungIngress.CheckedTrace`, the commitment id collision-free, the
cohort's ids distinct and its amounts checked spends' outflows, node 1's samples at or before its cut, and each cohort
spend `Admission.Counted` at node 1 on the run's start and federation steps; and `q * outflow ≤ nodes.length * cap`
false for `q = 1` and the cut list `[1]`. So the bound on that run takes `HotAdmission.Counted`. -/
@[req "POL-20"]
theorem old_count_breaks_bound :
    ReceiptLifecycle.Execution cfgA gA lcfgA rA honest runK.1 runK.2 ∧
      HotAdmission.start runK.1 runK.2 = X0 ∧ (∀ i, X0.leds i = []) ∧
      RungIngress.CheckedTrace ctx0 (ReceiptQuota.fedT gA lcfgA runK.1) ∧
      (∀ a b, ctx0.commitId a = ctx0.commitId b → a = b) ∧
      ([(spA.id, 50), (spX.id, 55)].map (·.1)).Nodup ∧
      (∀ s ∈ [(spA.id, 50), (spX.id, 55)], ∃ fits qr sp es, Ingress.check ctx0 fits qr = .accepted sp es ∧
        sp.id = s.1 ∧ sp.tx.outflow = s.2) ∧
      (∀ x ∈ Admission.nodeTrace 1 (ReceiptLifecycle.fedSteps runK.1), x.1.mono.notAfter nowK = true) ∧
      Admission.Counted gA lcfgA rA X0.lf (ReceiptLifecycle.fedSteps runK.1) 1 spA.id nowK ∧
      Admission.Counted gA lcfgA rA X0.lf (ReceiptLifecycle.fedSteps runK.1) 1 spX.id nowK ∧
      ¬ (1 * Ledgers.outflow [(spA.id, 50), (spX.id, 55)] ≤ [1].length * lcfgA.cap) := by
  have h := old_count_run
  have hfs : ReceiptLifecycle.fedSteps runK.1 = fsK := h.2.2.2.2.1
  refine ⟨ReceiptLifecycle.execution_of_legal (.init X0 X0_fresh) h.1,
    HotAdmission.start_record cfgA.lc.pre.sweep.keys gA lcfgA rA (schedK.map fun s => (s, none)) [] X0,
    fun _ => rfl, RungIngress.checkedTrace_of ctx0 _ _ [] h.2.2.1 (by rw [h.2.2.2.1]; rfl),
    Ingress.code_injective, by decide +kernel, ?_, by rw [hfs]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_,
    by decide⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨true, reqA, spA, esA, h.2.2.2.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨true, reqX, spX, esX, h.2.2.2.2.2.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · rw [hfs]
    exact ⟨[], fsK.drop 1, env0, 10, false, Wall.sample 200, spA, esA, rfl, rfl,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · rw [hfs]
    exact ⟨fsK.take 5, [], envAt 203 142, 40, false, Wall.sample 500, spU, esX, rfl, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, rfl⟩

end BtcPolicy.Exhibits.HotAdmission
