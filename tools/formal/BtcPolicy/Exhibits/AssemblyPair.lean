import BtcPolicy.RungSilence
import BtcPolicy.Exhibits.Fixtures
/-! Evidence for the next SILENCE tranche over section 30's layer (`ReceiptLifecycle.Execution`): one paired history
with a kernel package step and a kernel send inside the concealment horizon, observed alike under both PINs, and one
limiting case. Exhibits only: no theorem here carries a law, and no SILENCE relation over the package step or the
send is stated. One history decides one history; it is not a proof over runs.

**Rule and configuration values.** The runs take the kernel's rule values, the Hot ledger's guard values, the marker
and a configuration whose coverage, ancestry, cursor and package-verdict choices are written out field by field, not
`Kernel.current`, `Ledger.current`, `Silence.current` or the `current` values of those parameters, so that the
workflow's flips of the `current` values do not reach these exhibits. The claw-back candidate is written out too, as
`Ingress.checkClawback` builds it for `qC` (`xC_checked`).

**The start.** Nodes 1, 2 and 3 as in `Exhibits.EndToEnd.fed0`, each with `T` at 1000 before any holder decision, empty
Hot ledgers, keys 1, 2 and 3, the vault `b0` as the truth. The starting `T` reaches nothing on this history under the
rules as they stand: `Kernel.writtenDeadline` clamps against it only on a node armed before the decision
(`Kernel.clampSelected`), `DUR-14`'s shrink (`Kernel.shrunkDeadline`) moves it only while armed and otherwise carries it
to the windows of selected entries, of which there are none before a node's first holder decision, and
`Silence.preHorizon` reads it only on an armed node. The value is chosen so that these exhibits are not sensitive to
the two workflow plants that clamp a first holder decision against the old `T` (`tools/control_t_clamp_*.sh`): from
1000 such a clamp leaves `T` at 95, as the rule does, where from `Exhibits.EndToEnd.fed0`'s 0 it moves `T` to the
decision's sample, 50. Those plants still fail `Exhibits.ClawSilence.clawback_inside_walk`, which starts from 0.

**The history** (`sched`, one schedule for both families, `fillA` filling each pass's check and each delivery's label
at its own state in the first family), modelled on `Exhibits.ClawSilence.clawback_inside_walk`. Nodes 1 and 2 take the
request with the hot spend `Exhibits.Ingress.sp0` and the Escape `Exhibits.Ingress.es0` with PIN 1, the duress PIN in
the first family (`Exhibits.LedgerSilence.tblsD`) and an ordinary PIN in the second (`Exhibits.LedgerSilence.tblsN`),
and the claw-back `xC`, at wall 50; then they relay and decide at wall 50, which arms both at `T = 95` in the first
family and neither in the second. Both read the vault and fire at 70, which releases the claw-back's partials; node 2's
partial reaches node 1 at 80; node 1 takes the kernel package step and the kernel send at 80, below its `T` in the
first family. The claw-back is taken before the holder decisions, by nodes unarmed in both families.

**The observer** (`obsPairs`): at each input section 37's walk takes, the walk's `RungSilence.RObs` (`walk_start`), and
beside it the layer's part (`LObs`): at a kernel package step, the layer's decision on each resident under the id
(`ReceiptLifecycle.candOk`) and the step's admission (`ReceiptLifecycle.admits`); at a kernel send, its admission and
the submission entry (`Lifecycle.sentAt`). The rung assembly and the rung send are outside the observer's domain:
section 37's inputs (`RungSilence.RIn`) do not express them and `LObs` has no case for them. -/

namespace BtcPolicy.Exhibits.AssemblyPair
open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.Silence BtcPolicy.FedSilence
open BtcPolicy.RungSilence (RIn RObs RFed robsBy robserve rapply rwalk ofLayer)
open BtcPolicy.Sweep (Backend)
open BtcPolicy.Kernel.RegistrationCases (A env0 envAt)
open BtcPolicy.Exhibits.Ingress (ctx0 sp0 es0 rung)
open BtcPolicy.Exhibits.EndToEnd (honest part v)
open BtcPolicy.Exhibits.LedgerSilence (tblsD tblsN)

/-! ## The values -/

/-- The kernel's rule values as they stand, written out. -/
def rA : Rules :=
  { retire := .byMono, reauth := .beforeSend, poison := .asserted, defeat := .terminalFlag,
    traversal := .always, dynamics := .dynamic, registration := .preserve, refusedOpening := .acceptedOnly,
    inheritance := .inherit, intentRetention := .tombstones, ingressTime := .duressOnly, startSeed := .ratchet,
    hotDomain := .notClosed, acceptRead := .registered, entryTarget := .escapeRole, expiryRead := .registered,
    closeTime := .ratchet, driverTime := .ratchet, clampOn := .priorArm, holdCheck := .hotClock,
    pendingSource := .record }

/-- The Hot ledger's guard values as they stand, written out, and a cap no acceptance here reaches. -/
def gA : Guards := { settlement := .retainOnMempool, release := .acceptedAdmission, refund := .onCollection }
def lcfgA : Config := { cap := 1000, window := 600 }

/-- A claw-back over the vault's coin paying the escape wallet only. -/
def clawM : Ingress.Member := rung 97 Ingress.escapeSequence
def qC : Ingress.ClawbackRequest := { member := clawM, expiry := 300 }
def clawTx : Tx := Ingress.tx ctx0 clawM

/-- The book of the common run with the claw-back delivering what the Escape delivers. -/
def bookA : Sweep.Book :=
  { CommonRun.book with
    delivered := fun tx => if tx == es0.tx.id || tx == sp0.tx.id || tx == clawTx.id then 499800 else 0 }
def witA (x : Nat) : List Nat := if x == es0.tx.id || x == sp0.tx.id || x == clawTx.id then [476] else []
def scfgA : Sweep.Cfg :=
  { pct := Coverage.floorPct, keys := [1, 2, 3], book := bookA, creator := fun _ => 7,
    denominator := .restoreAll, external := .countedWhenSpent, ancestry := .overResident }
def preA : PreRelease.Cfg := { sweep := scfgA, legacyLen := fun _ => 100, floor := 1 }
def lcA : Ladder.Cfg := { pre := preA, quota := 600, anchor := .onF }

/-- The configuration: the ladder, the witnesses, and a backend whose package verdict accepts every package here. -/
def cfgA : RungAssembly.Cfg := { lc := lcA, witnesses := witA, test := Assembly.core [] }

/-- The receivers' configured keys. -/
def keys : List Nat := honest

/-- The vault the nodes read and the truth. -/
def b0 : Backend := CommonRun.inst v

/-- The claw-back candidate `Ingress.checkClawback` builds for `qC`, written out. -/
def xC : Cand :=
  { id := ctx0.commitId (Encode.encode (Ingress.clawCommitment ctx0 qC)), tx := clawTx, hot := false,
    quorum := false, frozen := false, terminal := false, settled := false, broadcast := false,
    released := false, heldSigners := [], packageOk := false, fireAt := none,
    windowClose := none, expiry := Wall.sample qC.expiry }

/-- `xC` is the candidate the claw-back check builds for `qC` under `CHN-35`'s no-change rule as it stands, read at the
value written out. -/
@[req "SPN-50"]
theorem xC_checked : Ingress.checkClawback ctx0 .required qC = some xC := by
  decide +kernel

/-- Nodes 1, 2 and 3 of `Exhibits.EndToEnd.fed0`, each with `T` at 1000 before any holder decision. -/
def fedA : Federation.Fed :=
  { worlds := fun i => { node := { A with id := i, holdSecs := 100, T := Wall.sample 1000 }, exposure := [] },
    net := [] }

def LA : LFed := { fed := fedA, leds := fun _ => [] }

/-- The layer's start: the federation and ledgers of the walk's start, and the vault as the truth. -/
def X0 : ReceiptLifecycle.State := { ls := { cs := { sw := { fed := fedA, truth := b0 } } }, leds := fun _ => [] }

/-- The walk's start. -/
def R0 : RFed := RFed.init LA fun _ => none

theorem X0_fresh : ReceiptLifecycle.Fresh honest X0 := by
  have h : Federation.Fresh honest fedA := by
    unfold Federation.Fresh
    decide
  exact ⟨⟨⟨⟨h, rfl, fun _ => rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩

/-! ## The schedule -/

/-- Wall 70, the fire passes; wall 80, the delivery, the package step and the send; wall 95, the first family's `T`.
The requests, the claw-back and the holder decisions are at wall 50 (`Kernel.RegistrationCases.env0`). -/
def envC : Env := envAt 70 20
def envD : Env := envAt 80 30
def envT : Env := envAt 95 35

/-- Node `i` presents the request with PIN 1. -/
def req (i : Nat) : PStep := .input i env0 (.request 10 1 (Wall.sample 200) sp0 es0)

def pass (i : Nat) (env : Env) (e : Event) : RIn := .step (.net (.process i env e)) none

/-- The schedule as written, the package step and the send at `pkgEnv`, each pass and delivery carrying nothing until
`fillA` computes it. -/
def raw (pkgEnv : Env) : List RIn :=
  [.step (req 1) none, .step (req 2) none, pass 1 env0 (.clawback xC), pass 2 env0 (.clawback xC),
   .step (.net (.emit 1 10)) none, .step (.net (.emit 2 10)) none,
   .step (.net (.deliver 1 env0 ⟨2, 10⟩)) none, .step (.net (.deliver 2 env0 ⟨1, 10⟩)) none,
   .observe 1 b0, .observe 2 b0,
   pass 1 envC .firePass, pass 2 envC .firePass, .step (.net (.deliverPartial 1 envD (part xC 2))) none,
   pass 1 pkgEnv (.packageAccepted xC.id), pass 1 pkgEnv (.send xC.id)]

/-- Each pass carrying the check computed at its own state in the first family, and each delivery the label of the
newest envelope of its partial there. -/
def fillA : RFed → List RIn → List RIn
  | _, [] => []
  | R, .observe i b :: rest => .observe i b :: fillA (robserve R i b) rest
  | R, .step p h :: rest =>
    let p' : PStep := match p with
      | .net (.process i env .ladderPass) =>
        .net (.process i { env with ladder := RungRelease.listed lcA R.sw R.T i } .ladderPass)
      | .net (.process i env .firePass) =>
        .net (.process i { env with withheld := LadderRelease.withheldAt lcA R.sw R.T i,
                                    starved := LadderRelease.starvedAt lcA R.sw R.T i } .firePass)
      | p => p
    let h' : Option Nat := match p' with
      | .net (.deliverPartial _ _ x) => (R.vf.envs.find? fun z => z.1 == x).bind (·.2)
      | _ => h
    .step p' h' :: fillA (rapply keys gA lcfgA rA R (p'.step tblsD) h') rest

/-- The history: the package step and the send at wall 80. -/
def sched : List RIn := fillA R0 (raw envD)

/-- The same with the package step and the send at wall 95. -/
def schedT : List RIn := fillA R0 (raw envT)

/-- Node 1's kernel package step and kernel send of the claw-back at wall 80. -/
def pkgIn : RIn := pass 1 envD (.packageAccepted xC.id)
def sendIn : RIn := pass 1 envD (.send xC.id)

/-- The history's first 12 inputs, through the fire passes: node 2's partial is not delivered. -/
def pre : List RIn := sched.take 12

/-- The package step attempted on that prefix, and the send taken on it instead. -/
def schedP : List RIn := pre ++ [pkgIn]
def schedR : List RIn := pre ++ [sendIn]

/-- Wall 80 with a chain view naming the hot spend's transaction, which node 1's reading of the vault does not show. -/
def envV : Env := envAt 80 30 [sp0.tx]

/-- Node 1's package step at that instant, attempted on the history's first 13 inputs, the delivery included; and the
send taken on the same prefix instead. -/
def pkgV : RIn := pass 1 envV (.packageAccepted xC.id)
def schedV : List RIn := sched.take 13 ++ [pkgV]
def schedVR : List RIn := sched.take 13 ++ [sendIn]

/-- A schedule of one family as the layer's steps, the readings as observe steps. -/
def layerOf (tbls : Nat → Enrolment) : List RIn → List (RungAssembly.Step × Option (Option Nat))
  | [] => []
  | .observe i b :: rest => (.base (.observe i b), some none) :: layerOf tbls rest
  | .step p h :: rest => (.base (.fed (p.step tbls)), some h) :: layerOf tbls rest

/-- In each family the two inputs are the kernel's package step and the kernel's send on the layer, by definition. -/
theorem kernel_steps (tbls : Nat → Enrolment) :
    layerOf tbls [pkgIn, sendIn] =
      [(.base (.fed (.process 1 envD (.packageAccepted xC.id))), some none),
       (.base (.fed (.process 1 envD (.send xC.id))), some none)] := rfl

/-- One family's run of a schedule on the layer. -/
def runL (tbls : Nat → Enrolment) (ss : List RIn) : ReceiptLifecycle.Trace × ReceiptLifecycle.State :=
  ReceiptLifecycle.record cfgA.lc.pre.sweep.keys gA lcfgA rA [] X0 (layerOf tbls ss)

/-- Whether every step of one family's run is admitted with an admissible label, under a configuration. -/
def legalBy (cfg : RungAssembly.Cfg) (tbls : Nat → Enrolment) (ss : List RIn) : Bool :=
  ReceiptLifecycle.legal cfg gA lcfgA rA honest [] X0 (layerOf tbls ss)

theorem execution_of {cfg : RungAssembly.Cfg} (hk : cfg.lc.pre.sweep.keys = cfgA.lc.pre.sweep.keys)
    {tbls : Nat → Enrolment} {ss : List RIn} (h : legalBy cfg tbls ss = true) :
    ReceiptLifecycle.Execution cfg gA lcfgA rA honest (runL tbls ss).1 (runL tbls ss).2 := by
  have hx := ReceiptLifecycle.execution_of_legal (.init X0 X0_fresh) h
  rw [hk] at hx
  exact hx

/-- One family's state after the first `k` inputs of a schedule, and node `i` there. -/
def stOf (tbls : Nat → Enrolment) (ss : List RIn) (k : Nat) : ReceiptLifecycle.State := (runL tbls (ss.take k)).2
def trOf (tbls : Nat → Enrolment) (ss : List RIn) (k : Nat) : ReceiptLifecycle.Trace := (runL tbls (ss.take k)).1
def nodeOf (tbls : Nat → Enrolment) (ss : List RIn) (k i : Nat) : Node := ((stOf tbls ss k).ls.cs.sw.fed.worlds i).node

/-- The two families walked together by section 37's walk, whose stop is the horizon's. -/
def walkA (ss : List RIn) : List (RObs × RObs) :=
  rwalk .committed gA lcfgA rA lcA honest honest keys tblsD tblsN R0 R0 ss

/-! ## The observer -/

/-- The walk starts at the layer's start read as a walk state (`RungSilence.ofLayer`), by definition. Each walk step and
reading is the layer's step read the same way, by definition too (`RungSilence.rapply_layer`,
`RungSilence.robserve_layer`); so, by those definitions, the walk's `RungSilence.RObs` at an input the layer admits is
section 37's observation of the layer's state there. No theorem here states that over a schedule. -/
theorem walk_start : R0 = ofLayer gA lcfgA X0 [] := rfl

/-- What the layer decides at a kernel package step (each resident's assembly decision under the id, and the step's
admission) and at a kernel send (its admission and the submission entry). -/
inductive LObs
  | package (i cid : Nat) (checks : List Bool) (admitted : Bool)
  | send (i cid : Nat) (admitted : Bool) (sub : List (Nat × Bool × Tx))
  deriving DecidableEq, Repr

/-- The layer's part of a step's observation, taken at the state before it; none at any other step. -/
def lobs (cfg : RungAssembly.Cfg) (st : ReceiptLifecycle.State) (T : ReceiptLifecycle.Trace) :
    RungAssembly.Step → Option LObs
  | s@(.base (.fed (.process i _ (.packageAccepted cid)))) =>
    some (.package i cid (((st.ls.cs.sw.fed.worlds i).node.cands.filter (·.id == cid)).map
        (ReceiptLifecycle.candOk cfg st (ReceiptLifecycle.cls gA lcfgA T) i))
      (ReceiptLifecycle.admits cfg gA lcfgA rA honest st T s))
  | s@(.base (.fed (.process i env (.send cid)))) =>
    some (.send i cid (ReceiptLifecycle.admits cfg gA lcfgA rA honest st T s)
      (Lifecycle.sentAt rA st.ls.cs.sw (.fed (.process i env (.send cid)))))
  | _ => none

/-- The layer step and label one family takes for an input. -/
def inStep (tbls : Nat → Enrolment) : RIn → RungAssembly.Step × Option Nat
  | .observe i b => (.base (.observe i b), none)
  | .step p h => (.base (.fed (p.step tbls)), h)

/-- The layer's part of each input's observation along one family's run of a schedule. -/
def lobsFrom (cfg : RungAssembly.Cfg) (tbls : Nat → Enrolment) :
    ReceiptLifecycle.Trace → ReceiptLifecycle.State → List RIn → List (Option LObs)
  | _, _, [] => []
  | T, st, x :: rest =>
    lobs cfg st T (inStep tbls x).1 ::
      lobsFrom cfg tbls ((st, (inStep tbls x).1, (inStep tbls x).2) :: T)
        (ReceiptLifecycle.apply cfgA.lc.pre.sweep.keys gA lcfgA rA st (inStep tbls x).1 (inStep tbls x).2) rest

/-- One input's observation: section 37's, and the layer's part. -/
structure AObs where
  rung : RObs
  layer : Option LObs
  deriving DecidableEq, Repr

/-- **The observer.** The two families' observations of a schedule, one pair per input the walk takes: section 37's
walk's pair, each beside its family's layer part. Inputs past the walk's stop are not compared. -/
def obsPairs (cfg : RungAssembly.Cfg) (ss : List RIn) : List (AObs × AObs) :=
  ((walkA ss).zip ((lobsFrom cfg tblsD [] X0 ss).zip (lobsFrom cfg tblsN [] X0 ss))).map
    fun y => (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)

/-- What `Assembly.guard_pub` takes beside the node at node 1's package step: the authorized set, the registered
claw-backs, the possession and the instant. -/
def guardIn (tbls : Nat → Enrolment) : List Nat × List Nat × List Authority.Sig × Option Backend :=
  let st := stOf tbls sched 13
  let L := ReceiptLifecycle.cls gA lcfgA (trOf tbls sched 13)
  (Sweep.authorizedAt st.ls.cs.sw (ClassAssembly.sweepT L) 1, Assembly.clawTxsAt st.ls.cs.sw (ClassAssembly.sweepT L) 1,
    ReceiptLifecycle.heldAt st 1, st.ls.cs.sw.obs 1)

/-- The observations are equal at every input the walk takes when the walk's pairs are and the two families' layer
parts are one list. -/
theorem pairs_alike : ∀ (w : List (RObs × RObs)) (l : List (Option LObs)), w.all (fun y => y.1 == y.2) = true →
    ((w.zip (l.zip l)).map fun y => ((⟨y.1.1, y.2.1⟩ : AObs), (⟨y.1.2, y.2.2⟩ : AObs))).all (fun y => y.1 == y.2) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: w, b :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.zip_cons_cons, List.map_cons, List.all_cons, h.1, beq_self_eq_true, Bool.true_and]
    exact pairs_alike w l h.2

theorem obsPairs_alike {cfg : RungAssembly.Cfg} {ss : List RIn} (hw : (walkA ss).all (fun y => y.1 == y.2) = true)
    (hl : lobsFrom cfg tblsD [] X0 ss = lobsFrom cfg tblsN [] X0 ss) :
    (obsPairs cfg ss).all (fun y => y.1 == y.2) = true := by
  unfold obsPairs
  rw [hl]
  exact pairs_alike _ _ hw

/-! ## The paired history -/

/-- **The history is a run of section 30's layer in each family** (`DUR-29`). From the layer's fresh start, every input
of the schedule, the readings as observe steps, the pass checks and the delivery's label included, is admitted by
`ReceiptLifecycle.admits` with an admissible label, under both PINs; inputs 13 and 14 are node 1's kernel package step
and kernel send of the claw-back (`kernel_steps`). Every step is quiet: no delivery evicts and no step births under an
id resident at its acting node. -/
@[req "DUR-29"]
theorem pair_on_layer :
    sched.length = 15 ∧ sched[13]? = some pkgIn ∧ sched[14]? = some sendIn ∧
    [tblsD, tblsN].all (fun tbls => legalBy cfgA tbls sched &&
      ReceiptLifecycle.quietRun gA lcfgA rA (runL tbls sched).1) = true := by
  decide +kernel

/-- Each family's history is a `ReceiptLifecycle.Execution` from `ReceiptLifecycle.Fresh`. -/
theorem pair_runs :
    ReceiptLifecycle.Execution cfgA gA lcfgA rA honest (runL tblsD sched).1 (runL tblsD sched).2 ∧
      ReceiptLifecycle.Execution cfgA gA lcfgA rA honest (runL tblsN sched).1 (runL tblsN sched).2 := by
  have h := pair_on_layer.2.2.2
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  exact ⟨execution_of rfl h.1.1, execution_of rfl h.2.1⟩

/-- **Inside the horizon, the walk's part alike** (`DUR-1`, `DUR-7`). Section 37's walk takes all 15 inputs, so every
step's acting node is inside its horizon in both families by the walk's own test, and its observations
(`RungSilence.RObs`) are equal at every input. -/
@[req "DUR-1"]
theorem pair_walk : (walkA sched).length = 15 ∧ (walkA sched).all (fun y => y.1 == y.2) = true := by
  decide +kernel

/-- **The layer's part alike** (`SPN-39`, `DUR-29`). The two families' layer parts are one list: at the package step
each family decides the claw-back's assembly true and admits the step; at the send each admits the step and submits
the claw-back's transaction. -/
@[req "SPN-39"]
theorem pair_layer :
    lobsFrom cfgA tblsD [] X0 sched = lobsFrom cfgA tblsN [] X0 sched ∧
    (lobsFrom cfgA tblsD [] X0 sched).drop 13 =
      [some (.package 1 xC.id [true] true), some (.send 1 xC.id true [(1, false, clawTx)])] := by
  decide +kernel

/-- **A kernel package step and a kernel send inside the horizon, observed alike under both PINs** (`DUR-1`). The
observer's two families' observations (`obsPairs`) are equal at every input of the history. -/
@[req "DUR-1"]
theorem pair_observed_alike : (obsPairs cfgA sched).all (fun y => y.1 == y.2) = true :=
  obsPairs_alike pair_walk.2 pair_layer.1

/-- **The hidden states differ, and the steps are inside node 1's horizon by its driver's read** (`DUR-7`, `DUR-10`).
Before the package step nodes 1 and 2 are armed in the first family and not in the second, and node 1's selected
entry carries the duress bit in the first only; node 1's `T` is 95 in the first family, and at the package step and at
the send its driver's read, the ratchet against the step's sample, is 80, below `T`. -/
@[req "DUR-7"]
theorem pair_hidden :
    (nodeOf tblsD sched 13 1).armed = true ∧ (nodeOf tblsN sched 13 1).armed = false ∧
    (nodeOf tblsD sched 13 2).armed = true ∧ (nodeOf tblsN sched 13 2).armed = false ∧
    (nodeOf tblsD sched 13 1).selected.map (·.2) = [true] ∧ (nodeOf tblsN sched 13 1).selected.map (·.2) = [false] ∧
    (nodeOf tblsD sched 13 1).T = Wall.sample 95 ∧ (nodeOf tblsD sched 14 1).T = Wall.sample 95 ∧
    (nodeOf tblsD sched 13 1).ratchet.latest envD.eff = Effective.ofWall (Wall.sample 80) (HighWater.sample 0) ∧
    (nodeOf tblsD sched 14 1).ratchet.latest envD.eff = Effective.ofWall (Wall.sample 80) (HighWater.sample 0) ∧
    (Effective.ofWall (Wall.sample 80) (HighWater.sample 0)).deadlineReached (Wall.sample 95) = false := by
  decide +kernel

/-- **The outcome** (`SPN-39`, `DUR-29`). In both families the package step leaves the claw-back's package accepted
at node 1, and at the end the submission history is the one entry the send made. -/
@[req "SPN-39"]
theorem pair_outcome :
    [tblsD, tblsN].all (fun tbls =>
      ((nodeOf tbls sched 14 1).cands.find? (·.id == xC.id)).map (·.packageOk) == some true &&
        (runL tbls sched).2.ls.subs == [(1, false, clawTx)]) = true := by
  decide +kernel

/-- **What the package step's guard reads, alike on this history** (`SPN-39`). At node 1's package step the
authorized set, the registered claw-backs, the possession (`ReceiptLifecycle.heldAt`) and the observation are the same
in both families, and so is node 1's `Silence.pubNode` projection, while the node itself differs. These are what
`Assembly.guard_pub` takes; on this history they are decided, not derived. -/
@[req "SPN-39"]
theorem guard_inputs_alike :
    guardIn tblsD = guardIn tblsN ∧
      Silence.pubNode rA (nodeOf tblsD sched 13 1) = Silence.pubNode rA (nodeOf tblsN sched 13 1) ∧
      nodeOf tblsD sched 13 1 ≠ nodeOf tblsN sched 13 1 := by
  decide +kernel

/-! ## The limiting case -/

/-- **A common refusing decision at the package step, observed alike** (`SPN-39`, `DUR-1`). On the history's first 12
inputs, node 2's partial not yet delivered, node 1 holds one signature on the claw-back, short of its threshold 2, in
both families (`Sweep.possessed` false; true after the delivery, at input 13 of the history). The prefix is a run of
the layer in both families, and the layer refuses the package step on it in both. Section 37's walk takes the 13
inputs, the attempted package step included, since it reads `Federation.admits` and the horizon only, and its
observations are equal at each; the two layer parts are one list, ending with the claw-back's assembly decided false
and the step not admitted. The walk's observation at the attempted step is of a step the layer refuses. -/
@[req "SPN-39"]
theorem package_refused :
    schedP.length = 13 ∧
    [tblsD, tblsN].all (fun tbls =>
      !Sweep.possessed scfgA (nodeOf tbls sched 12 1).t (ReceiptLifecycle.heldAt (stOf tbls sched 12) 1) xC &&
        Sweep.possessed scfgA (nodeOf tbls sched 13 1).t (ReceiptLifecycle.heldAt (stOf tbls sched 13) 1) xC &&
        legalBy cfgA tbls pre && !legalBy cfgA tbls schedP) = true ∧
    lobsFrom cfgA tblsD [] X0 schedP = lobsFrom cfgA tblsN [] X0 schedP ∧
    (lobsFrom cfgA tblsD [] X0 schedP).drop 12 = [some (.package 1 xC.id [false] false)] := by
  decide +kernel

@[req "DUR-1"]
theorem package_refused_walk : (walkA schedP).length = 13 ∧ (walkA schedP).all (fun y => y.1 == y.2) = true := by
  decide +kernel

/-- The refused package step, observed alike. -/
@[req "DUR-1"]
theorem package_refused_alike : (obsPairs cfgA schedP).all (fun y => y.1 == y.2) = true :=
  obsPairs_alike package_refused_walk.2 package_refused.2.2.1

/-- **The run goes on from the refused step's prefix, and its send submits nothing** (`DUR-29`). The send taken on the
same prefix instead (`schedR`) is admitted in both families, observed alike, and submits nothing: its submission entry
and the submission history are empty in both. That does not depend on the refusal: with no package step the send has
no accepted package to send. -/
@[req "DUR-29"]
theorem refused_sends_nothing :
    schedR.length = 13 ∧
    [tblsD, tblsN].all (fun tbls => legalBy cfgA tbls schedR && (runL tbls schedR).2.ls.subs.isEmpty) = true ∧
    lobsFrom cfgA tblsD [] X0 schedR = lobsFrom cfgA tblsN [] X0 schedR ∧
    (lobsFrom cfgA tblsD [] X0 schedR).drop 12 = [some (.send 1 xC.id true [])] := by
  decide +kernel

@[req "DUR-1"]
theorem refused_send_walk : (walkA schedR).length = 13 ∧ (walkA schedR).all (fun y => y.1 == y.2) = true := by
  decide +kernel

/-- The send after the refused package step, observed alike. -/
@[req "DUR-1"]
theorem refused_send_alike : (obsPairs cfgA schedR).all (fun y => y.1 == y.2) = true :=
  obsPairs_alike refused_send_walk.2 refused_sends_nothing.2.2.1

/-- **On the same prefix, a common refusal at the layer's admission** (`SPN-39`, `DUR-21`). On the history's first 13
inputs, the delivery included, node 1's package step at an instant whose chain view names a transaction node 1's
reading does not show (`Settlement.shows` false): the prefix is a run of the layer in both families, and the layer
refuses the step in both, its chain-view read (`Settlement.readOk`) failing. Section 37's walk takes the 14 inputs with
equal observations, and the two layer parts are one list, ending with the claw-back's assembly decided true and the
step not admitted. The walk's observation at the attempted step is of a step the layer refuses. -/
@[req "SPN-39"]
theorem view_refused :
    schedV.length = 14 ∧ Settlement.shows b0 sp0.tx = false ∧
    [tblsD, tblsN].all (fun tbls => legalBy cfgA tbls (sched.take 13) && !legalBy cfgA tbls schedV) = true ∧
    lobsFrom cfgA tblsD [] X0 schedV = lobsFrom cfgA tblsN [] X0 schedV ∧
    (lobsFrom cfgA tblsD [] X0 schedV).drop 13 = [some (.package 1 xC.id [true] false)] := by
  decide +kernel

@[req "DUR-1"]
theorem view_refused_walk : (walkA schedV).length = 14 ∧ (walkA schedV).all (fun y => y.1 == y.2) = true := by
  decide +kernel

/-- The refused package step on the same prefix, observed alike. -/
@[req "DUR-1"]
theorem view_refused_alike : (obsPairs cfgA schedV).all (fun y => y.1 == y.2) = true :=
  obsPairs_alike view_refused_walk.2 view_refused.2.2.2.1

/-- **The send on that prefix submits nothing** (`DUR-29`). The send taken on the same 13 inputs instead of the package
step is admitted in both families, observed alike, and submits nothing: its submission entry and the submission history
are empty in both. -/
@[req "DUR-29"]
theorem view_sends_nothing :
    schedVR.length = 14 ∧
    [tblsD, tblsN].all (fun tbls => legalBy cfgA tbls schedVR && (runL tbls schedVR).2.ls.subs.isEmpty) = true ∧
    lobsFrom cfgA tblsD [] X0 schedVR = lobsFrom cfgA tblsN [] X0 schedVR ∧
    (lobsFrom cfgA tblsD [] X0 schedVR).drop 13 = [some (.send 1 xC.id true [])] := by
  decide +kernel

@[req "DUR-1"]
theorem view_send_walk : (walkA schedVR).length = 14 ∧ (walkA schedVR).all (fun y => y.1 == y.2) = true := by
  decide +kernel

/-- The send on the same prefix, observed alike. -/
@[req "DUR-1"]
theorem view_send_alike : (obsPairs cfgA schedVR).all (fun y => y.1 == y.2) = true :=
  obsPairs_alike view_send_walk.2 view_sends_nothing.2.2.1

/-- **Where the comparison stops** (`DUR-7`). The same history with the package step and the send at wall 95, the first
family's `T`: the schedule is a run of the layer in both families, and section 37's walk takes 13 inputs and stops at
the package step, which is admitted, node 1 being armed with `T` reached in the first family (outside its horizon)
and inside its horizon in the second. The walk compares no later input. -/
@[req "DUR-7"]
theorem assembly_horizon :
    [tblsD, tblsN].all (fun tbls => legalBy cfgA tbls schedT) = true ∧ (walkA schedT).length = 13 ∧
    (nodeOf tblsD schedT 13 1).T = Wall.sample 95 ∧ envT.wall = Wall.sample 95 ∧
    (nodeOf tblsD schedT 13 1).armed = true ∧ preHorizon rA envT (nodeOf tblsD schedT 13 1) = false ∧
    preHorizon rA envT (nodeOf tblsN schedT 13 1) = true ∧
    (match schedT[13]? with
      | some (RIn.step p _) =>
        Federation.admits honest (stOf tblsD schedT 13).ls.cs.sw.fed (p.step tblsD) &&
          !inside rA (stOf tblsD schedT 13).lf (p.step tblsD) && inside rA (stOf tblsN schedT 13).lf (p.step tblsN)
      | _ => false) = true := by
  decide +kernel

end BtcPolicy.Exhibits.AssemblyPair
