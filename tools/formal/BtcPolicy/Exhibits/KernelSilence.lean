import BtcPolicy.KernelSilence
import BtcPolicy.Exhibits.Fixtures
/-! The exhibits of SILENCE over the kernel's package step and the kernel's send (`BtcPolicy.KernelSilence`), the first
law of the proof record's *The system laws*, on the lifecycle layer with the expiry-aware receipt.

**The history.** Section 40's paired history (`Exhibits.AssemblyPair.sched`), written out again here, since the exhibit
modules do not import one another: the same values, start and schedule. The runs take the kernel's rule values, the Hot
ledger's guard values, the marker and a configuration whose coverage, ancestry, cursor and package-verdict choices are
written out field by field, not the `current` values, so that the workflow's flips of those values do not reach these
exhibits. Nodes 1, 2 and 3, each with `T` at 1000 before any holder decision (section 40 says why), empty Hot ledgers,
keys 1, 2 and 3. Nodes 1 and 2 take the request with the hot spend `Exhibits.Ingress.sp0` and the Escape
`Exhibits.Ingress.es0` with PIN 1, the duress PIN in the first family (`Exhibits.LedgerSilence.tblsD`) and an ordinary
PIN in the second (`Exhibits.LedgerSilence.tblsN`), and the claw-back `xC`, at wall 50; they relay and decide at wall
50, which arms both at `T = 95` in the first family and neither in the second; both read the vault and fire at 70; node
2's partial reaches node 1 at 80; node 1 takes the kernel package step (input 13) and the kernel send (input 14) of the
claw-back at 80, below its `T` in the first family.

**Controls.** `tools/check_retained_controls.py` flips `KernelSilence.currentKernelRead` to each of its twins and
requires exactly one theorem here to be decided false: under `armedPackage`, `package_read_public`; under `armedSend`,
`send_read_public`. -/

namespace BtcPolicy.Exhibits.KernelSilence
open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.Silence BtcPolicy.FedSilence
open BtcPolicy.KernelSilence
open BtcPolicy.RungSilence (RIn RObs RFed robserve rapply ofLayer)
open BtcPolicy.Sweep (Backend)
open BtcPolicy.Kernel.RegistrationCases (A env0 envAt)
open BtcPolicy.Exhibits.Ingress (ctx0 sp0 es0 rung)
open BtcPolicy.Exhibits.EndToEnd (honest part v)
open BtcPolicy.Exhibits.LedgerSilence (tblsD tblsN)

/-! ## The values, as section 40 writes them -/

/-- The kernel's rule values as they stand, written out. -/
def rK : Rules :=
  { retire := .byMono, reauth := .beforeSend, poison := .asserted, defeat := .terminalFlag,
    traversal := .always, dynamics := .dynamic, registration := .preserve, refusedOpening := .acceptedOnly,
    inheritance := .inherit, intentRetention := .tombstones, ingressTime := .duressOnly, startSeed := .ratchet,
    hotDomain := .notClosed, acceptRead := .registered, entryTarget := .escapeRole, expiryRead := .registered,
    closeTime := .ratchet, driverTime := .ratchet, clampOn := .priorArm, holdCheck := .hotClock,
    pendingSource := .record }

/-- The Hot ledger's guard values as they stand, written out, and a cap no acceptance here reaches. -/
def gK : Guards := { settlement := .retainOnMempool, release := .acceptedAdmission, refund := .onCollection }
def lcfgK : Config := { cap := 1000, window := 600 }

/-- A claw-back over the vault's coin paying the escape wallet only. -/
def clawM : Ingress.Member := rung 97 Ingress.escapeSequence
def qC : Ingress.ClawbackRequest := { member := clawM, expiry := 300 }
def clawTx : Tx := Ingress.tx ctx0 clawM

/-- The book of the common run with the claw-back delivering what the Escape delivers. -/
def bookK : Sweep.Book :=
  { CommonRun.book with
    delivered := fun tx => if tx == es0.tx.id || tx == sp0.tx.id || tx == clawTx.id then 499800 else 0 }
def witK (x : Nat) : List Nat := if x == es0.tx.id || x == sp0.tx.id || x == clawTx.id then [476] else []
def scfgK : Sweep.Cfg :=
  { pct := Coverage.floorPct, keys := [1, 2, 3], book := bookK, creator := fun _ => 7,
    denominator := .restoreAll, external := .countedWhenSpent, ancestry := .overResident }
def preK : PreRelease.Cfg := { sweep := scfgK, legacyLen := fun _ => 100, floor := 1 }
def lcK : Ladder.Cfg := { pre := preK, quota := 600, anchor := .onF }

/-- The configuration: the ladder, the witnesses, and a backend whose package verdict accepts every package here. -/
def cfgK : RungAssembly.Cfg := { lc := lcK, witnesses := witK, test := Assembly.core [] }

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
def fedK : Federation.Fed :=
  { worlds := fun i => { node := { A with id := i, holdSecs := 100, T := Wall.sample 1000 }, exposure := [] },
    net := [] }

def LK : LFed := { fed := fedK, leds := fun _ => [] }

/-- The layer's start: the federation and ledgers of the walk's start, and the vault as the truth. -/
def X0 : ReceiptLifecycle.State := { ls := { cs := { sw := { fed := fedK, truth := b0 } } }, leds := fun _ => [] }

/-- The walk's start. -/
def R0 : RFed := RFed.init LK fun _ => none

theorem LK_fresh : Federation.Fresh honest LK.fed := by
  unfold Federation.Fresh
  decide

theorem LK_sweep : ∀ i ∈ honest, (LK.fed.worlds i).node.sweepActive = false := by
  decide

theorem X0_fresh : ReceiptLifecycle.Fresh honest X0 :=
  ⟨⟨⟨⟨LK_fresh, rfl, fun _ => rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩

/-- Wall 70, the fire passes; wall 80, the delivery, the package step and the send; wall 95, the first family's `T`. -/
def envC : Env := envAt 70 20
def envD : Env := envAt 80 30
def envT : Env := envAt 95 35

/-- Node `i` presents the request with PIN 1. -/
def req (i : Nat) : PStep := .input i env0 (.request 10 1 (Wall.sample 200) sp0 es0)

def pass (i : Nat) (env : Env) (e : Event) : RIn := .step (.net (.process i env e)) none

/-- The schedule as written, the package step and the send at `pkgEnv`. -/
def raw (pkgEnv : Env) : List RIn :=
  [.step (req 1) none, .step (req 2) none, pass 1 env0 (.clawback xC), pass 2 env0 (.clawback xC),
   .step (.net (.emit 1 10)) none, .step (.net (.emit 2 10)) none,
   .step (.net (.deliver 1 env0 ⟨2, 10⟩)) none, .step (.net (.deliver 2 env0 ⟨1, 10⟩)) none,
   .observe 1 b0, .observe 2 b0,
   pass 1 envC .firePass, pass 2 envC .firePass, .step (.net (.deliverPartial 1 envD (part xC 2))) none,
   pass 1 pkgEnv (.packageAccepted xC.id), pass 1 pkgEnv (.send xC.id)]

/-- Each pass carrying the check computed at its own state in the first family, and each delivery the label of the
newest envelope of its partial there. -/
def fillK : RFed → List RIn → List RIn
  | _, [] => []
  | R, .observe i b :: rest => .observe i b :: fillK (robserve R i b) rest
  | R, .step p h :: rest =>
    let p' : PStep := match p with
      | .net (.process i env .ladderPass) =>
        .net (.process i { env with ladder := RungRelease.listed lcK R.sw R.T i } .ladderPass)
      | .net (.process i env .firePass) =>
        .net (.process i { env with withheld := LadderRelease.withheldAt lcK R.sw R.T i,
                                    starved := LadderRelease.starvedAt lcK R.sw R.T i } .firePass)
      | p => p
    let h' : Option Nat := match p' with
      | .net (.deliverPartial _ _ x) => (R.vf.envs.find? fun z => z.1 == x).bind (·.2)
      | _ => h
    .step p' h' :: fillK (rapply keys gK lcfgK rK R (p'.step tblsD) h') rest

/-- The history: the package step and the send at wall 80. -/
def sched : List RIn := fillK R0 (raw envD)

/-- The same with the package step and the send at wall 95. -/
def schedT : List RIn := fillK R0 (raw envT)

/-- Whether every step of one family's run on the layer is admitted with an admissible label. -/
def legalOn (tbls : Nat → Enrolment) (ss : List RIn) : Bool :=
  ReceiptLifecycle.legal cfgK gK lcfgK rK honest [] X0 (layerIn tbls ss)

/-- One family's run of a schedule on the layer. -/
def runL (tbls : Nat → Enrolment) (ss : List RIn) : ReceiptLifecycle.Trace × ReceiptLifecycle.State :=
  ReceiptLifecycle.record cfgK.lc.pre.sweep.keys gK lcfgK rK [] X0 (layerIn tbls ss)

/-- One family's walk state after the first `k` inputs of a schedule, and node `i` there. -/
def runK (tbls : Nat → Enrolment) (ss : List RIn) (k : Nat) : RFed := runIn keys gK lcfgK rK tbls R0 (ss.take k)

def nodeAt (tbls : Nat → Enrolment) (ss : List RIn) (k i : Nat) : Node := ((runK tbls ss k).vf.lf.fed.worlds i).node

/-- The two families walked together, under a read. -/
def walkBy (kr : KernelRead) (ss : List RIn) : List (KO × KO) :=
  kwalkBy kr .committed gK lcfgK rK cfgK honest honest keys tblsD tblsN R0 R0 ss

def walkK (ss : List RIn) : List (KO × KO) := kwalk .committed gK lcfgK rK cfgK honest honest keys tblsD tblsN R0 R0 ss

/-- An observation's package-step part, and its send part. -/
def pkgOf : KO → Option KObs
  | ⟨_, some (.package i cid ch a)⟩ => some (.package i cid ch a)
  | _ => none

def sendOf : KO → Option KObs
  | ⟨_, some (.send i cid a s)⟩ => some (.send i cid a s)
  | _ => none

/-! ## Inside the horizon -/

/-- **A kernel package step and a kernel send inside the horizon, under both PINs** (`DUR-1`, `SPN-39`, `DUR-29`).
`KernelSilence.kfed_silence_fresh` at the values as they stand: the two families emit equal `KernelSilence.KO` at every
input of section 40's history, all 15 taken by the walk. The comparison computed on the walk agrees, and at the package
step and the send the kernel part is decided: the claw-back, the one resident under its id, is not Escape-role and the
layer's decision on it is true; the package step's conjuncts hold; the send's conjuncts hold and its submission entry
is the claw-back's transaction, in both families. -/
@[req "DUR-1"]
theorem kernel_silent :
    (∀ y ∈ walkK sched, y.1 = y.2) ∧
    (walkK sched).length = 15 ∧ (walkK sched).all (fun y => y.1 == y.2) = true ∧
    ((walkK sched).drop 13).map (fun y => (y.1.kernel, y.2.kernel)) =
      [(some (.package 1 xC.id [(false, true, none)] true), some (.package 1 xC.id [(false, true, none)] true)),
       (some (.send 1 xC.id true [(1, false, clawTx)]), some (.send 1 xC.id true [(1, false, clawTx)]))] := by
  refine ⟨kfed_silence_fresh rfl cfgK rfl rfl rfl rfl rfl honest honest keys tblsD tblsN LK LK_fresh LK_sweep _ sched,
    ?_⟩
  decide +kernel

/-- **The hidden states differ, and both steps are inside node 1's horizon** (`DUR-7`, `DUR-10`). Before the package
step nodes 1 and 2 are armed in the first family and not in the second, and node 1's selected entry carries the duress
bit in the first only; node 1's `T` is 95 in the first family, and at the package step and at the send its driver's
read, the ratchet against the step's sample, is 80, below `T`. -/
@[req "DUR-7"]
theorem kernel_hidden :
    (nodeAt tblsD sched 13 1).armed = true ∧ (nodeAt tblsN sched 13 1).armed = false ∧
    (nodeAt tblsD sched 13 2).armed = true ∧ (nodeAt tblsN sched 13 2).armed = false ∧
    (nodeAt tblsD sched 13 1).selected.map (·.2) = [true] ∧ (nodeAt tblsN sched 13 1).selected.map (·.2) = [false] ∧
    (nodeAt tblsD sched 13 1).T = Wall.sample 95 ∧ (nodeAt tblsD sched 14 1).T = Wall.sample 95 ∧
    (nodeAt tblsD sched 13 1).ratchet.latest envD.eff = Effective.ofWall (Wall.sample 80) (HighWater.sample 0) ∧
    (nodeAt tblsD sched 14 1).ratchet.latest envD.eff = Effective.ofWall (Wall.sample 80) (HighWater.sample 0) ∧
    (Effective.ofWall (Wall.sample 80) (HighWater.sample 0)).deadlineReached (Wall.sample 95) = false := by
  decide +kernel

/-- **The history is a run of section 30's layer in each family** (`DUR-29`). From the layer's fresh start, every input,
the readings as observe steps, the pass checks and the delivery's label included, is admitted by
`ReceiptLifecycle.admits` with an admissible label, under both PINs, every step quiet; so are its prefixes of 13 and 14
inputs, before the package step and before the send. -/
@[req "DUR-29"]
theorem kernel_on_layer :
    sched.length = 15 ∧
    [tblsD, tblsN].all (fun tbls => legalOn tbls sched && ReceiptLifecycle.quietRun gK lcfgK rK (runL tbls sched).1 &&
      legalOn tbls (sched.take 13) && legalOn tbls (sched.take 14)) = true := by
  decide +kernel

/-- The walk's start is the layer's start read as a walk state, by definition. -/
theorem walk_start : R0 = ofLayer gK lcfgK X0 [] := rfl

/-- **The walk's states are the layer's execution** (`DUR-29`). In each family, wherever the history's first `k` inputs
are legal on the layer from its fresh start, the layer's run of them is a `ReceiptLifecycle.Execution` and the walk
state after them is its state and history read as a walk state (`KernelSilence.runIn_layer`); `kernel_on_layer`
decides that legality for the prefixes before and after the package step and the send, so at inputs 13 and 14 the
kernel parts `kernel_silent` decides are the layer's admission conjuncts beyond `Federation.admits`, its decisions and
its submission entry there (`KernelSilence.admits_kernel`, `KernelSilence.checks_layer`, `KernelSilence.sentAt_layer`). -/
@[req "DUR-29"]
theorem walk_is_layer (tbls : Nat → Enrolment) (k : Nat) (hl : legalOn tbls (sched.take k) = true) :
    ReceiptLifecycle.Execution cfgK gK lcfgK rK honest (runL tbls (sched.take k)).1 (runL tbls (sched.take k)).2 ∧
      runK tbls sched k = ofLayer gK lcfgK (runL tbls (sched.take k)).2 (runL tbls (sched.take k)).1 := by
  refine ⟨ReceiptLifecycle.execution_of_legal (.init X0 X0_fresh) hl, ?_⟩
  rw [runK, walk_start]
  exact runIn_layer keys gK lcfgK rK tbls (sched.take k) X0 []

/-! ## The horizon -/

/-- **Where the comparison stops** (`DUR-7`). The same history with the package step and the send at wall 95, the first
family's `T`: the schedule is a run of the layer in both families, and the walk takes 13 inputs and stops at the
package step, which is admitted, node 1 being armed with `T` reached in the first family (outside its horizon) and
inside its horizon in the second. The walk compares no later input. -/
@[req "DUR-7"]
theorem kernel_horizon :
    [tblsD, tblsN].all (fun tbls => legalOn tbls schedT) = true ∧ (walkK schedT).length = 13 ∧
    (nodeAt tblsD schedT 13 1).T = Wall.sample 95 ∧ envT.wall = Wall.sample 95 ∧
    (nodeAt tblsD schedT 13 1).armed = true ∧ preHorizon rK envT (nodeAt tblsD schedT 13 1) = false ∧
    preHorizon rK envT (nodeAt tblsN schedT 13 1) = true ∧
    (match schedT[13]? with
      | some (RIn.step p _) =>
        Federation.admits honest (runK tblsD schedT 13).vf.lf.fed (p.step tblsD) &&
          !inside rK (runK tblsD schedT 13).vf.lf (p.step tblsD) &&
          inside rK (runK tblsN schedT 13).vf.lf (p.step tblsN)
      | _ => false) = true := by
  decide +kernel

/-! ## The reads the comparison detects -/

set_option maxRecDepth 20000 in
/-- **The package step's observation under the read as it stands** (the control `silence-kernel-package`). At every pair
of the walk under `KernelSilence.currentKernelRead` the package-step parts are equal. Red under the twin
`armedPackage`, which refuses a package step at a node that is armed or holds a duress Carrier: at node 1's package
step the first family shows the step refused, the second admitted. The recursion depth lets the failure print its
proposition. -/
@[req "DUR-1"]
theorem package_read_public : (walkBy currentKernelRead sched).all (fun y => pkgOf y.1 == pkgOf y.2) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- **The send's observation under the read as it stands** (the control `silence-kernel-send`). At every pair of the
walk under `KernelSilence.currentKernelRead` the send parts are equal. Red under the twin `armedSend`, which refuses a
kernel send at a node that is armed or holds a duress Carrier: at node 1's send the first family shows the step
refused, the second admitted. -/
@[req "DUR-1"]
theorem send_read_public : (walkBy currentKernelRead sched).all (fun y => sendOf y.1 == sendOf y.2) = true := by
  decide +kernel

/-- **An arm-dependent package guard is a difference the comparison sees.** Not a rule the protocol has had: under the
twin `armedPackage` node 1's package step is inside the walk in both families and its two kernel parts differ, while
section 37's parts of the walk stay equal. -/
@[req "DUR-1"]
theorem armed_package_leaks :
    (walkBy .armedPackage sched).length = 15 ∧
    (walkBy .armedPackage sched).all (fun y => y.1.rung == y.2.rung) = true ∧
    (match (walkBy .armedPackage sched)[13]? with
      | some y => y.1.kernel != y.2.kernel
      | none => false) = true := by
  decide +kernel

/-- **An arm-dependent kernel-send guard is a difference the comparison sees.** Not a rule the protocol has had: under
the twin `armedSend` node 1's send is inside the walk in both families and its two kernel parts differ, while section
37's parts of the walk stay equal. -/
@[req "DUR-1"]
theorem armed_send_leaks :
    (walkBy .armedSend sched).length = 15 ∧
    (walkBy .armedSend sched).all (fun y => y.1.rung == y.2.rung) = true ∧
    (match (walkBy .armedSend sched)[14]? with
      | some y => y.1.kernel != y.2.kernel
      | none => false) = true := by
  decide +kernel

end BtcPolicy.Exhibits.KernelSilence
