import BtcPolicy.RungSilence
import BtcPolicy.Exhibits.Fixtures
/-! The exhibits of SILENCE over the rung-release steps (`BtcPolicy.RungSilence`), the first law of the proof record's
*The system laws*, on the lifecycle layer with the expiry-aware receipt.

**Rule and configuration values.** The runs take the kernel's rule values, the ledger's guard values, the marker and
the ladder's configuration written out field by field, not `Kernel.current`, `Ledger.current`, `Silence.current` or the
`current` values of the coverage, ancestry and cursor parameters, so that the workflow's flips of those values do not
reach these exhibits. The claw-back candidate is written out too. The holder decisions read effective time 95, where
the deadline the decision computes, the spend's fire time less `ε`, is the sample itself, so `T` is 95 whether or not
the decision clamps it, as in `Exhibits.Threshold`.

**The run.** Nodes 1, 2 and 3 of `Exhibits.EndToEnd.fed0`, empty Hot ledgers, keys 1, 2 and 3. Each node reads the vault
(`Exhibits.CommonRun.inst Exhibits.RungRelease.vm`, a median of 100), then takes the request with the hot spend
`Exhibits.Ingress.sp0` and the Escape `Exhibits.RungRelease.esR`, which retains the rungs `Exhibits.Ladder.R1` and
`Exhibits.Ladder.R2` above its base, with PIN 1: the duress PIN in the first family (`Exhibits.LedgerSilence.tblsD`) and
an ordinary PIN in the second (`Exhibits.LedgerSilence.tblsN`). Nodes 1 and 2 relay and decide, which arms both at
`T = 95` in the first family and neither in the second; node 3 never decides and holds a duress Carrier in the first
family only. A claw-back is registered at node 3, which then takes a fire pass and a ladder pass at wall 170; node 1
takes a ladder pass at wall 95, its `T`. Each pass carries the check computed at its own state in the first family (`fillR`).

**Controls.** `tools/check_retained_controls.py` flips `RungSilence.currentRungRead` to its twin `duressRead` and
requires exactly `rung_read_public` to be decided false. -/

namespace BtcPolicy.Exhibits.RungSilence
open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.Silence BtcPolicy.FedSilence
open BtcPolicy.RungSilence
open BtcPolicy.Sweep (Backend)
open BtcPolicy.Kernel.RegistrationCases (env0 envAt)
open BtcPolicy.Exhibits.Ingress (ctx0 sp0)
open BtcPolicy.Exhibits.EndToEnd (honest fed0)
open BtcPolicy.Exhibits.LedgerSilence (L0 L0_fresh L0_sweep tblsD tblsN)
open BtcPolicy.Exhibits.RungRelease (esR vm)

/-! ## The values -/

/-- The kernel's rule values as they stand, written out. -/
def rR : Rules :=
  { retire := .byMono, reauth := .beforeSend, poison := .asserted, defeat := .terminalFlag,
    traversal := .always, dynamics := .dynamic, registration := .preserve, refusedOpening := .acceptedOnly,
    inheritance := .inherit, intentRetention := .tombstones, ingressTime := .duressOnly, startSeed := .ratchet,
    hotDomain := .notClosed, acceptRead := .registered, entryTarget := .escapeRole, expiryRead := .registered,
    closeTime := .ratchet, driverTime := .ratchet, clampOn := .priorArm, holdCheck := .hotClock,
    pendingSource := .record }

/-- The ledger's guard values as they stand, written out. -/
def gR : Guards := { settlement := .retainOnMempool, release := .acceptedAdmission, refund := .onCollection }

/-- The expiry-aware receipt's cap and window. -/
def cfgX : Config := { cap := 1000, window := 600 }

/-- The ladder over `Exhibits.Integrated.ibook`, a floor of 1, with every choice written out. -/
def rScfg : Sweep.Cfg :=
  { pct := Coverage.floorPct, keys := [1, 2, 3], book := Exhibits.Integrated.ibook, creator := fun _ => 7,
    denominator := .restoreAll, external := .countedWhenSpent, ancestry := .overResident }
def rLc : Ladder.Cfg := { pre := { sweep := rScfg, legacyLen := fun _ => 100, floor := 1 }, quota := 600, anchor := .onF }
def rCfg : RungAssembly.Cfg := { lc := rLc, witnesses := fun _ => [], test := fun _ _ => [] }

/-- The receivers' configured keys. -/
def keys : List Nat := honest

/-- The vault the nodes read: the coin at the book's value, a median of 100. -/
def b0 : Backend := Exhibits.CommonRun.inst vm

/-- A claw-back candidate as the checks hand it to the kernel, written out. -/
def clw : Cand :=
  { id := 31, tx := Ingress.tx ctx0 Exhibits.Clawback.clReq.member, hot := false, quorum := false, frozen := false,
    terminal := false, settled := false, broadcast := false, released := false, heldSigners := [],
    packageOk := false, fireAt := none, windowClose := none, expiry := Wall.sample 2000 }

/-- Effective time 95, the holder decisions; wall 170, node 3's passes; wall 95 again, node 1's ladder pass, exactly
at the first family's `T` and inside the Escape's window there. -/
def envArm : Env := envAt 95 30
def envR : Env := envAt 170 165
def envH : Env := envAt 95 35

/-- Node `i` presents the request with PIN 1. -/
def req (i : Nat) : PStep := .input i env0 (.request 10 1 (Wall.sample 200) sp0 esR)

def pass (i : Nat) (env : Env) (e : Event) : RIn := .step (.net (.process i env e)) none

/-- The schedule as written, each pass carrying nothing until `fillR` computes its check. -/
def raw : List RIn :=
  [.observe 1 b0, .observe 2 b0, .observe 3 b0, .step (req 1) none, .step (req 2) none, .step (req 3) none,
   .step (.net (.emit 1 10)) none, .step (.net (.emit 2 10)) none, .step (.net (.deliver 1 envArm ⟨2, 10⟩)) none,
   .step (.net (.deliver 2 envArm ⟨1, 10⟩)) none, pass 3 envR (.clawback clw), pass 3 envR .firePass,
   pass 3 envR .ladderPass, pass 1 envH .ladderPass]

/-- Each pass carrying the check computed at its own state in the first family. -/
def fillR : RFed → List RIn → List RIn
  | _, [] => []
  | R, .observe i b :: rest => .observe i b :: fillR (robserve R i b) rest
  | R, .step p h :: rest =>
    let p' : PStep := match p with
      | .net (.process i env .ladderPass) =>
        .net (.process i { env with ladder := RungRelease.listed rLc R.sw R.T i } .ladderPass)
      | .net (.process i env .firePass) =>
        .net (.process i { env with withheld := LadderRelease.withheldAt rLc R.sw R.T i,
                                    starved := LadderRelease.starvedAt rLc R.sw R.T i } .firePass)
      | p => p
    .step p' h :: fillR (rapply keys gR cfgX rR R (p'.step tblsD) h) rest

def R0 : RFed := RFed.init L0 fun _ => none

def sched : List RIn := fillR R0 raw

/-- One family's walk state after the schedule's first `k` inputs. -/
def runR (tbls : Nat → Enrolment) (k : Nat) : RFed :=
  (sched.take k).foldl (fun R x => match x with
    | .observe i b => robserve R i b
    | .step p h => rapply keys gR cfgX rR R (p.step tbls) h) R0

/-- The two families walked together, under a read. -/
def walkBy (rd : RungRead) : List (RObs × RObs) :=
  rwalkBy rd .committed gR cfgX rR rLc honest honest keys tblsD tblsN R0 R0 sched

def walkR : List (RObs × RObs) := rwalk .committed gR cfgX rR rLc honest honest keys tblsD tblsN R0 R0 sched

/-- An observation's rung-release part. -/
def rungOf : RObs → Option RungObs
  | .step _ o => o
  | .observed _ _ => none

/-- The rung-release observation of the walk's `k`-th entry, in the first family. -/
def rungAt (k : Nat) : Option (Option RungObs) := (walkR[k]?).map fun y => rungOf y.1

def nodeAt (tbls : Nat → Enrolment) (k i : Nat) : Node := ((runR tbls k).vf.lf.fed.worlds i).node

/-- Rows of the partial inventory under a commitment. -/
def rowsUnder (tbls : Nat → Enrolment) (k cid : Nat) : Nat := ((runR tbls k).vf.lf.fed.parts.filter (·.cid == cid)).length

/-! ## Inside the horizon -/

/-- **The rung-release steps inside the walk, under both PINs** (`DUR-1`, `DUR-21`, `DUR-27`).
`RungSilence.rfed_silence_fresh` at the values as they stand: the two families emit equal `RungSilence.RObs` at every
step of the walk, 13 inputs, the readings included and node 1's ladder pass excluded, and the comparison computed on
the walk agrees. The hidden states differ: nodes 1
and 2 are armed in the first family and neither in the second, and node 3 holds a duress Carrier in the first family
only. At node 3's fire pass and ladder pass the check is shown, the ladder release nonempty, and each step carries it
and reads its chain view off the node's observation. The records and the Held projection are the same at every honest
node at the end. -/
@[req "DUR-1"]
theorem rung_silent :
    (∀ y ∈ walkR, y.1 = y.2) ∧
    walkR.all (fun y => y.1 == y.2) = true ∧ walkR.length = 13 ∧
    (nodeAt tblsD 10 1).armed = true ∧ (nodeAt tblsD 10 2).armed = true ∧
    (nodeAt tblsN 10 1).armed = false ∧ (nodeAt tblsN 10 2).armed = false ∧
    (nodeAt tblsD 10 3).carriers.any (·.duress) = true ∧ (nodeAt tblsN 10 3).carriers.any (·.duress) = false ∧
    [11, 12].all (fun k => match rungAt k with
      | some (some o) => o.admitted
      | _ => false) = true ∧
    (match rungAt 12 with
      | some (some (.ladder _ l _ _)) => !l.isEmpty
      | _ => false) = true ∧
    honest.all (fun j => (runR tblsD 13).vf.store j == (runR tblsN 13).vf.store j &&
      VariantSilence.vheld (runR tblsD 13).vf j == VariantSilence.vheld (runR tblsN 13).vf j) = true := by
  refine ⟨rfed_silence_fresh rfl rLc rfl rfl rfl rfl rfl honest honest keys tblsD tblsN L0 L0_fresh L0_sweep _ sched,
    ?_⟩
  decide +kernel

/-- **A real release at a rung-release step inside the horizon, and the ladder pass there** (`DUR-27`, `SPN-38`). In
both families node 3's fire pass at wall 170 queues the claw-back's base partial: no row under its commitment before,
one after. Neither family's ladder pass at node 3 queues a row: its Escape has no fire time, since node 3 never
decided. -/
@[req "DUR-27"]
theorem rung_releases :
    [tblsD, tblsN].all (fun tbls =>
      rowsUnder tbls 11 clw.id == 0 && rowsUnder tbls 12 clw.id == 1 &&
        (runR tbls 13).vf.lf.fed.parts.length == (runR tbls 12).vf.lf.fed.parts.length) = true := by
  decide +kernel

/-- The schedule of one family as the layer's steps. -/
def layerOf (tbls : Nat → Enrolment) : List RIn → List (RungAssembly.Step × Option (Option Nat))
  | [] => []
  | .observe i b :: rest => (.base (.observe i b), some none) :: layerOf tbls rest
  | .step p h :: rest => (.base (.fed (p.step tbls)), some h) :: layerOf tbls rest

/-- The layer's start: the federation and ledgers of the walk's start, and the vault as the truth. -/
def L0L : ReceiptLifecycle.State := { ls := { cs := { sw := { fed := fed0, truth := b0 } } }, leds := fun _ => [] }

/-- **The walk's inputs are a run of the layer in each family** (`DUR-21`, `DUR-27`). From the layer's start, every
input of the schedule, the readings as observe steps, is admitted by `ReceiptLifecycle.admits` with an admissible
label, in both families: each pass's check, computed on the walk's state, is the one the layer computes. -/
@[req "DUR-27"]
theorem rung_on_layer :
    [tblsD, tblsN].all (fun tbls =>
      ReceiptLifecycle.legal rCfg gR cfgX rR honest [] L0L (layerOf tbls sched)) = true := by
  decide +kernel

/-! ## The horizon -/

/-- **The horizon is `FedSilence.walk`'s, and the first rung release is at it** (`DUR-7`, `DUR-27`). The walk stops at
node 1's ladder pass, whose sample, wall 95, is exactly the first family's `T`: the step is admitted, outside the first
family's horizon (armed, `T` reached) and inside the second's. There the first family's pass queues partials of the
Escape's ladder, its window open, and the second's queues none, the Escape's selected entry carrying no duress bit. -/
@[req "DUR-7"]
theorem rung_horizon :
    sched.length = 14 ∧ walkR.length = 13 ∧ (nodeAt tblsD 13 1).T = Wall.sample 95 ∧ envH.wall = Wall.sample 95 ∧
    (match sched[13]? with
      | some (RIn.step p _) =>
        Federation.admits honest (runR tblsD 13).vf.lf.fed (p.step tblsD) &&
          !inside rR (runR tblsD 13).vf.lf (p.step tblsD) && inside rR (runR tblsN 13).vf.lf (p.step tblsN) &&
          decide ((rapply keys gR cfgX rR (runR tblsD 13) (p.step tblsD) none).vf.lf.fed.parts.length >
            (runR tblsD 13).vf.lf.fed.parts.length) &&
          (rapply keys gR cfgX rR (runR tblsN 13) (p.step tblsN) none).vf.lf.fed.parts.length ==
            (runR tblsN 13).vf.lf.fed.parts.length
      | _ => false) = true := by
  decide +kernel

/-! ## The read the comparison detects -/

set_option maxRecDepth 20000 in
/-- **The rung-release observations under the read as it stands** (the control `silence-rung`). At every pair of the
walk under `RungSilence.currentRungRead` the rung-release parts are equal. Red under the twin `duressRead`, whose
ladder release lists nothing at a node that is armed or holds a duress Carrier: at node 3's ladder pass the first
family shows an empty release and a refused step, the second the computed ones. The recursion depth lets the failure
print its proposition. -/
@[req "DUR-1"]
theorem rung_read_public : (walkBy currentRungRead).all (fun y => rungOf y.1 == rungOf y.2) = true := by
  decide +kernel

/-- **A rung decision read off hidden duress state is a difference the comparison sees.** Not a rule the protocol has
had: under the twin read `duressRead` the ladder release lists nothing at a node that is armed or holds a duress
Carrier. Node 3's ladder pass at wall 170 is inside the walk in both families, and its two observations differ. -/
@[req "DUR-1"]
theorem duress_read_leaks :
    (walkBy .duressRead).length = 13 ∧
    (match (walkBy .duressRead)[12]? with
      | some y => rungOf y.1 != rungOf y.2
      | none => false) = true := by
  decide +kernel

end BtcPolicy.Exhibits.RungSilence
