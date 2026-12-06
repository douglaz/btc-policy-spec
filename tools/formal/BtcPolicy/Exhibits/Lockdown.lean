import BtcPolicy.Exhibits.Fixtures
import BtcPolicy.Lockdown
/-! The Lockdown layer's exhibits (`BtcPolicy.Lockdown`), over `Lockdown.currentDriver` and
`Lockdown.currentPoisonAdmission`. Node 1, 2-of-3, armed with
`T = 1000` and nothing resident unless an exhibit says otherwise, in a hand-built state of the layer; each step is
`Lockdown.apply`. The samples sit on both sides of `T` under either driver sample, the acceptance is not hot, so no
budget check runs, and the release authorization holds whatever entry target, so no other guard value as it stands
changes a verdict. The CI controls flip `Lockdown.currentDriver` to each deliberately broken twin of
`Lockdown.DriverRule`, and `Lockdown.currentPoisonAdmission` to its twin `ordinary`, and require exactly the exhibits
named in `tools/check_retained_controls.py` to be decided false. That a node arms on a run of the layer is `Lockdown.lift` with the receipt-aware lifecycle run's own exhibits. -/

namespace BtcPolicy.Exhibits.Lockdown
open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Lockdown
open Kernel.RegistrationCases (cand envAt tx1 txE)

def lcfg : Ledger.Config := { cap := 100, window := 600 }
def keys : List Nat := [1, 2, 3]

/-- Node 1, armed, `T` 1000, nothing resident. -/
def armedNode : Node :=
  { id := 1, t := 2, armed := true, poisoned := false, lockedDown := false, carriers := [], cands := [],
    T := Wall.sample 1000, sweepActive := false, selected := [], duressDelay := 200, epsilon := 5,
    combineSlack := 40, holdSecs := 0 }

def stateOf (n : Node) : ReceiptLifecycle.State :=
  { ls := { cs := { sw := { fed := { worlds := fun _ => { node := n, exposure := [] }, net := [] },
                            truth := Sweep.Cases.vault } } },
    leds := fun _ => [] }

def stepWith (r : Rules) (st : ReceiptLifecycle.State) (s : Lockdown.Step) : ReceiptLifecycle.State :=
  Lockdown.apply keys Ledger.current lcfg r currentDriver st s

def stepAt (st : ReceiptLifecycle.State) (s : Lockdown.Step) : ReceiptLifecycle.State := stepWith Kernel.current st s

def nodeOf (st : ReceiptLifecycle.State) : Node := (worldAt st 1).node

/-- A spend that is not hot and its Escape, accepted at node 1 under a fresh Carrier. -/
def sp : Cand := cand 11 { id := 300, inputs := [7], outflow := 0 } false (some 2100) 5000
def es : Cand := cand 12 { id := 301, inputs := [7, 8], outflow := 0 } false none 5000
def acceptAt (wall : Nat) : Lockdown.Step :=
  .life (.base (.fed (.process 1 (envAt wall wall) (.accept 40 false (Wall.sample 5000) sp es)))) none

/-- Below `T` the attempt leaves the latch clear. Red under `always`. -/
@[req "DUR-7"]
theorem driver_waits : (nodeOf (stepAt (stateOf armedNode) (.drive 1 (envAt 500 500)))).lockedDown = false := by
  decide +kernel

/-- Past `T` the attempt latches, on an empty chain view, on one that shows a transaction, and with `sweep_active`
set and a selected entry. Red under `omitted`, `chainGated` and `sweepGated`. -/
@[req "DUR-7"]
theorem driver_latches_any_view :
    (nodeOf (stepAt (stateOf armedNode) (.drive 1 (envAt 2000 2000)))).lockedDown = true ∧
      (nodeOf (stepAt (stateOf armedNode) (.drive 1 (envAt 2000 2000 [tx1])))).lockedDown = true ∧
      (nodeOf (stepAt (stateOf { armedNode with sweepActive := true, selected := [(12, true)] })
        (.drive 1 (envAt 2000 2000)))).lockedDown = true := by
  decide +kernel

/-- The comparison is `max(ratchet, effective) ≥ T`, with the driver's sample at the ratchet stated here: a ratchet at
`T` latches with the wall at 900; with the ratchet clear the wall at 999 does not and the wall at `T` does. Red under
`omitted` and `always`. -/
@[req "DUR-7"]
theorem driver_reads_ratchet :
    let n : Node := { armedNode with ratchet := Effective.ofWall (Wall.sample 1000) (HighWater.sample 0) }
    (nodeOf (stepWith { Kernel.current with driverTime := .ratchet } (stateOf n) (.drive 1 (envAt 900 900)))).lockedDown
      = true ∧
    (nodeOf (stepWith { Kernel.current with driverTime := .ratchet } (stateOf armedNode) (.drive 1 (envAt 999 999)))).lockedDown
      = false ∧
    (nodeOf (stepWith { Kernel.current with driverTime := .ratchet } (stateOf armedNode) (.drive 1 (envAt 1000 1000)))).lockedDown
      = true := by
  decide +kernel

/-- After the attempt latches, an acceptance at node 1 stages nothing and registers nothing. Red under `omitted`, where
the same acceptance stages a Carrier. -/
@[req "DUR-7"]
theorem latched_refuses_spend :
    let latched := stepAt (stateOf armedNode) (.drive 1 (envAt 2000 2000))
    (nodeOf (stepAt latched (acceptAt 2001))).carriers = [] ∧ (nodeOf (stepAt latched (acceptAt 2001))).cands = [] := by
  decide +kernel

/-- A latched node that is not armed, as a poisoned pass leaves one, stays latched after an attempt whose comparison
is false. Red under `mirror`. -/
@[req "DUR-7"]
theorem latch_survives_attempt :
    (nodeOf (stepAt (stateOf { armedNode with armed := false, poisoned := true, lockedDown := true })
      (.drive 1 (envAt 2000 2000)))).lockedDown = true := by
  decide +kernel

def frozenHot : Cand := { cand 3 tx1 true (some 100) 5000 with frozen := true }

/-- An armed node's frozen hot candidate is still frozen after the attempt latches. Red under `thaw`. -/
@[req "DUR-11"]
theorem freeze_survives_latch :
    (nodeOf (stepAt (stateOf { armedNode with cands := [frozenHot] }) (.drive 1 (envAt 2000 2000)))).cands.all
      (fun c => !c.hot || c.frozen) = true := by
  decide +kernel

def selectedEscape : Cand := { es with pair := some (11, 12), quorum := true }

/-- An armed node's selected Escape, its entry's bit set and `sweep_active` set, is still release-authorized after the
attempt latches: `DUR-7`'s "MUST NOT block the in-flight Escape combine". Red under `halt`. -/
@[req "DUR-7"]
theorem in_flight_after_latch :
    releaseAuthorized Kernel.current
      (nodeOf (stepAt (stateOf { armedNode with sweepActive := true, selected := [(12, true)], cands := [selectedEscape] })
        (.drive 1 (envAt 2000 2000)))) selectedEscape = true := by
  decide +kernel

/-- A configuration of the run's admission, which the poisoned pass's admission must not need. -/
def rcfgL : RungAssembly.Cfg := { lc := Exhibits.Ladder.lcfg 1 600, witnesses := fun _ => [], test := fun _ _ => [] }

/-- The asserted poison gate, stated here so the exhibit reads it whatever the gate's value as it stands. -/
def poisonRules : Rules := { Kernel.current with poison := .asserted }

/-- Node 1 poisoned, not armed, unlatched, with no observation. -/
def poisonedNode : Node := { armedNode with armed := false, poisoned := true }

def poisonedAt (e : Event) : Lockdown.Step := .life (.base (.fed (.process 1 (envAt 2000 2000 [tx1]) e))) none

/-- `DUR-9`'s poisoned pass is admitted at a node with no observation and a chain view showing a transaction, which
the run's own admission refuses, as a fire pass and as a ladder pass, and the fire pass latches. Red under
`ordinary`. -/
@[req "DUR-9"]
theorem poisoned_pass_admitted :
    Lockdown.admits rcfgL Ledger.current lcfg poisonRules [1] (stateOf poisonedNode) [] (poisonedAt .firePass) = true ∧
      Lockdown.admits rcfgL Ledger.current lcfg poisonRules [1] (stateOf poisonedNode) [] (poisonedAt .ladderPass) =
        true ∧
      (nodeOf (stepWith poisonRules (stateOf poisonedNode) (poisonedAt .firePass))).lockedDown = true := by
  decide +kernel

end BtcPolicy.Exhibits.Lockdown
