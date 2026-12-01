import BtcPolicy.Ledger
import BtcPolicy.Policy
import BtcPolicy.ClawbackIngress
/-! SILENCE as a two-run relation (`ADR-0023` decision 14). `DUR-1`: "Every observable a
node emits MUST be identical between a normal-PIN and a duress-PIN request".

**The two worlds.** One request body, two enrolment tables. The bytes, the delivery schedule, the
chain view and every clock sample are the same in both runs; what differs is which class the
node's enrolment gives the presented PIN, and the table is the secret. Two different PIN bodies
would differ in a public input — `SEC-10` scopes silence to "a coordinator that turns hostile at
the wrench", and that coordinator knows what it relayed. The conformance item that drives one
request under each PIN and asserts everything but the PIN equal is the experiment that
approximates this relation; it is not its statement. Applying the relation to SILENCE is also
conditional on `SEC-10`'s "release-history premise": "no node has run a compromised release
while the current PINs were in use". These proofs concern the specified honest transitions;
they do not establish absence of a compromised release or model PIN history retained on a
coordinator by such a release. Applying it is equally conditional on `SEC-10`'s "digest premise",
that the adversary holds no copy of either PIN digest, since a copy tests a PIN against the table,
and that neither PIN is enrolled in another vault, whose nodes can test it; these proofs do not
establish that premise either. Nor do they establish that the adversary holds no
record of either PIN from any source, which its holder can compare with the presented PIN (`DUR-1`).

**The relation is a coupling invariant, not a commuting projection.** `observe ∘ step = stepObs ∘
observe` is the wrong shape twice over: identical observations do not determine the next output,
and exposing the hidden fields that would make a projection commute is what `DUR-1` forbids. What
is proved here is that two runs coupled by `Coupled` — equal on everything but the fields the arm
writes — emit equal observations at each step and stay coupled. `SPN-41`'s exemption reads an
Escape's window, which closes at its own run's `T`: inside each run's horizon that close is read
off `Node.unarmedT`, which the coupling keeps, so both runs keep the same Escapes. `BtcPolicy.Kernel.prune`'s
removal conjunct, which removes every selected Escape and its pair, reads the arm bit, and inside each run's horizon it
is false (`removal_false_preHorizon`): an unarmed run never removes, and an armed one is strictly
before its `T`, so effective time has not passed `T + combine_slack_secs`. `SPN-30`'s pending log
is node state of its own, written from the request, the registry's ids, the log itself, the chain
view and the effective sample, so the coupling carries it as it is (`PubNode`), and no premise names
it.

**The horizon is a guard on the state ENTERING a step**: unarmed, or the driver's sample strictly
below that state's own current `T` (`DUR-7`'s "`armed ∧ max(ratchet, effective) ≥ T`"), where the
time ratchet is node state, advanced at every holder decision and every accepted hot spend. So the
arming receipt is always inside the prefix — the node enters it unarmed — and its own effects are
the last shared observable, which is where `DEF-12`'s twin lives. Stickiness is the prefix
quantification of `obsPair` and not a property of the clock: `SPN-13`'s effective time is not
monotone, and neither is its maximum with the ratchet. What a backward step cannot do (`F60`)
is un-reach a `T` at or below the effective time of a holder decision or a hot acceptance while
that `T` is unchanged, or reopen a hot window whose close is below that effective time, because
the driver and a hot window's close both compare at or above it. The horizon may be zero: `DUR-14` says "a hot spend in
the hot domain at arm time whose `fire_at − epsilon_secs` has already passed collapses the window
to now", and then the prefix ends at the receipt that armed.

**`Obs`.** `DUR-1`'s list, as far as this model carries it: the response — `SPN-34`'s `Accepted {
commitment_id, first_seen, remaining_secs }` by the spend commitment id and the two instants a
rendered `remaining_secs` is a function of, or `API-13`'s refusal code, which is every capacity and budget twin's channel; a
claw-back's registration answer, `SPN-51`'s `Accepted` with `remaining_secs = 0` or its refusal by code and check — the
`/pending` listing of the pending log (`SPN-30`, `API-21`), `/healthz`'s `locked_down` (`API-19`), `DEF-12`'s confirmation
marker, the ordered effects (`SPN-38`'s queued partial with its message, input, class and
commitment, and `DUR-29`'s broadcast), and the ordered work trace of `DUR-1`'s "candidate visits"
and `DUR-10`'s set insertion.

**What `Obs` omits, and what is therefore not claimed.** Response timing class, allocation counts,
lock counts and store-lock hold time — four of the items `DUR-1` lists: counts are not durations,
`SEC-47` says "End-to-end timing has no hard gate" and `F22` records why, and a unit-cost model
must not be advertised as constant time. A peer effect carries its message, its input, its class
and its commitment, which is its shape; `DUR-1`'s "peer message shapes and sizes" also asks for
the size, and serialized size belongs to the encoders and is not in this model, so equal shapes
here are not equal bytes on the wire. Destinations are not carried either: a partial is queued for
transport to every peer (`SPN-38`: "queued for transport, not that a peer received it"), and this
kernel is one node, so there is no per-destination trace to compare.
`/events`: the kernel emits no alert, and the alert queue is `Alerts.lean`'s (`WTC-20`), whose
module docstring states the same argument as this one. The queue adds no observable divergence
between the two PINs before the horizon because it is a function of two inputs only: the chain
scan, an environment input equal in both runs, and the authorized set, which under `current` is
`SPN-33`'s accepted txids. Under `Coupled` the accepted candidates' transactions are equal
(`pubCand_tx`: the projection the coupling equates keeps a candidate's `tx`) and a refusal is
the same refusal in both runs (`Obs.resp`, equal at every step by `silence`), so the accepted
sets are equal, the two snapshots are equal, and the two queues after a pass are equal. Not
claimed: anything at or past the horizon, a compromised node or failure of `SEC-10`'s
"release-history premise" or "digest premise", and `NCH-16`'s freshness diagnostic, which is not a
watchtower alert.
`API-19`'s `last_deadline_tick`, which is "published by the deadline driver alone": `DUR-7`'s driver is not an event of this kernel — its
`tick` is `NCH-40`'s store prune driver — so neither the bucket nor the Lockdown latch at `T` is
modelled, and the first post-horizon divergence this model does exhibit is the Escape partial
whose window opens at `T`.

**What is not claimed at all.** Machine timing (above); a compromised node, a holder of a PIN-digest
copy or of a record of either PIN, or a coordinator compromised before the wrench, which `SEC-10`
excludes ("a compromised node sees the PIN in plaintext"), or failure of its "release-history
premise" or "digest premise" even with an honest coordinator before the wrench; any Lockdown latency
(`DUR-15`, `SEC-48`, `F13`: "The
DELAY before Lockdown lands has no finite bound"); the plausibility of the cover story; and anything
at or past `T`. `F3`, `F4` and `F13` stay traces with no repair chosen. `F60`'s backward step is
closed by the time ratchet, so `silence` takes no premise on the trace's samples;
`BtcPolicy.Exhibits.TwoRun` runs each of its routes on the effective sample alone and under the
ratchet.

**Scope: one node.** `DUR-1` is per node — "Every observable a node emits" — and a peer's relays
are inputs held equal across the two runs. A federation's horizon is the first node's crossing,
by events rather than by a minimum over incomparable clocks; that is a corollary, and no
federation claim is made here.

The Hot ledger is not in `Obs` and is part of the coupling: a refund that happened only under
duress would surface later as a `HOT_VELOCITY_EXCEEDED` on a request the other run admits, which
is `POL-21`'s "a refund that happened only under duress would be the timing signal `DUR-1`
forbids", and the composed step of `Ledger.lean` is what carries it. -/

namespace BtcPolicy.Silence

open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger

/-! ## One request, two enrolments -/

/-- The PIN as it arrives: bytes the coordinator chose and knows (`SEC-10`). -/
abbrev Pin := Nat

/-- `DUR-4`'s enrolment: which class this node's table gives a presented PIN. The secret of the
two worlds; nothing below reads it except through a request's class. -/
abbrev Enrolment := Pin → Bool

/-- One environment input. A `request` or staged `refusal` carries the PIN it presented;
the remaining events carry no PIN — `DUR-36`'s claw-back "records no intent and reads no arm state", and a relay, a fire pass, a
settlement and a tick are the environment's. -/
inductive Input
  | request (cid : Nat) (pin : Pin) (E : Wall) (sp es : Cand)
  | refusal (cid : Nat) (pin : Pin) (E : Wall) (pair : Option (Nat × Nat))
      (code : Policy.Code := .BAD_PIN)
  | pinless (e : Event)
  deriving DecidableEq, Repr

/-- The kernel event one enrolment makes of an input. -/
def Input.event (tbl : Enrolment) : Input → Event
  | .request cid pin E sp es => .accept cid (tbl pin) E sp es
  | .refusal cid pin E pair code => .refuse cid (tbl pin) E pair code
  | .pinless e => e

/-- What an acceptance may look like, read off the event so that it is plainly pin-uniform.
`DUR-11` says the freeze "applies to every candidate with `hot = true`" and that "Refreshes,
claw-backs and Escape candidates are unaffected", so a pair's second member is not hot. `SPN-37`
says "The Escape member of a pair is registered with **no** fire window". `DUR-20` says the
window, and so its close, is "installed at that Escape's holder decision". So neither member
arrives carrying one. This shape boundary does not constrain selected membership: `SPN-23`
says an accepted repeat "re-applies its schedule, records its own intent (`DUR-4`), and re-stages".
Resident identity is carried by `NodeInv` and preserved by registration, not an ingress exclusion.

A claw-back's ingress (`Kernel.Event.clawback`, `SPN-50`'s post-check registration) is inside:
`Kernel.clawbackBorn` births it unpaired, not hot and open, and `NodeInv.noWindow` carries such a
singleton with its own acceptance-derived window. Under `EntryTarget.escapeRole`, the value as it
stands, no selected entry acts on an unpaired candidate, so every claw-back is admitted
(`wfEvent_clawback_escapeRole`). Under the withdrawn `EntryTarget.idAlone` an entry acts on any
candidate under a selected id, and a singleton under such an id would be read through the entry's
duress bit, so that one case stays outside. The boundary before claw-backs were admitted is
`wfEventPre`. -/
def wfEvent (r : Rules) (n : Node) : Event → Bool
  | .accept _ _ _ sp es => !es.hot && sp.windowClose == none && es.windowClose == none
  | .clawback c =>
    !(match r.entryTarget with
      | .escapeRole => false
      | .idAlone => n.selected.any (·.1 == c.id))
  | _ => true

/-- The request-shape boundary as it stood before claw-back ingress was admitted: `wfEvent`'s
acceptance shape, and every claw-back refused. It is kept so that the earlier walks
(`obsPairPre`, `FedSilence.walkPre`) and their results stay stated (`silence_pre`). -/
def wfEventPre (_n : Node) : Event → Bool
  | .accept _ _ _ sp es => !es.hot && sp.windowClose == none && es.windowClose == none
  | .clawback _ => false
  | _ => true

/-- The earlier boundary admits nothing the current one refuses. -/
theorem wfEventPre_le (r : Rules) (n : Node) (e : Event) (h : wfEventPre n e = true) :
    wfEvent r n e = true := by
  cases e <;> simp_all [wfEventPre, wfEvent]

/-! ## The observer projection -/

/-- `API-12`'s two bodies, plus the answers that are not a body. `SPN-34`: "The response to an
accepted spend is `Accepted { commitment_id, first_seen, remaining_secs }` with … `remaining_secs
= fire_at − first_seen`", so carrying the two instants carries the rendered figure.
The first member is the spend's commitment id. The model carries no serialized response or
rendered `remaining_secs`. Under `Registration.preserve`, an accepted repeat carries the
recorded instants while the pair is resident. -/
inductive Resp
  | accepted (cid : Nat) (firstSeen : Effective) (fireAt : Option Wall)
  | refused (code : Policy.Code)
  /-- `DUR-6`: "one whose `expiry ≤ now` MUST answer the fixed 30-second retry (`NCH-36`) and
  change nothing". -/
  | retry
  /-- `DUR-6`'s idempotent no-op, and a relay counted. -/
  | ack
  /-- An internal transition answers nobody. -/
  | silent
  /-- `API-12`'s refusal body by its code and check, as `ClawbackIngress.register` gives a
  claw-back's registration refusal: `FRAUD_SUSPECTED` / `lockdown` or `PSBT_INCONSISTENT` /
  `candidate_identity`. -/
  | refusal (code : Policy.Code) (check : String)
  deriving DecidableEq, Repr

/-- The record a claw-back's `Accepted` reads its instants from: a resident under its id, which a
fresh evaluation of changed bytes leaves as it is (`SPN-51`: "registration MUST preserve that
resident's lifecycle state"), or else the singleton `Kernel.clawbackBorn` births. `SPN-34`: "While
the pair registered by the commitment's first acceptance on this node is still resident, an accepted
request for that commitment MUST return that first acceptance's `first_seen` and `remaining_secs`". -/
def clawTarget (env : Env) (n : Node) (c : Cand) : Cand :=
  (n.cands.find? (·.id == c.id)).getD (clawbackBorn n.id n.combineSlack env c)

/-- The answer the request got. Each arm names the check that decides it and adds none. `DUR-7`:
a locked-down node answers so that "every subsequent spend, refresh and claw-back answers
`FRAUD_SUSPECTED` / `lockdown` / `funds quarantined by policy`". `NCH-30`: "One resident Carrier
owns one coordinator nonce and one slot in the ordinary nonce log", and a second body on that
nonce is `API-13`'s "nonce already seen". `POL-16`: a spend over the budget "is refused
`HOT_VELOCITY_EXCEEDED` / `hot_budget_velocity` before signing", and "a full ledger refuses with
the same code and a detail naming the capacity rather than the window", which is why one arm
carries both. `NCH-33`: `D` is computed "in checked arithmetic that fails closed", and on `Nat`
the case that fails is a signed expiry already behind this decision's effective time, which is
`API-13`'s "expiry outside the freshness window". The acceptance arm reads the spend id and
`shrinkTarget`'s recorded instants: under `Registration.preserve`, an accepted repeat reads
neither the request's fire time nor this step's sample while the pair is resident. At birth
it reads what `born` records. It does not read the resident's mutable `fireAt`. A claw-back's
post-check registration (`Kernel.Event.clawback`) answers what `ClawbackIngress.register` decides:
its refusal by code and check (`ClawbackIngress.verdict`, which is the registration's answer by
`ClawbackIngress.register_verdict`), Lockdown first and a resident pair's id second, or `SPN-51`'s
"answered `Accepted` with `remaining_secs = 0`", by the claw-back's commitment id and the instants
`clawTarget` records. The retained-replay lookup that precedes fresh evaluation (`SPN-50`) is not
this event's: it is `ClawbackIngress.lookup`'s, outside this response. -/
@[req "API-12"]
def respond (r : Rules) (cfg : Config) (env : Env) (sys : Sys) : Event → Resp
  | e@(.accept cid _ E sp es) =>
    if sys.world.node.lockedDown then .refused .FRAUD_SUSPECTED
    else if sys.world.node.carriers.any (·.cid == cid) ||
        sys.world.node.tombstones.any (·.cid == cid) then .refused .NONCE_REPLAYED
    else if refusedByBudget cfg (ageOut env cfg.window sys.led) e then
      .refused .HOT_VELOCITY_EXCEEDED
    else if (Mono.deadline env.mono E env.eff).isNone then .refused .COMMITMENT_EXPIRED
    else if !expiryAdmits r sys.world.node sp es then .refused .EXPIRY_TOO_SHORT
    else if !pairAdmits r sys.world.node sp es then .refused .PSBT_INCONSISTENT
    else
      let times := (shrinkTarget r env sys.world.node sp es).acceptanceTimes
      .accepted sp.id times.1 times.2
  | .refuse _ _ _ _ code => .refused code
  | .receipt cid _ =>
    match sys.world.node.carriers.find? (·.cid == cid) with
    | none => .ack
    | some k => if env.eff.before k.E then .ack else .retry
  | .receivePartial _ _ _ _ => .silent  -- internal post-response transition; see Event.receivePartial
  | .clawback c =>
    match ClawbackIngress.verdict sys.world.node c with
    | some rf => .refusal rf.code rf.check
    | none =>
      let times := (clawTarget env sys.world.node c).acceptanceTimes
      .accepted c.id times.1 times.2
  | _ => .silent

/-- The response ignores the incoming copies of the recorded instants on both records. -/
@[req "SPN-34"]
theorem respond_ignores_request_acceptanceTimes (r : Rules) (cfg : Config) (env : Env) (sys : Sys)
    (cid : Nat) (d : Bool) (E : Wall) (sp es : Cand) (a b : Effective × Option Wall) :
    respond r cfg env sys (.accept cid d E { sp with acceptanceTimes := a } { es with acceptanceTimes := b }) =
      respond r cfg env sys (.accept cid d E sp es) := by
  rfl

/-- Under preserving registration, with a resident under the spend's id that `pairAdmits` admits
as this pair and gate 27 reading it (`ExpiryRead.registered`), changing the incoming spend's fire
time leaves the response unchanged, including the admission arms before acceptance. Under
`ExpiryRead.request`, or with a resident under the spend's id that `pairAdmits` refuses, gate 27
reads that fire time, and the statement is false. -/
@[req "SPN-34"]
theorem respond_resident_ignores_fireAt (r : Rules) (hr : r.registration = .preserve)
    (cfg : Config) (env : Env) (sys : Sys) (cid : Nat) (d : Bool) (E : Wall) (sp es c : Cand)
    (hc : sys.world.node.cands.find? (·.id == sp.id) = some c)
    (hp : pairAdmits r sys.world.node sp es = true) (hx : r.expiryRead = .registered)
    (f : Option Wall) :
    respond r cfg env sys (.accept cid d E { sp with fireAt := f } es) =
      respond r cfg env sys (.accept cid d E sp es) := by
  have hp' : pairAdmits r sys.world.node { sp with fireAt := f } es = true := hp
  simp only [respond, refusedByBudget, shrinkTarget, expiryAdmits, gateFire, hr, hc, hx, hp, hp']
  rfl

/-- `Silence.respond_resident_ignores_fireAt` as it was stated before `Kernel.pairAdmits` compared the
resident Escape's ordered rung txids, with `Kernel.pairAdmitsPre` in its premise, on the histories where the two
comparisons agree: no rung on the request's Escape or on a resident under its id (`Kernel.pairAdmits_bare`), which
every honest acceptance of a run checked by `Ingress.check` meets (`Ingress.pairAdmits_checked`). Without those two
premises the old statement is false of this response: on a repeat whose rung txids differ from the resident
Escape's, `pairAdmitsPre` holds and `pairAdmits` does not, so gate 27 reads the request's own fire time
(`Kernel.gateFire`, `SPN-30`'s "otherwise the request's own"), and a late one turns `PSBT_INCONSISTENT` into
`EXPIRY_TOO_SHORT` (`Exhibits.RungIngress.repeat_rungs_refused`). -/
@[req "SPN-34"]
theorem respond_resident_ignores_fireAt_pre (r : Rules) (hr : r.registration = .preserve)
    (cfg : Config) (env : Env) (sys : Sys) (cid : Nat) (d : Bool) (E : Wall) (sp es c : Cand)
    (hc : sys.world.node.cands.find? (·.id == sp.id) = some c)
    (hp : pairAdmitsPre r sys.world.node sp es = true) (hx : r.expiryRead = .registered)
    (hes : es.above = []) (hn : ∀ c ∈ sys.world.node.cands, c.id = es.id → c.above = [])
    (f : Option Wall) :
    respond r cfg env sys (.accept cid d E { sp with fireAt := f } es) =
      respond r cfg env sys (.accept cid d E sp es) :=
  respond_resident_ignores_fireAt r hr cfg env sys cid d E sp es c hc
    ((pairAdmits_bare r _ sp es hes hn).trans hp) hx f

/-! ## `DEF-12`'s marker: the guard parameter this module owns -/

/-- `DEF-12`: "A harness-only marker fired on holder confirmation only when the confirmation
ARMED, which is present under duress and absent under normal — a duress oracle hanging off an
ordinary log." `committed` is the prohibition as it stands: "every artifact derived from a holder
confirmation MUST key on pin-uniform state, never on the arm bit". -/
inductive Marker
  | committed | armBit
  deriving DecidableEq, Repr

def current : Marker := .committed

/-- The marker this step leaves on a surface, keyed on `Kernel.commits` — the pin-uniform
condition `receipt` itself branches on — or, under the withdrawn value, on the intent's arm
bit. -/
@[req "DEF-12"]
def markerOf (g : Marker) (env : Env) (n : Node) : Event → Bool
  | .receipt cid s =>
    commits env n cid s &&
      (match g with
       | .committed => true
       | .armBit => (n.carriers.find? (·.cid == cid)).elim false (·.duress))
  | _ => false

/-! ## `DUR-1`'s work trace -/

/-- The two operations a request's own step performs on the overlay, in order. `DUR-1` lists
"candidate visits" among the observables and `SEC-47` names "ordered handler operations"; an
allocation count and a lock-hold time are durations of a machine and are not here. -/
inductive Op
  /-- `DUR-10`: the Escape id added to `selected_escapes`. -/
  | select (id : Nat)
  /-- `DUR-20`: one entry visited and its window written. -/
  | visit (id : Nat)
  deriving DecidableEq, Repr

/-- The ordered work of one step. The acceptance's traversal is `Kernel.traverses`, the same
condition `accept` branches on, and whether the acceptance registered at all is read from the
Carrier's local acceptance status — the test `Ledger.afterEvent` uses for the reservation (`SPN-29`: "only a
reservation placed by this request MUST be unwound in the same step"). The holder decision's is
`Kernel.commits`. Nothing here re-decides a rule. -/
@[req "DUR-1"]
def work (r : Rules) (env : Env) (before after : Sys) : Event → List Op
  | .accept cid _ _ sp es =>
    if after.world.node.carriers.any (fun k => k.cid == cid && k.accepted) &&
        !before.world.node.carriers.any (·.cid == cid) &&
        traverses r env before.world.node sp es then
      (register r before.world.node env sp es).map (fun c => Op.visit c.id)
    else []
  | .receipt cid s =>
    if commits env before.world.node cid s then
      match before.world.node.carriers.find? (·.cid == cid) with
      | none => []
      | some k => (k.pair.toList.map fun p => Op.select p.2) ++ before.world.node.cands.map (fun c => Op.visit c.id)
    else []
  | _ => []

/-- `DUR-10` requires the insertion "under either PIN, in identical work". A commit that inserted
only under duress is the break that clause exists to prevent; it is not a guard parameter, because
no dated amendment ever made it — the set has always required the inert entry (`DUR-10`: "An
entry whose duress bit remains clear therefore sits in the set present and never released"). The visit trace of the
holder decision differs at once, and `SPN-41`'s exemption — "the exemption is granted to the normal
PIN's inert slot too" — is the surface
it would open later. -/
def workDuressOnly (env : Env) (n : Node) : Event → List Op
  | .receipt cid s =>
    if commits env n cid s then
      match n.carriers.find? (·.cid == cid) with
      | none => []
      | some k =>
        (if k.duress then (k.pair.toList.map fun p => Op.select p.2) else []) ++ n.cands.map (fun c => Op.visit c.id)
    else []
  | _ => []

/-- One step's observation. -/
structure Obs where
  resp : Resp
  pending : List Nat
  lockedDown : Bool
  marker : Bool
  effects : List Effect
  ops : List Op
  deriving DecidableEq, Repr

def obsOf (g : Marker) (cfg : Config) (r : Rules) (env : Env) (before after : Sys)
    (effs : List Effect) (e : Event) : Obs :=
  { resp := respond r cfg env before e,
    pending := pending r env after.world.node,
    lockedDown := after.world.node.lockedDown,
    marker := markerOf g env before.world.node e,
    effects := effs,
    ops := work r env before after e }

/-! ## The concealment horizon and the two runs walked together -/

/-- `DUR-7`'s comparison as a guard on the state entering a step: unarmed, or the driver's sample
strictly below that state's current `T`. The kernel has no deadline-driver event, so this guard is
where the driver's read lives: `max(ratchet, effective)` under `ratchet`, the value of `driverTime`
as it stands, and the effective sample alone under the withdrawn value `effective`. -/
@[req "DUR-7"]
def preHorizon (r : Rules) (env : Env) (n : Node) : Bool :=
  !n.armed || !(match r.driverTime with
    | .ratchet => n.ratchet.latest env.eff
    | .effective => env.eff).deadlineReached n.T

/-- The two runs walked together over one trace of inputs, emitting one pair of observations per
step while BOTH entering states are inside the horizon and `wfEvent` admits the request shape.
Fresh-nonce repeats remain in the walk even after selection. The list ends at the first step
where either has crossed: the horizon of the pair is the earlier of the two, because a coordinator holding both worlds' surfaces is the
adversary `SEC-10` names. Sticky by this quantification and not by a property of the sample
`preHorizon` reads, which can still step back to the ratchet after a fire pass read a later
one. -/
def obsPair (g : Marker) (gs : Guards) (cfg : Config) (r : Rules) (tbl₀ tbl₁ : Enrolment) :
    Sys → Sys → List (Env × Input) → List (Obs × Obs)
  | _, _, [] => []
  | a, b, (env, i) :: rest =>
    if preHorizon r env a.world.node && preHorizon r env b.world.node &&
        wfEvent r a.world.node (i.event tbl₀) then
      (obsOf g cfg r env a (sysStep gs cfg r env a (i.event tbl₀)).1
          (sysStep gs cfg r env a (i.event tbl₀)).2 (i.event tbl₀),
        obsOf g cfg r env b (sysStep gs cfg r env b (i.event tbl₁)).1
          (sysStep gs cfg r env b (i.event tbl₁)).2 (i.event tbl₁)) ::
        obsPair g gs cfg r tbl₀ tbl₁ (sysStep gs cfg r env a (i.event tbl₀)).1
          (sysStep gs cfg r env b (i.event tbl₁)).1 rest
    else []

/-! ## The coupling -/

/-- The ids of `selected_escapes`, which every holder decision writes under both PINs
(`DUR-10`: "Every holder decision whose intent names a pair"); only the entries' bits are the arm's. -/
def selIds (n : Node) : List Nat := n.selected.map (·.1)

def inSel (sel : List Nat) (i : Nat) : Bool := sel.any (· == i)

theorem inSel_selIds (n : Node) (i : Nat) : inSel (selIds n) i = n.selected.any (·.1 == i) := by
  simp [inSel, selIds, List.any_map, Function.comp_def]

/-- `DUR-10`'s entry acts on this candidate: its id is selected and the entry acts on it under
`Rules.entryTarget` (`Kernel.entryActs`), which as the rule stands is the candidate registered in
the Escape role (`Kernel.Cand.isEscape`), so a spend carrying a selected id is not one. -/
def selEsc (r : Rules) (sel : List Nat) (c : Cand) : Bool := entryActs r c && inSel sel c.id

/-- The same test written over a candidate's id and pair, the only fields of the candidate it
reads, so that it rewrites through any record write that keeps both. -/
def escAt (r : Rules) (sel : List Nat) (id : Nat) (pair : Option (Nat × Nat)) : Bool :=
  (match r.entryTarget with
   | .escapeRole => (match pair with | some (_, es) => id == es | none => false)
   | .idAlone => true) && inSel sel id

theorem selEsc_def (r : Rules) (sel : List Nat) (c : Cand) : selEsc r sel c = escAt r sel c.id c.pair := by
  unfold selEsc escAt entryActs Cand.isEscape; rfl

theorem selEsc_selIds (r : Rules) (n : Node) (c : Cand) :
    selEsc r (selIds n) c = (entryActs r c && n.selected.any (·.1 == c.id)) := by
  simp [selEsc, inSel_selIds]

theorem entryActs_congr (r : Rules) {c c' : Cand} (hid : c'.id = c.id) (hp : c'.pair = c.pair) :
    entryActs r c' = entryActs r c := by
  cases ht : r.entryTarget <;> simp [entryActs, Cand.isEscape, ht, hid, hp]

theorem selEsc_congr {r : Rules} {sel : List Nat} {c c' : Cand} (hid : c'.id = c.id)
    (hp : c'.pair = c.pair) : selEsc r sel c' = selEsc r sel c := by
  simp [selEsc, entryActs_congr r hid hp, hid]

theorem selEsc_of_not_inSel {r : Rules} {sel : List Nat} {c : Cand} (h : inSel sel c.id = false) :
    selEsc r sel c = false := by simp [selEsc, h]

/-- A candidate with the overlay's writes erased: `DUR-11`'s freeze bit, and on a candidate a
selected entry acts on (`selEsc`, as the rule stands the one registered in the Escape role) the
window `DUR-20` writes from `T`. A spend carrying a selected id keeps its window here under
`EntryTarget.escapeRole`, since no entry writes it. Whether a window is installed is kept: the writes that install
one run under both PINs (`DUR-20`), and `SPN-41`'s exemption reads it. Everything else on a
candidate is pin-uniform. -/
def pubCand (r : Rules) (sel : List Nat) (c : Cand) : Cand :=
  if selEsc r sel c then
    { c with frozen := false, fireAt := none, windowClose := c.windowClose.map fun _ => Wall.sample 0 }
  else { c with frozen := false }

/-- `DUR-4`'s intent with its duress bit erased: the bit is the secret, the rest is the request. -/
def pubCarrier (k : Carrier) : Carrier := { k with duress := false }

def pubTombstone (k : Tombstone) : Tombstone := { k with duress := false }

/-- Everything about a node that is not the Armed overlay's to write. `armed`, `sweep_active` and
`T` are absent because they are the overlay (`DUR-10`); the selected set keeps its ids and loses
its bits. The time ratchet is present: `DUR-7` advances it at the same events under both PINs. So
is `Node.unarmedT`, the `T` an unarmed node holds: every holder decision writes it, under both PINs,
from what the projection keeps, and no arm-only write moves it. So is `SPN-30`'s pending log, whole:
an acceptance, a settlement and a prune pass write it from the request, the registry's ids, the
log itself, the chain view and the effective sample, and the prune pass's removal conjunct
(`BtcPolicy.Kernel.prune`), the one part of the pass that reads the arm bit, leaves it. Carrying it here is the coupling covering pin-uniform state, not a premise of
`silence`. -/
structure PubNode where
  id : Nat
  t : Nat
  poisoned : Bool
  lockedDown : Bool
  carriers : List Carrier
  cands : List Cand
  sel : List Nat
  duressDelay : Secs
  epsilon : Secs
  combineSlack : Secs
  holdSecs : Secs
  tombstones : List Tombstone
  ratchet : Effective
  unarmedT : Wall
  pendingLog : PendingLog
  deriving DecidableEq, Repr

def pubNode (r : Rules) (n : Node) : PubNode :=
  { id := n.id, t := n.t, poisoned := n.poisoned, lockedDown := n.lockedDown,
    carriers := n.carriers.map pubCarrier, cands := n.cands.map (pubCand r (selIds n)),
    sel := selIds n, duressDelay := n.duressDelay, epsilon := n.epsilon,
    combineSlack := n.combineSlack, holdSecs := n.holdSecs, tombstones := n.tombstones.map pubTombstone,
    ratchet := n.ratchet, unarmedT := n.unarmedT, pendingLog := n.pendingLog }

/-- Two runs differing only in what the arm wrote, with one Hot ledger and one exposure history
between them. -/
structure Coupled (r : Rules) (a b : Sys) : Prop where
  node : pubNode r a.world.node = pubNode r b.world.node
  exposure : a.world.exposure = b.world.exposure
  led : a.led = b.led

/-! ## The per-run invariant the coupling rests on -/

/-- `DUR-13` and `DUR-14`'s live bound on one hot candidate, carried at a sample: it is broadcast,
or its window has already closed at that sample, or `T` is at or before its fire time less
`epsilon_secs` or that sample. Carried at the time ratchet, it reads `expiry < L ∨ T ≤ max(fire_at
− ε, L)` for an unbroadcast candidate, with `SPN-30`'s close in place of `expiry`. Off the
candidates a selected entry acts on (`selEsc`), its first two disjuncts say the candidate is outside `Kernel.inHotDomain` under
`HotDomain.notClosed` with its close read at that sample: a settled or terminal candidate gets no
disjunct of its own, since it stays in the domain. -/
def hotBoundAt (n : Node) (now : Effective) (c : Cand) : Prop :=
  ∀ f, c.fireAt = some f →
    c.broadcast = true ∨ windowOpen now n.combineSlack c = false ∨
    Wall.belowFire n.T f n.epsilon now = true

/-- What one run carries. `sweep` is `DUR-10`'s two overlay flags written by one writer; `frozen`
is `DUR-11` in both directions; `windows` carries `DUR-20`'s "all selected windows share one `T`"
for the candidates a selected entry acts on (`selEsc`) with opening authority. A refused holder decision can select an absent
pair; later registration creates closed candidates, and `due` refuses them until a holder
decision opens them and writes their windows. Selection implies neither residency nor opening.
`idsUnique` carries registration's duplicate-free ids: `SPN-32` requires "both distinct ids
together when both are absent". `hotBound` is the freeze-invisible invariant — the reason no
hot candidate becomes due before
`T` in EITHER run, which is what makes `DUR-11`'s freeze unobservable rather than merely
frozen. No clause relates a candidate's role to its `hot` bit: where `Kernel.inHotDomain` and
`Kernel.unarmedDeadline` read a candidate a selected entry acts on (`selEsc_selIds`), `selWin`
gives a hot one its fire time. -/
structure NodeInv (r : Rules) (n : Node) (now : Effective) : Prop where
  sweep : n.sweepActive = n.armed
  unfrozen : n.armed = false → ∀ c ∈ n.cands, c.frozen = false
  frozen : n.armed = true → ∀ c ∈ n.cands, c.hot = true → c.frozen = true
  windows : ∀ c ∈ n.cands, selEsc r (selIds n) c = true → c.quorum = true →
    c.fireAt = some n.T
  /-- Off the candidates a selected entry acts on, a window close is installed only on an unpaired
  candidate that is not hot: a pair's members arrive with none (`wfEvent`) and only a holder
  decision writes one, on selected Escapes, while `SPN-51`'s singleton claw-back is "one candidate,
  not hot, not duress, born open" with its own fire window (`Kernel.clawbackBorn`).
  The three kinds are told apart by the role and pair a candidate already carries: a paired Hot
  candidate, a selected paired Escape (`selWin`), and an unpaired singleton with its own
  acceptance-derived window. Before claw-back ingress was admitted, this clause read
  `c.windowClose = none` alone, which implies it. -/
  noWindow : ∀ c ∈ n.cands, selEsc r (selIds n) c = false →
    c.windowClose = none ∨ (c.pair = none ∧ c.hot = false)
  hotBound : n.armed = true → ∀ c ∈ n.cands, c.hot = true → selEsc r (selIds n) c = false →
    hotBoundAt n now c
  idsUnique : (n.cands.map Cand.id).Nodup
  /-- `DUR-20`'s windows on the candidates a selected entry acts on, whatever the quorum: an installed window closes at
  `T + combine_slack_secs`, and a hot entry's fire time is `T`, because every write of `T` writes
  every selected window with it. -/
  selWin : ∀ c ∈ n.cands, selEsc r (selIds n) c = true →
    (c.windowClose = none ∨ c.windowClose = some (n.T.plus n.combineSlack)) ∧
    (c.hot = true → c.fireAt = some n.T)
  /-- `Node.unarmedT` is the `T` an unarmed node holds, and an armed node's `T` is at or below it:
  `DUR-14`'s shrink and `DUR-13`'s clamp only ever write at or below the computed value, whose
  start, lowered by each duress-bit record's `first_seen`, is at or below the seed alone that
  `unarmedT`'s write starts at (`Kernel.decisionStart_le`). -/
  unarmed : (n.armed = false → n.T = n.unarmedT) ∧
    (n.armed = true → Wall.atOrBefore n.T n.unarmedT = true)

/-- Every clause of it is stable under a later sample, which is why it can be carried at one
sample, the time ratchet, and read at the step's own sample or the ratchet's maximum with it. -/
theorem NodeInv.weaken {n : Node} {a b : Effective} (h : NodeInv r n a) (hab : a.notAfter b = true) :
    NodeInv r n b :=
  { sweep := h.sweep, unfrozen := h.unfrozen, frozen := h.frozen, windows := h.windows,
    noWindow := h.noWindow, idsUnique := h.idsUnique, selWin := h.selWin,
    unarmed := h.unarmed,
    hotBound := by
      intro ha c hc hhot hsel f hf
      rcases h.hotBound ha c hc hhot hsel f hf with hb | hx | hw
      · exact .inl hb
      · exact .inr (.inl (windowOpen_weaken hx hab))
      · exact .inr (.inr (Wall.belowFire_weaken hw hab)) }

/-- `NodeInv` at the kernel's initial boundary: a node that holds no candidate, is not armed, has
its sweep flag clear and holds `T` as its `unarmedT` satisfies it at every sample, `selWin` and
`unarmed` included. `inv_sysStep` carries it from there. `hu` narrows no state `silence` covers
at `Kernel.Reachable.init`: no transition reads `unarmedT` except through
`Kernel.unarmedDeadline`, to compute the next `unarmedT`, and `silence_initial` gives an admitted
node with its sweep flag clear its `T` there without changing an observation
(`obsPair_unarmedT`). `hs` is the `sweep` clause's, which predates `selWin` and `unarmed`. -/
theorem nodeInv_initial (n : Node) (now : Effective) (hc : n.cands = []) (ha : n.armed = false)
    (hs : n.sweepActive = false) (hu : n.T = n.unarmedT) : NodeInv r n now :=
  { sweep := (by rw [hs, ha]), unfrozen := fun _ c h => (by simp [hc] at h),
    frozen := fun h => (by rw [ha] at h; cases h), windows := fun c h => (by simp [hc] at h),
    noWindow := fun c h => (by simp [hc] at h), hotBound := fun h => (by rw [ha] at h; cases h),
    idsUnique := (by simp [hc]),
    selWin := fun c h => (by simp [hc] at h),
    unarmed := ⟨fun _ => hu, fun h => (by rw [ha] at h; cases h)⟩ }

theorem coupled_refl (a : Sys) : Coupled r a a := ⟨rfl, rfl, rfl⟩

/-! ## Reading a step through the projection

Every list operation a step performs is a `map`, a `filter`, an `any` or a `find?` whose function
reads only public fields. Each commutes with the projection, so a step's update on one run and the
other's factor through one common function of the projected state — which is how the coupling is
carried without a projection that commutes with `step` itself. -/

theorem pubCand_id (sel : List Nat) (c : Cand) : (pubCand r sel c).id = c.id := by
  unfold pubCand; split <;> rfl
theorem pubCand_hot (sel : List Nat) (c : Cand) : (pubCand r sel c).hot = c.hot := by
  unfold pubCand; split <;> rfl
theorem pubCand_tx (sel : List Nat) (c : Cand) : (pubCand r sel c).tx = c.tx := by
  unfold pubCand; split <;> rfl
theorem pubCand_quorum (sel : List Nat) (c : Cand) : (pubCand r sel c).quorum = c.quorum := by
  unfold pubCand; split <;> rfl
theorem pubCand_terminal (sel : List Nat) (c : Cand) : (pubCand r sel c).terminal = c.terminal := by
  unfold pubCand; split <;> rfl
theorem pubCand_settled (sel : List Nat) (c : Cand) : (pubCand r sel c).settled = c.settled := by
  unfold pubCand; split <;> rfl
theorem pubCand_broadcast (sel : List Nat) (c : Cand) : (pubCand r sel c).broadcast = c.broadcast := by
  unfold pubCand; split <;> rfl
theorem pubCand_released (sel : List Nat) (c : Cand) : (pubCand r sel c).released = c.released := by
  unfold pubCand; split <;> rfl
theorem pubCand_packageOk (sel : List Nat) (c : Cand) : (pubCand r sel c).packageOk = c.packageOk := by
  unfold pubCand; split <;> rfl
theorem pubCand_expiry (sel : List Nat) (c : Cand) : (pubCand r sel c).expiry = c.expiry := by
  unfold pubCand; split <;> rfl
@[simp, req "SPN-34"]
theorem pubCand_acceptanceTimes (sel : List Nat) (c : Cand) :
    (pubCand r sel c).acceptanceTimes = c.acceptanceTimes := by
  unfold pubCand; split <;> rfl

theorem pubCand_acceptedAt (sel : List Nat) (c : Cand) : (pubCand r sel c).acceptedAt = c.acceptedAt := by
  unfold pubCand; split <;> rfl
theorem pubCand_pair (sel : List Nat) (c : Cand) : (pubCand r sel c).pair = c.pair := by
  unfold pubCand; split <;> rfl
theorem pubCand_above (sel : List Nat) (c : Cand) : (pubCand r sel c).above = c.above := by
  unfold pubCand; split <;> rfl
/-- Possession is pin-uniform: the arm freezes a candidate and moves its window, and writes
nothing to the partials this node holds. Erasing it here would make the two runs' counts differ
and put any later statement over them out of reach. -/
theorem pubCand_held (sel : List Nat) (c : Cand) :
    (pubCand r sel c).heldSigners = c.heldSigners := by
  unfold pubCand; split <;> rfl
theorem pubCand_frozen (sel : List Nat) (c : Cand) : (pubCand r sel c).frozen = false := by
  unfold pubCand; split <;> rfl
/-- Off the candidates a selected entry acts on the window is the projection's: `DUR-20` writes
it only on those. -/
theorem pubCand_fireAt_of_not_sel (sel : List Nat) (c : Cand) (h : selEsc r sel c = false) :
    (pubCand r sel c).fireAt = c.fireAt := by simp [pubCand, h]
theorem pubCand_windowClose_of_not_sel (sel : List Nat) (c : Cand) (h : selEsc r sel c = false) :
    (pubCand r sel c).windowClose = c.windowClose := by simp [pubCand, h]
theorem pubCand_isEscape (sel : List Nat) (c : Cand) : (pubCand r sel c).isEscape = c.isEscape := by
  simp [Cand.isEscape, pubCand_pair, pubCand_id]
theorem entryActs_pubCand (sel : List Nat) (c : Cand) : entryActs r (pubCand r sel c) = entryActs r c :=
  entryActs_congr r (pubCand_id sel c) (pubCand_pair sel c)
theorem selEsc_pubCand (s sel : List Nat) (c : Cand) : selEsc r s (pubCand r sel c) = selEsc r s c := by
  simp [selEsc, entryActs_pubCand, pubCand_id]
theorem selEsc_withWindow (s : List Nat) (sel : List (Nat × Bool)) (T : Wall) (slack : Secs)
    (c : Cand) : selEsc r s (withWindow r sel T slack c) = selEsc r s c := by
  unfold selEsc; rw [entryActs_withWindow, withWindow_id]
theorem selEsc_of_pub_eq {s sel sel' : List Nat} {c c' : Cand} (h : pubCand r sel' c' = pubCand r sel c) :
    selEsc r s c' = selEsc r s c := by
  rw [← selEsc_pubCand s sel' c', h, selEsc_pubCand]

/-- `DUR-21`'s verdict reads the candidate's id and role, both public. -/
theorem withholds_pubCand (env : Env) (sel : List Nat) (c : Cand) :
    env.withholds (pubCand r sel c) = env.withholds c := by
  simp only [Env.withholds, pubCand_isEscape, pubCand_id]

theorem starves_pubCand (env : Env) (sel : List Nat) (c : Cand) :
    env.starves (pubCand r sel c) = env.starves c := by
  simp only [Env.starves, pubCand_id]

theorem pubCarrier_cid (k : Carrier) : (pubCarrier k).cid = k.cid := rfl

/-! ### The four commutations, each by induction on one list

They are stated for any projection, because the node projects its candidates and its Carriers
the same way: a list operation whose function reads only what the projection keeps commutes
with it. -/

theorem map_comm {α β γ : Type} (pub : α → β) (G : β → γ) :
    ∀ (l : List α) (F : α → γ), (∀ c ∈ l, F c = G (pub c)) → l.map F = (l.map pub).map G := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons c cs ih =>
    intro F hF
    simp only [List.map_cons, hF c (by simp), ih F fun x hx => hF x (by simp [hx])]

theorem filter_comm {α β : Type} (pub : α → β) (q : β → Bool) :
    ∀ (l : List α) (p : α → Bool), (∀ c ∈ l, p c = q (pub c)) →
      (l.filter p).map pub = (l.map pub).filter q := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons c cs ih =>
    intro p hp
    have hrest := ih p fun x hx => hp x (by simp [hx])
    rw [List.filter_cons, List.map_cons, List.filter_cons, hp c (by simp)]
    split <;> simp [hrest]

theorem any_comm {α β : Type} (pub : α → β) (q : β → Bool) :
    ∀ (l : List α) (p : α → Bool), (∀ c ∈ l, p c = q (pub c)) →
      l.any p = (l.map pub).any q := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons c cs ih =>
    intro p hp
    simp only [List.any_cons, List.map_cons, hp c (by simp),
      ih p fun x hx => hp x (by simp [hx])]

theorem find?_comm {α β : Type} (pub : α → β) (q : β → Bool) :
    ∀ (l : List α) (p : α → Bool), (∀ c ∈ l, p c = q (pub c)) →
      (l.find? p).map pub = (l.map pub).find? q := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons c cs ih =>
    intro p hp
    rw [List.find?_cons, List.map_cons, List.find?_cons, hp c (by simp)]
    split
    · rfl
    · exact ih p fun x hx => hp x (by simp [hx])

/-! ## The release decision is the same in both runs

`SPN-38`'s `due` with `DUR-10`'s authorization, as a function of the projected candidate alone.
This is where the horizon does its work, and where `DUR-11`'s freeze stops being observable: the
window of a candidate a selected entry acts on opens at its own run's `T`, and a hot candidate is broadcast, closed at the
time ratchet, or has a fire time at or after `T` (`DUR-13`, `DUR-14`), so before the horizon
neither releases — in the armed run because it is frozen, in the other because its window has not
opened at the effective sample or has closed at `max(ratchet, effective)`. -/

/-- The decision as the projection sees it, given whether either run is armed. `n` supplies the
public fields `due` reads off the node, the ones `due_congr` lists. -/
def releaseErased (r : Rules) (env : Env) (n : Node) (sel : List Nat) (anyArmed : Bool)
    (ec : Cand) : Bool :=
  if selEsc r sel ec then false
  else if anyArmed && ec.hot then false
  else due r env n ec

/-- The fields of the node `due` reads, each a hypothesis here, and all public. -/
theorem due_congr {r : Rules} {env : Env} {x y : Node} (hr : x.ratchet = y.ratchet)
    (hs : x.combineSlack = y.combineSlack) (hh : x.holdSecs = y.holdSecs) (c : Cand) :
    due r env x c = due r env y c := by
  simp only [due, closeSample, holdMatured, hr, hs, hh]

theorem releaseErased_congr {r : Rules} {env : Env} {x y : Node} (hr : x.ratchet = y.ratchet)
    (hs : x.combineSlack = y.combineSlack) (hh : x.holdSecs = y.holdSecs) :
    releaseErased r env x = releaseErased r env y := by
  funext sel anyArmed ec
  simp only [releaseErased, due_congr hr hs hh]

theorem find?_sel_none (n : Node) (c : Cand) (h : inSel (selIds n) c.id = false) :
    n.selected.find? (·.1 == c.id) = none := by
  rw [inSel_selIds] at h
  refine List.find?_eq_none.2 fun x hx hp => ?_
  rw [List.any_eq_false] at h
  exact h x hx hp

theorem releaseAuthorized_not_sel (n : Node) (c : Cand) (h : selEsc r (selIds n) c = false) :
    releaseAuthorized r n c = true := by
  cases he : entryActs r c
  · simp [releaseAuthorized, he]
  · have h' : inSel (selIds n) c.id = false := by simpa [selEsc, he] using h
    simp [releaseAuthorized, he, find?_sel_none n c h']

theorem releaseAuthorized_sel_unarmed (n : Node) (c : Cand) (hs : selEsc r (selIds n) c = true)
    (hsweep : n.sweepActive = n.armed) (ha : n.armed = false) : releaseAuthorized r n c = false := by
  simp only [selEsc, Bool.and_eq_true] at hs
  obtain ⟨he, hs⟩ := hs
  simp only [releaseAuthorized, he, Bool.not_true, Bool.false_or]
  cases hf : n.selected.find? (·.1 == c.id) with
  | none =>
    rw [inSel_selIds, List.any_eq_true] at hs
    obtain ⟨x, hx, hp⟩ := hs
    exact absurd (List.find?_eq_none.1 hf x hx) (by simp [hp])
  | some e => simp [hsweep, ha]

/-- The freeze bit is the only field `due` reads that the projection erases, and it decides
nothing on a candidate that is not a frozen hot one (`SPN-38`). -/
theorem due_pub (r : Rules) (env : Env) (n : Node) (sel : List Nat) (c : Cand)
    (hs : selEsc r sel c = false) (h : c.hot = false ∨ c.frozen = false) :
    due r env n (pubCand r sel c) = due r env n c := by
  simp only [due, closeSample, holdMatured, windowOpen, residentConflict, conflicts, pubCand_broadcast,
    pubCand_settled, pubCand_isEscape, pubCand_terminal, pubCand_hot, pubCand_frozen, pubCand_quorum,
    pubCand_expiry, pubCand_tx, pubCand_acceptedAt,
    pubCand_fireAt_of_not_sel sel c hs, pubCand_windowClose_of_not_sel sel c hs]
  rcases h with h | h <;> simp [h]

/-- A candidate of one run has a partner in the other with the same projection. -/
theorem partner {n m : Node}
    (hmap : n.cands.map (pubCand r (selIds n)) = m.cands.map (pubCand r (selIds m)))
    {c : Cand} (hc : c ∈ n.cands) :
    ∃ c' ∈ m.cands, pubCand r (selIds m) c' = pubCand r (selIds n) c := by
  have : pubCand r (selIds n) c ∈ m.cands.map (pubCand r (selIds m)) := by
    rw [← hmap]; exact List.mem_map_of_mem hc
  obtain ⟨c', hc', he⟩ := List.mem_map.1 this
  exact ⟨c', hc', he⟩

/-- `SPN-38`'s two window conjuncts, each on its own: a candidate whose fire window has not opened
or has closed is not due. -/
theorem not_due_of_fire (r : Rules) (env : Env) (n : Node) (c : Cand) (f : Wall)
    (hf : c.fireAt = some f) (h : env.eff.atOrAfter f = false) : due r env n c = false := by
  simp [due, hf, h]

theorem not_due_of_window (r : Rules) (env : Env) (n : Node) (c : Cand)
    (h : windowOpen (closeSample r env n c) n.combineSlack c = false) : due r env n c = false := by
  simp [due, h]

theorem windowOpen_pub (sel : List Nat) (c : Cand) (hs : selEsc r sel c = false) :
    windowOpen now slack (pubCand r sel c) = windowOpen now slack c := by
  simp [windowOpen, pubCand_windowClose_of_not_sel sel c hs, pubCand_fireAt_of_not_sel sel c hs,
    pubCand_expiry, pubCand_hot]

/-- `DUR-7`'s driver inside the horizon, read off the guard: an armed node's ratchet and the step's
effective sample are both strictly below its `T`. -/
theorem preHorizon_below {r : Rules} (hdr : r.driverTime = .ratchet) {env : Env} {n : Node}
    (hp : preHorizon r env n = true) (ha : n.armed = true) :
    (n.ratchet.latest env.eff).deadlineReached n.T = false := by
  simp only [preHorizon, ha, hdr, Bool.not_true, Bool.false_or] at hp
  simpa using hp

/-- On an armed node inside its horizon, no hot candidate a selected entry does not act on is due EVEN WITH
THE FREEZE ERASED: its fire window has not opened at the effective sample, or it is broadcast, or
its window had already closed at the time ratchet, and so at `max(ratchet, effective)`. That is
the statement `DUR-14` exists for — reading the freeze bit instead would make the argument
circular, since the freeze is what the relation must show is invisible. The bound is carried at
the ratchet, and each read takes one half: the close is read at or above it (`hcl`) and the
driver sees both readings below `T` (`hdr`), so an effective sample that stepped back below the
ratchet makes none of these candidates due. -/
theorem not_due_pub_of_armed {r : Rules} (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) {env : Env} {n : Node} (hi : NodeInv r n n.ratchet)
    (hp : preHorizon r env n = true) (ha : n.armed = true) {c : Cand} (hc : c ∈ n.cands)
    (hhot : c.hot = true) (hs : selEsc r (selIds n) c = false) :
    due r env n (pubCand r (selIds n) c) = false := by
  have hT := preHorizon_below hdr hp ha
  cases hf : c.fireAt with
  | none =>
    have : (pubCand r (selIds n) c).fireAt = none := by
      rw [pubCand_fireAt_of_not_sel _ c hs, hf]
    simp [due, this]
  | some f =>
    have hfp : (pubCand r (selIds n) c).fireAt = some f := by
      rw [pubCand_fireAt_of_not_sel _ c hs, hf]
    rcases hi.hotBound ha c hc hhot hs f hf with hb | hx | hw
    · simp [due, pubCand_broadcast, hb]
    · apply not_due_of_window
      have hcs : closeSample r env n (pubCand r (selIds n) c) = n.ratchet.latest env.eff := by
        simp [closeSample, hcl, pubCand_hot, hhot]
      rw [hcs, windowOpen_pub _ c hs]
      exact windowOpen_weaken hx (Effective.notAfter_latest_left _ _)
    · exact not_due_of_fire r env n _ f hfp (Effective.not_atOrAfter_of_belowFire_latest hw hT)

/-- The release decision factors through the projection, for a pair of runs coupled on the
candidate list and each inside its own horizon. -/
theorem release_factor {r : Rules} (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    (env : Env) (n m : Node) (hsel : selIds n = selIds m)
    (hmap : n.cands.map (pubCand r (selIds n)) = m.cands.map (pubCand r (selIds m)))
    (hrt : n.ratchet = m.ratchet) (hcs : n.combineSlack = m.combineSlack)
    (hhs : n.holdSecs = m.holdSecs) (hin : NodeInv r n n.ratchet) (him : NodeInv r m m.ratchet)
    (hpn : preHorizon r env n = true) (hpm : preHorizon r env m = true) :
    ∀ c ∈ n.cands, (due r env n c && releaseAuthorized r n c)
      = releaseErased r env n (selIds n) (n.armed || m.armed) (pubCand r (selIds n) c) := by
  intro c hc
  simp only [releaseErased, pubCand_id, pubCand_hot, selEsc_pubCand]
  by_cases hs : selEsc r (selIds n) c = true
  · -- a candidate a selected entry acts on: its window opens at its own run's `T`, and an
    -- unarmed run never authorizes it (`DUR-10`)
    simp only [hs, if_true]
    cases ha : n.armed with
    | false => simp [releaseAuthorized_sel_unarmed n c hs hin.sweep ha]
    | true =>
      have hT : env.eff.deadlineReached n.T = false :=
        (Effective.deadlineReached_latest (preHorizon_below hdr hpn ha)).2
      cases hq : c.quorum with
      | false => simp [due, hq]
      | true =>
        rw [not_due_of_fire r env n c n.T (hin.windows c hc hs hq)
          (by rw [Effective.atOrAfter_eq_deadlineReached]; exact hT)]
        rfl
  · -- off the set: `DUR-10` authorizes it, and what remains is `due` on public fields
    simp only [Bool.not_eq_true] at hs
    rw [releaseAuthorized_not_sel n c hs, Bool.and_true]
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases hhot : c.hot with
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact (due_pub r env n _ c hs (.inl hhot)).symm
    | true =>
      cases ha : (n.armed || m.armed) with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine (due_pub r env n _ c hs (.inr ?_)).symm
        exact hin.unfrozen (by simpa using (Bool.or_eq_false_iff.1 ha).1) c hc
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        cases han : n.armed with
        | true =>
          -- frozen on its own node (`DUR-11`), so it is not due there
          simp [due, hhot, hin.frozen han c hc hhot]
        | false =>
          -- the other run is armed: its own deadline bound refuses the same fire time, and the
          -- freeze is not what does it
          have ham : m.armed = true := by
            rcases Bool.or_eq_true_iff.1 ha with h | h
            · exact absurd h (by simp [han])
            · exact h
          obtain ⟨c', hc', he⟩ := partner hmap hc
          have hid : c'.id = c.id := by
            have : (pubCand r (selIds m) c').id = (pubCand r (selIds n) c).id := by rw [he]
            rwa [pubCand_id, pubCand_id] at this
          have hs' : selEsc r (selIds m) c' = false := by rw [← hsel, selEsc_of_pub_eq he]; exact hs
          have hhot' : c'.hot = true := by
            have : (pubCand r (selIds m) c').hot = (pubCand r (selIds n) c).hot := by rw [he]
            rw [pubCand_hot, pubCand_hot] at this; rw [this]; exact hhot
          have h2 : due r env n (pubCand r (selIds n) c) = due r env n c :=
            due_pub r env n _ c hs (.inr (hin.unfrozen han c hc))
          rw [← h2, ← he, due_congr hrt hcs hhs]
          exact not_due_pub_of_armed hcl hdr him hpm ham hc' hhot' hs'

/-! ## The coupling is preserved, event by event -/

theorem pub_id {x y : Node} (h : pubNode r x = pubNode r y) : x.id = y.id := congrArg PubNode.id h
theorem pub_t {x y : Node} (h : pubNode r x = pubNode r y) : x.t = y.t := congrArg PubNode.t h
theorem pub_poisoned {x y : Node} (h : pubNode r x = pubNode r y) : x.poisoned = y.poisoned :=
  congrArg PubNode.poisoned h
theorem pub_lockedDown {x y : Node} (h : pubNode r x = pubNode r y) : x.lockedDown = y.lockedDown :=
  congrArg PubNode.lockedDown h
theorem pub_carriers {x y : Node} (h : pubNode r x = pubNode r y) :
    x.carriers.map pubCarrier = y.carriers.map pubCarrier := congrArg PubNode.carriers h
theorem pub_cands {x y : Node} (h : pubNode r x = pubNode r y) :
    x.cands.map (pubCand r (selIds x)) = y.cands.map (pubCand r (selIds y)) := congrArg PubNode.cands h
theorem pub_sel {x y : Node} (h : pubNode r x = pubNode r y) : selIds x = selIds y :=
  congrArg PubNode.sel h
theorem pub_duressDelay {x y : Node} (h : pubNode r x = pubNode r y) : x.duressDelay = y.duressDelay :=
  congrArg PubNode.duressDelay h
theorem pub_epsilon {x y : Node} (h : pubNode r x = pubNode r y) : x.epsilon = y.epsilon :=
  congrArg PubNode.epsilon h
theorem pub_combineSlack {x y : Node} (h : pubNode r x = pubNode r y) : x.combineSlack = y.combineSlack :=
  congrArg PubNode.combineSlack h
theorem pub_holdSecs {x y : Node} (h : pubNode r x = pubNode r y) : x.holdSecs = y.holdSecs :=
  congrArg PubNode.holdSecs h

theorem pub_tombstones {x y : Node} (h : pubNode r x = pubNode r y) :
    x.tombstones.map pubTombstone = y.tombstones.map pubTombstone := congrArg PubNode.tombstones h

theorem pub_ratchet {x y : Node} (h : pubNode r x = pubNode r y) : x.ratchet = y.ratchet :=
  congrArg PubNode.ratchet h

theorem pub_unarmedT {x y : Node} (h : pubNode r x = pubNode r y) : x.unarmedT = y.unarmedT :=
  congrArg PubNode.unarmedT h

theorem pub_pendingLog {x y : Node} (h : pubNode r x = pubNode r y) : x.pendingLog = y.pendingLog :=
  congrArg PubNode.pendingLog h

theorem pubNode_ext {x y : Node} (hid : x.id = y.id) (ht : x.t = y.t)
    (hp : x.poisoned = y.poisoned) (hl : x.lockedDown = y.lockedDown)
    (hk : x.carriers.map pubCarrier = y.carriers.map pubCarrier)
    (hc : x.cands.map (pubCand r (selIds x)) = y.cands.map (pubCand r (selIds y)))
    (hs : selIds x = selIds y) (hd : x.duressDelay = y.duressDelay) (he : x.epsilon = y.epsilon)
    (hcs : x.combineSlack = y.combineSlack) (hh : x.holdSecs = y.holdSecs)
    (hm : x.tombstones.map pubTombstone = y.tombstones.map pubTombstone)
    (hrt : x.ratchet = y.ratchet) (hu : x.unarmedT = y.unarmedT)
    (hpl : x.pendingLog = y.pendingLog) : pubNode r x = pubNode r y := by
  simp only [pubNode, PubNode.mk.injEq]
  exact ⟨hid, ht, hp, hl, hk, hc, hs, hd, he, hcs, hh, hm, hrt, hu, hpl⟩

/-- What `DUR-20`'s window write leaves visible on a projected candidate: that an entry's window
is installed, and not the `T` it was written from. -/
def winMark (r : Rules) (ids : List Nat) (ec : Cand) : Cand :=
  if selEsc r ids ec then { ec with windowClose := some (Wall.sample 0) } else ec

/-- `DUR-20`'s window write through the projection: the value vanishes, because it is written
from `T`, and only the installation remains. -/
theorem pubCand_withWindow (sel : List (Nat × Bool)) (T : Wall) (slack : Secs) (c : Cand) :
    pubCand r (sel.map (·.1)) (withWindow r sel T slack c)
      = winMark r (sel.map (·.1)) (pubCand r (sel.map (·.1)) c) := by
  have hw : selEsc r (sel.map (·.1)) (withWindow r sel T slack c) = selEsc r (sel.map (·.1)) c :=
    selEsc_withWindow _ sel T slack c
  unfold winMark
  rw [selEsc_pubCand]
  unfold pubCand
  rw [hw]
  by_cases h : (entryActs r c && sel.any (·.1 == c.id)) = true
  · have h' : selEsc r (sel.map (·.1)) c = true := by
      simpa only [selEsc, inSel, List.any_map, Function.comp_def] using h
    simp [h', withWindow, h]
  · simp only [Bool.not_eq_true] at h
    have h' : selEsc r (sel.map (·.1)) c = false := by
      simpa only [selEsc, inSel, List.any_map, Function.comp_def] using h
    simp [h', withWindow, h]

theorem pubCand_writeWindows (sel : List (Nat × Bool)) (T : Wall) (slack : Secs) (l : List Cand) :
    (writeWindows r sel T slack l).map (pubCand r (sel.map (·.1)))
      = (l.map (pubCand r (sel.map (·.1)))).map (winMark r (sel.map (·.1))) := by
  simp only [writeWindows, List.map_map, Function.comp_def, pubCand_withWindow]

/-- `DUR-11`'s freeze bit is the only thing an arm writes at a candidate's birth. The node id
`born` seeds the held set with is the same in both runs — `pubNode` keeps it — so possession at
birth is pin-uniform too. -/
theorem pubCand_born (sel : List Nat) (self : Nat) (x y : Bool) (now : Env) (c : Cand) :
    pubCand r sel (born self x now c) = pubCand r sel (born self y now c) := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, born, selEsc_def, h]

theorem traverses_always {r : Rules} (ht : r.traversal = .always) (env : Env) (n : Node)
    (sp es : Cand) : traverses r env n sp es = sp.hot := by simp [traverses, ht]

/-- A predicate on Carriers that `pubCarrier` does not change answers the same `any` on two nodes
with one public projection. -/
theorem carriers_any_pub {x y : Node} (h : pubNode r x = pubNode r y) (p : Carrier → Bool)
    (hp : ∀ k, p k = p (pubCarrier k)) : x.carriers.any p = y.carriers.any p := by
  rw [any_comm pubCarrier p x.carriers p (fun k _ => hp k),
      any_comm pubCarrier p y.carriers p (fun k _ => hp k), pub_carriers h]

theorem cands_any_pub' {x y : Node} (h : pubNode r x = pubNode r y) (p : Cand → Bool)
    (hp : ∀ sel c, p c = p (pubCand r sel c)) : x.cands.any p = y.cands.any p := by
  rw [any_comm (pubCand r (selIds x)) p x.cands p (fun c _ => hp _ c),
      any_comm (pubCand r (selIds y)) p y.cands p (fun c _ => hp _ c), pub_cands h]

theorem pairAdmits_pub (r : Rules) {x y : Node} (h : pubNode r x = pubNode r y) (sp es : Cand) :
    pairAdmits r x sp es = pairAdmits r y sp es := by
  simp only [pairAdmits]
  rw [cands_any_pub' h _ (fun sel c => by simp [pubCand_id]),
    cands_any_pub' h (fun c => c.id == es.id) (fun sel c => by simp [pubCand_id]),
    cands_any_pub' h _ (fun sel c => by simp [pubCand_id, pubCand_tx, pubCand_hot, pubCand_expiry,
      pubCand_pair, pubCand_above])]

/-- Gate 27 reads the registry's ids, the resident's recorded fire time, tx, class, expiry, pair and
the ordered rung txids `Kernel.pairAdmits` compares, and `combine_slack_secs`, all of which the
projection keeps. -/
@[req "SPN-30"]
theorem expiryAdmits_pub (r : Rules) {x y : Node} (h : pubNode r x = pubNode r y) (sp es : Cand) :
    expiryAdmits r x sp es = expiryAdmits r y sp es := by
  have hf : (x.cands.find? (·.id == sp.id)).map (pubCand r (selIds x))
      = (y.cands.find? (·.id == sp.id)).map (pubCand r (selIds y)) := by
    rw [find?_comm (pubCand r (selIds x)) (fun c => c.id == sp.id) x.cands (fun c => c.id == sp.id)
          (fun c _ => by simp [pubCand_id]),
        find?_comm (pubCand r (selIds y)) (fun c => c.id == sp.id) y.cands (fun c => c.id == sp.id)
          (fun c _ => by simp [pubCand_id]), pub_cands h]
  have hs : x.combineSlack = y.combineSlack := pub_combineSlack h
  simp only [expiryAdmits, gateFire, pairAdmits_pub r h, hs]
  cases hx : x.cands.find? (·.id == sp.id) <;>
    cases hy : y.cands.find? (·.id == sp.id) <;>
    rw [hx, hy] at hf
  · simp at hf
  · simp at hf
  · simp only [Option.map_some, Option.some.injEq] at hf
    have ht := congrArg Cand.acceptanceTimes hf
    simp only [pubCand_acceptanceTimes] at ht
    cases r.expiryRead <;> cases r.registration <;> first | rfl | simp only [ht]

theorem register_pub (r : Rules) {x y : Node} (h : pubNode r x = pubNode r y) (now : Env) (sp es : Cand) :
    (register r x now sp es).map (pubCand r (selIds x))
      = (register r y now sp es).map (pubCand r (selIds y)) := by
  have hsel : selIds x = selIds y := pub_sel h
  have hid : x.id = y.id := pub_id h
  have hc := pub_cands h
  unfold register
  rw [cands_any_pub' h (fun c => c.id == sp.id) (fun sel c => by simp [pubCand_id])]
  split
  · exact hc
  · simp only [List.map_cons]
    rw [hsel] at hc ⊢
    rw [pubCand_born (selIds y) x.id x.armed y.armed now { sp with pair := some (sp.id, es.id) },
      pubCand_born (selIds y) x.id x.armed y.armed now { es with pair := some (sp.id, es.id), fireAt := none }, hid, hc]

theorem tombstones_any_pub {x y : Node} (h : pubNode r x = pubNode r y) (p : Tombstone → Bool)
    (hp : ∀ k, p k = p (pubTombstone k)) : x.tombstones.any p = y.tombstones.any p := by
  rw [any_comm pubTombstone p x.tombstones p (fun k _ => hp k),
      any_comm pubTombstone p y.tombstones p (fun k _ => hp k), pub_tombstones h]

theorem refuse_pub {r : Rules} (env : Env) {na nb : Node}
    (hn : pubNode r na = pubNode r nb) (cid : Nat) (da db : Bool) (E : Wall)
    (pair : Option (Nat × Nat)) (capacity : Bool := false) :
    pubNode r (refuse r env na cid da E pair capacity) =
      pubNode r (refuse r env nb cid db E pair capacity) := by
  simp only [refuse, pub_lockedDown hn, carriers_any_pub hn (fun k => k.cid == cid) (fun _ => rfl),
    tombstones_any_pub hn (fun k => k.cid == cid) (fun _ => rfl)]
  split
  · exact hn
  · cases hd : Mono.deadline env.mono E env.eff with
    | none => exact hn
    | some D =>
      apply pubNode_ext
      · exact pub_id (x := na) (y := nb) hn
      · exact pub_t (x := na) (y := nb) hn
      · exact pub_poisoned (x := na) (y := nb) hn
      · rfl
      · simp [pubCarrier, pub_carriers hn]
      · exact pub_cands (x := na) (y := nb) hn
      · exact pub_sel (x := na) (y := nb) hn
      · exact pub_duressDelay (x := na) (y := nb) hn
      · exact pub_epsilon (x := na) (y := nb) hn
      · exact pub_combineSlack (x := na) (y := nb) hn
      · exact pub_holdSecs (x := na) (y := nb) hn
      · exact pub_tombstones (x := na) (y := nb) hn
      · exact pub_ratchet (x := na) (y := nb) hn
      · exact pub_unarmedT (x := na) (y := nb) hn
      · exact pub_pendingLog (x := na) (y := nb) hn

/-- `SPN-30`'s write at an acceptance reads the request, the registry's ids and the log itself,
and the projection keeps all three. -/
theorem logRegistration_pub (r : Rules) {x y : Node} (h : pubNode r x = pubNode r y) (sp es : Cand) :
    logRegistration r x sp es = logRegistration r y sp es := by
  simp only [logRegistration, pub_pendingLog h,
    cands_any_pub' h (fun c => c.id == sp.id) (fun sel c => by simp [pubCand_id])]

/-- An acceptance (`SPN-32`, `DUR-4`), under the unconditional traversal (`ht`). The intent's duress
bit is the only field of it the projection erases, and `DUR-11`'s birth freeze is the only field of
the pair's. -/
theorem accept_pub {r : Rules} (ht : r.traversal = .always) (env : Env) {na nb : Node}
    (hn : pubNode r na = pubNode r nb) (cid : Nat) (da db : Bool) (E : Wall) (sp es : Cand) :
    pubNode r (accept r env na cid da E sp es) = pubNode r (accept r env nb cid db E sp es) := by
  have hguard : (na.lockedDown || na.carriers.any (·.cid == cid) || na.tombstones.any (·.cid == cid) ||
        !expiryAdmits r na sp es || !pairAdmits r na sp es)
      = (nb.lockedDown || nb.carriers.any (·.cid == cid) || nb.tombstones.any (·.cid == cid) ||
        !expiryAdmits r nb sp es || !pairAdmits r nb sp es) := by
    rw [pub_lockedDown hn, carriers_any_pub hn _ (fun _ => rfl), tombstones_any_pub hn _ (fun _ => rfl),
      expiryAdmits_pub r hn, pairAdmits_pub r hn]
  simp only [accept, hguard]
  split
  · exact refuse_pub env hn cid da db E _
  · cases hd : Mono.deadline env.mono E env.eff with
    | none => simp only [hd]; exact hn
    | some D =>
      simp only [hd, traverses_always ht]
      refine pubNode_ext (by show na.id = nb.id; exact pub_id hn)
        (by show na.t = nb.t; exact pub_t hn)
        (by show na.poisoned = nb.poisoned; exact pub_poisoned hn)
        (by show na.lockedDown = nb.lockedDown; exact pub_lockedDown hn) ?_ ?_
        (by show selIds na = selIds nb; exact pub_sel hn)
        (by show na.duressDelay = nb.duressDelay; exact pub_duressDelay hn)
        (by show na.epsilon = nb.epsilon; exact pub_epsilon hn)
        (by show na.combineSlack = nb.combineSlack; exact pub_combineSlack hn)
        (by show na.holdSecs = nb.holdSecs; exact pub_holdSecs hn)
        (by show na.tombstones.map pubTombstone = nb.tombstones.map pubTombstone; exact pub_tombstones hn)
        (by dsimp only; simp only [advanceRatchet, pub_ratchet hn])
        (by show na.unarmedT = nb.unarmedT; exact pub_unarmedT hn)
        (by show logRegistration r na sp es = logRegistration r nb sp es
            exact logRegistration_pub r hn sp es)
      · simp [pubCarrier, pub_carriers hn]
      · have hbase :
            (register r na env sp es).map (pubCand r (selIds na))
              = (register r nb env sp es).map (pubCand r (selIds nb)) := register_pub r hn env sp es
        simp only [selIds] at hbase ⊢
        by_cases hh : sp.hot = true
        · rw [if_pos hh, if_pos hh, pubCand_writeWindows na.selected, pubCand_writeWindows nb.selected,
            hbase, show na.selected.map (·.1) = nb.selected.map (·.1) from pub_sel hn]
        · rw [if_neg hh, if_neg hh]
          exact hbase

/-! ### The updates a step writes, through the projection -/

theorem pubCand_set_released (sel : List Nat) (c : Cand) :
    pubCand r sel { c with released := true } = { pubCand r sel c with released := true } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

theorem pubCand_set_track (sel : List Nat) (c : Cand) (t : Track) :
    pubCand r sel { c with track := t } = { pubCand r sel c with track := t } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

theorem pubCand_track (sel : List Nat) (c : Cand) : (pubCand r sel c).track = c.track := by
  unfold pubCand; split <;> rfl

theorem pubCand_set_track_released (sel : List Nat) (c : Cand) (t : Track) (b : Bool) :
    pubCand r sel { c with track := t, released := b } = { pubCand r sel c with track := t, released := b } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

/-- The partials a release of rungs queues read the candidate's rungs and commitment id, both public. -/
theorem rungEffects_pubCand (sel : List Nat) (c : Cand) (ms : List Nat) :
    rungEffects (pubCand r sel c) ms = rungEffects c ms := by
  have ha : (pubCand r sel c).above = c.above := by unfold pubCand; split <;> rfl
  simp only [rungEffects, ha, pubCand_id]

/-- The base row a release queues reads the candidate's transaction, class, id and `released`, all public. -/
theorem baseEffects_pubCand (sel : List Nat) (c : Cand) (ms : List Nat) :
    baseEffects (pubCand r sel c) ms = baseEffects c ms := by
  simp only [baseEffects, pubCand_released, pubCand_tx, pubCand_hot, pubCand_id]

/-- A write to the held set commutes with the projection: an update of possession is the same
update on the projected candidate, whichever run performed it. -/
theorem pubCand_set_held (sel : List Nat) (c : Cand) (held : List Nat) :
    pubCand r sel { c with heldSigners := held }
      = { pubCand r sel c with heldSigners := held } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

theorem pubCand_set_packageOk (sel : List Nat) (c : Cand) :
    pubCand r sel { c with packageOk := true } = { pubCand r sel c with packageOk := true } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

theorem pubCand_set_send (sel : List Nat) (c : Cand) (go : Bool) :
    pubCand r sel { c with packageOk := false, broadcast := c.broadcast || go }
      = { pubCand r sel c with packageOk := false, broadcast := (pubCand r sel c).broadcast || go } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

theorem pubCand_set_settled (sel : List Nat) (c : Cand) :
    pubCand r sel { c with settled := true } = { pubCand r sel c with settled := true } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

theorem pubCand_set_terminal (sel : List Nat) (c : Cand) :
    pubCand r sel { c with terminal := true } = { pubCand r sel c with terminal := true } := by
  by_cases h : selEsc r sel c <;> simp only [selEsc_def] at h <;> simp [pubCand, selEsc_def, h]

theorem pubCarrier_cid_eq {k k' : Carrier} (h : pubCarrier k = pubCarrier k') : k.cid = k'.cid := by
  have := congrArg Carrier.cid h; exact this
theorem pubCarrier_relaySenders_eq {k k' : Carrier} (h : pubCarrier k = pubCarrier k') :
    k.relaySenders = k'.relaySenders := by
  have := congrArg Carrier.relaySenders h; exact this
theorem pubCarrier_E_eq {k k' : Carrier} (h : pubCarrier k = pubCarrier k') : k.E = k'.E := by
  have := congrArg Carrier.E h; exact this
theorem pubCarrier_D_eq {k k' : Carrier} (h : pubCarrier k = pubCarrier k') : k.D = k'.D := by
  have := congrArg Carrier.D h; exact this
theorem pubCarrier_pair_eq {k k' : Carrier} (h : pubCarrier k = pubCarrier k') :
    k.pair = k'.pair := by have := congrArg Carrier.pair h; exact this

theorem pubCarrier_opens_eq {k k' : Carrier} (h : pubCarrier k = pubCarrier k') :
    opens k = opens k' := by
  have hp := pubCarrier_pair_eq h
  have ho : k.mayOpen = k'.mayOpen := by have := congrArg Carrier.mayOpen h; exact this
  funext id
  simp [opens, hp, ho]

theorem find?_pub {x y : Node} (h : pubNode r x = pubNode r y) (cid : Nat) :
    (x.carriers.find? (·.cid == cid)).map pubCarrier
      = (y.carriers.find? (·.cid == cid)).map pubCarrier := by
  rw [find?_comm pubCarrier (fun k => k.cid == cid) x.carriers (fun k => k.cid == cid)
        (fun k _ => rfl),
      find?_comm pubCarrier (fun k => k.cid == cid) y.carriers (fun k => k.cid == cid)
        (fun k _ => rfl), pub_carriers h]

/-- `DUR-5`'s condition is pin-uniform, which is what `DEF-12` requires of everything keyed on
it. -/
@[req "DEF-12"]
theorem commits_pub {x y : Node} (h : pubNode r x = pubNode r y) (env : Env) (cid sender : Nat) :
    commits env x cid sender = commits env y cid sender := by
  have hf := find?_pub h cid
  simp only [commits, pub_t h, pub_id h]
  cases hx : x.carriers.find? (·.cid == cid) with
  | none =>
    cases hy : y.carriers.find? (·.cid == cid) with
    | none => rfl
    | some k' => rw [hx, hy] at hf; simp at hf
  | some k =>
    cases hy : y.carriers.find? (·.cid == cid) with
    | none => rw [hx, hy] at hf; simp at hf
    | some k' =>
      rw [hx, hy] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      show (env.mono.before k.D && env.eff.before k.E &&
          decide (y.t ≤ holderCount (addSender y.id k.relaySenders sender)))
        = (env.mono.before k'.D && env.eff.before k'.E &&
          decide (y.t ≤ holderCount (addSender y.id k'.relaySenders sender)))
      rw [pubCarrier_D_eq hf, pubCarrier_E_eq hf, pubCarrier_relaySenders_eq hf]

/-! ### `DUR-10`'s set insertion keeps the ids pin-uniform -/

theorem selIds_insertSelected (sel : List (Nat × Bool)) (id : Nat) (d : Bool) :
    (insertSelected sel id d).map (·.1)
      = if sel.any (·.1 == id) then sel.map (·.1) else sel.map (·.1) ++ [id] := by
  unfold insertSelected
  split
  · rename_i h
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun e _ => ?_
    split <;> rfl
  · rename_i h
    simp [h]

theorem inSel_append (sel : List Nat) (id i : Nat) :
    inSel (sel ++ [id]) i = (inSel sel i || (id == i)) := by
  simp [inSel, List.any_append]

/-- An id in the set before a holder decision is in it after: "nothing is ever displaced". -/
@[req "DUR-10"]
theorem inSel_insert_of_inSel (sel : List (Nat × Bool)) (id : Nat) (d : Bool) (i : Nat)
    (h : inSel (sel.map (·.1)) i = true) :
    inSel ((insertSelected sel id d).map (·.1)) i = true := by
  rw [selIds_insertSelected]
  split
  · exact h
  · rw [inSel_append, h, Bool.true_or]

theorem inSel_selectIntent_of_inSel (sel : List (Nat × Bool)) (k : Carrier) (d : Bool)
    (reserved : List Nat) (i : Nat) (h : inSel (sel.map (·.1)) i = true) :
    inSel ((selectIntent sel k d reserved).map (·.1)) i = true := by
  unfold selectIntent
  split
  · exact h
  · exact inSel_insert_of_inSel _ _ _ _ h

theorem selectIntent_ids {a b : Node} (h : selIds a = selIds b) {ka kb : Carrier}
    (hk : pubCarrier ka = pubCarrier kb) (da db : Bool) (reserved : List Nat) :
    (selectIntent a.selected ka da reserved).map (·.1) =
      (selectIntent b.selected kb db reserved).map (·.1) := by
  have htarget : selectionTarget (selIds a) reserved ka = selectionTarget (selIds b) reserved kb := by
    have hcapacity := congrArg Carrier.needsSelectionSlot hk
    have hpair := congrArg Carrier.pair hk
    simp only [pubCarrier] at hcapacity hpair
    simp [selectionTarget, h, hcapacity, hpair]
  unfold selectIntent
  change (match selectionTarget (selIds a) reserved ka with
    | none => a.selected
    | some id => insertSelected a.selected id da).map Prod.fst =
      (match selectionTarget (selIds b) reserved kb with
        | none => b.selected
        | some id => insertSelected b.selected id db).map Prod.fst
  rw [htarget]
  cases selectionTarget (selIds b) reserved kb with
  | none => exact h
  | some id =>
    have hany : a.selected.any (·.1 == id) = b.selected.any (·.1 == id) := by
      rw [← inSel_selIds, ← inSel_selIds, h]
    simp only [selIds_insertSelected, hany]
    change (if _ then selIds a else selIds a ++ [id]) = _
    rw [h]
    rfl

/-! ### `DUR-13`'s computed value, through the projection and beside `T` -/

theorem foldl_pub {α β : Type} (pub : α → α) (f : β → α → β) (hf : ∀ b a, f b (pub a) = f b a) :
    ∀ (l : List α) (init : β), l.foldl f init = (l.map pub).foldl f init
  | [], _ => rfl
  | a :: l, init => by
    simp only [List.foldl_cons, List.map_cons, hf]
    exact foldl_pub pub f hf l _

theorem intentRecords_pub (r : Rules) {x y : Node} (h : pubNode r x = pubNode r y) :
    (intentRecords r x).map pubTombstone = (intentRecords r y).map pubTombstone := by
  have hc : (x.carriers.map Carrier.tombstone).map pubTombstone =
      (y.carriers.map Carrier.tombstone).map pubTombstone := by
    have := congrArg (List.map Carrier.tombstone) (pub_carriers h)
    simpa [List.map_map, Function.comp_def, pubTombstone, pubCarrier, Carrier.tombstone] using this
  simp only [intentRecords, List.map_append, hc]
  split <;> simp [pub_tombstones h]

/-- The start under `DUR-13`'s withdrawn readings reads the intents' samples and bindings, never a
duress bit. -/
theorem pairFirstSeen_pub {r : Rules} {x y : Node} (h : pubNode r x = pubNode r y) {kx ky : Carrier}
    (hk : pubCarrier kx = pubCarrier ky) : pairFirstSeen r x kx = pairFirstSeen r y ky := by
  have hfs : kx.firstSeen = ky.firstSeen := by have := congrArg Carrier.firstSeen hk; exact this
  have hp := pubCarrier_pair_eq hk
  unfold pairFirstSeen
  rw [foldl_pub pubTombstone _ (fun _ _ => rfl) (intentRecords r x),
    foldl_pub pubTombstone _ (fun _ _ => rfl) (intentRecords r y), intentRecords_pub r h, hfs, hp]

/-- `DUR-13`'s start with every duress bit read as clear reads only what the projection keeps:
the seed under `duressOnly`, and `pairFirstSeen` under the withdrawn values. -/
theorem decisionStart_clear_pub {r : Rules} {seed : Effective} {x y : Node}
    (h : pubNode r x = pubNode r y) {kx ky : Carrier} (hk : pubCarrier kx = pubCarrier ky) :
    decisionStart r seed x kx false = decisionStart r seed y ky false := by
  cases hit : r.ingressTime
  · rw [decisionStart_clear r seed x kx hit, decisionStart_clear r seed y ky hit]
  · unfold decisionStart; rw [hit]; exact pairFirstSeen_pub h hk
  · unfold decisionStart; rw [hit]; exact pairFirstSeen_pub h hk

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a (by simp),
      filterMap_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `Node.unarmedT`'s write reads only what the projection keeps: the start with every duress
bit read as clear, which is the seed from the public ratchet under `duressOnly`
(`decisionStart_clear_pub`), the scan's domain, and the fire time off the candidates a selected
entry acts on (`selEsc`), and `unarmedT` itself on them, under both values of
`Rules.entryTarget`. The domain reads a candidate's hot bit, broadcast bit and expiry, the
selected ids, the id and pair the role test reads (`Kernel.entryActs`), and off those candidates
its fire window's close at `Kernel.closeSample`, from the public ratchet. On them it reads no
window: a hot, unbroadcast candidate with its expiry at or after the effective sample that a
selected entry acts on is inside the domain whatever its window (`Kernel.inHotDomain`), which is
the window `pubCand` erases. -/
theorem unarmedDeadline_pub {r : Rules} {env : Env} {x y : Node} (h : pubNode r x = pubNode r y)
    {kx ky : Carrier} (hk : pubCarrier kx = pubCarrier ky) :
    unarmedDeadline r env x kx = unarmedDeadline r env y ky := by
  let G : Cand → Option Wall := fun ec =>
    if pendingHot env ec && (r.hotDomain == .unexpired || selEsc r (selIds x) ec ||
        windowOpen (closeSample r env x ec) x.combineSlack ec) then
      (if selEsc r (selIds x) ec then some x.unarmedT else ec.fireAt)
    else none
  have hfac : ∀ (n : Node), selIds n = selIds x → n.unarmedT = x.unarmedT →
      n.ratchet = x.ratchet → n.combineSlack = x.combineSlack →
      (n.cands.filterMap fun c =>
        if inHotDomain r env n c then
          (if entryActs r c && n.selected.any (·.1 == c.id) then some n.unarmedT
           else c.fireAt) else none)
        = (n.cands.map (pubCand r (selIds n))).filterMap G := by
    intro n hs hu hr hcs
    rw [List.filterMap_map]
    congr 1
    funext c
    have hcl : closeSample r env x (pubCand r (selIds n) c) = closeSample r env n c := by
      simp [closeSample, pubCand_hot, hr]
    simp only [Function.comp_apply, G, inHotDomain, pendingHot, pubCand_hot, pubCand_broadcast,
      pubCand_expiry, ← hs, ← selEsc_selIds, hu, hcl, ← hcs, selEsc_pubCand]
    by_cases hsel : selEsc r (selIds n) c = true
    · simp [hsel]
    · simp only [Bool.not_eq_true] at hsel
      simp [hsel, pubCand_fireAt_of_not_sel _ c hsel, windowOpen_pub _ c hsel]
  unfold unarmedDeadline earliestHotFire
  rw [hfac x rfl rfl rfl rfl, hfac y (pub_sel h).symm (pub_unarmedT h).symm (pub_ratchet h).symm
    (pub_combineSlack h).symm, pub_cands h,
    show seedSample r env y = seedSample r env x by simp [seedSample, pub_ratchet h],
    decisionStart_clear_pub h hk, pub_duressDelay h, pub_epsilon h]

/-- Two lists of instants, pairwise in order. -/
def PairwiseLe : List Wall → List Wall → Prop
  | [], [] => True
  | x :: xs, y :: ys => Wall.atOrBefore x y = true ∧ PairwiseLe xs ys
  | _, _ => False

theorem filterMap_pairwiseLe (f g : Cand → Option Wall) :
    ∀ (l : List Cand), (∀ c ∈ l, (f c = none ∧ g c = none) ∨
        ∃ x y, f c = some x ∧ g c = some y ∧ Wall.atOrBefore x y = true) →
      PairwiseLe (l.filterMap f) (l.filterMap g)
  | [], _ => trivial
  | c :: l, h => by
    have ih := filterMap_pairwiseLe f g l (fun d hd => h d (by simp [hd]))
    rcases h c (by simp) with ⟨hf, hg⟩ | ⟨x, y, hf, hg, hxy⟩
    · simp only [List.filterMap_cons, hf, hg]; exact ih
    · simp only [List.filterMap_cons, hf, hg]; exact ⟨hxy, ih⟩

theorem foldEarliest_cons (w : Wall) (l : List Wall) (acc : Option Wall) :
    foldEarliest (w :: l) acc =
      foldEarliest l (some (match acc with | none => w | some a => Wall.earlier a w)) := rfl

theorem foldEarliest_mono : ∀ (la lb : List Wall) (aa ab : Option Wall),
    PairwiseLe la lb → Wall.optAtOrBefore aa ab = true →
      Wall.optAtOrBefore (foldEarliest la aa) (foldEarliest lb ab) = true
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, hp, _ => absurd hp id
  | _ :: _, [], _, _, hp, _ => absurd hp id
  | x :: xs, y :: ys, aa, ab, ⟨hxy, hrest⟩, h => by
    rw [foldEarliest_cons, foldEarliest_cons]
    apply foldEarliest_mono xs ys _ _ hrest
    cases aa <;> cases ab <;> simp_all [Wall.optAtOrBefore]
    exact Wall.earlier_mono h hxy

/-- `DUR-13`'s computed value and `unarmedT`'s write, in order whichever way `T` and `unarmedT`
stand. They differ in two places: the start, read with the duress bits in the one and with every
bit clear in the other, which is never earlier (`Kernel.decisionStart_le`); and, under both
values of `Rules.entryTarget`, the scan at a candidate in its domain that a selected entry acts on
(`Kernel.entryActs`, its id in the set), whose fire time is `T` (`NodeInv.selWin`) in the one and
`unarmedT` in the other. So the computed value is at or below `unarmedT`'s write when `T` is at or below
`unarmedT`, and at or above it when `unarmedT` is at or below `T` and the pair duress bit is
clear, where the two starts are one (`Kernel.decisionStart_eq_of_pairDuress`). -/
theorem newDeadline_unarmed_le {r : Rules} {env : Env} {n : Node} {L : Effective} (hi : NodeInv r n L)
    (k : Carrier) :
    (Wall.atOrBefore n.T n.unarmedT = true →
      Wall.atOrBefore (newDeadline r env n k) (unarmedDeadline r env n k) = true) ∧
    (pairDuress r n k = false → Wall.atOrBefore n.unarmedT n.T = true →
      Wall.atOrBefore (unarmedDeadline r env n k) (newDeadline r env n k) = true) := by
  let F : Cand → Option Wall := fun c =>
    if inHotDomain r env n c then c.fireAt else none
  let Gh : Cand → Option Wall := fun c =>
    if inHotDomain r env n c then
      (if (entryActs r c && n.selected.any (·.1 == c.id)) then some n.unarmedT else c.fireAt) else none
  have pw : ∀ (f g : Cand → Option Wall) (A B : Wall), Wall.atOrBefore A B = true →
      (∀ c ∈ n.cands, f c = F c ∨ f c = Gh c) → (∀ c ∈ n.cands, g c = F c ∨ g c = Gh c) →
      (∀ c ∈ n.cands, ((entryActs r c && n.selected.any (·.1 == c.id)) = true → c.hot = true →
        inHotDomain r env n c = true →
          f c = some A ∧ g c = some B) ∧
        (((entryActs r c && n.selected.any (·.1 == c.id)) = true → c.hot = false ∨
          inHotDomain r env n c = false) → f c = g c)) →
      PairwiseLe (n.cands.filterMap f) (n.cands.filterMap g) := by
    intro f g A B hAB _ _ hc
    refine filterMap_pairwiseLe f g n.cands (fun c hcm => ?_)
    obtain ⟨hsel, hoff⟩ := hc c hcm
    by_cases hs : (entryActs r c && n.selected.any (·.1 == c.id)) = true
    · by_cases hh : c.hot = true
      · by_cases hcond : inHotDomain r env n c = true
        · obtain ⟨h1, h2⟩ := hsel hs hh hcond
          exact .inr ⟨A, B, h1, h2, hAB⟩
        · rw [hoff (fun _ => .inr (by simpa using hcond))]
          cases g c with
          | none => exact .inl ⟨rfl, rfl⟩
          | some y => exact .inr ⟨y, y, rfl, rfl, Wall.atOrBefore_refl y⟩
      · rw [hoff (fun _ => .inl (by simpa using hh))]
        cases g c with
        | none => exact .inl ⟨rfl, rfl⟩
        | some y => exact .inr ⟨y, y, rfl, rfl, Wall.atOrBefore_refl y⟩
    · rw [hoff (fun h => absurd h hs)]
      cases g c with
      | none => exact .inl ⟨rfl, rfl⟩
      | some y => exact .inr ⟨y, y, rfl, rfl, Wall.atOrBefore_refl y⟩
  have hfire : ∀ c ∈ n.cands, (entryActs r c && n.selected.any (·.1 == c.id)) = true → c.hot = true →
      c.fireAt = some n.T :=
    fun c hc hs hh => (hi.selWin c hc (by rw [selEsc_selIds]; exact hs)).2 hh
  have shape : ∀ c ∈ n.cands,
      ((entryActs r c && n.selected.any (·.1 == c.id)) = true → c.hot = true →
        inHotDomain r env n c = true →
          F c = some n.T ∧ Gh c = some n.unarmedT) ∧
      (((entryActs r c && n.selected.any (·.1 == c.id)) = true → c.hot = false ∨
        inHotDomain r env n c = false) → F c = Gh c) := by
    intro c hc
    refine ⟨fun hs hh hcond => ?_, fun hoff => ?_⟩
    · simp only [F, Gh, hcond, if_true, hs, hfire c hc hs hh, and_self]
    · simp only [F, Gh]
      by_cases hs : (entryActs r c && n.selected.any (·.1 == c.id)) = true
      · rcases hoff hs with h | h
        · simp [h, inHotDomain]
        · rw [if_neg (by simp only [h, Bool.false_eq_true, not_false_eq_true]),
            if_neg (by simp only [h, Bool.false_eq_true, not_false_eq_true])]
      · simp only [Bool.not_eq_true] at hs
        simp [hs]
  have dead : ∀ (ea eb : Option Wall), Wall.optAtOrBefore ea eb = true →
      Wall.atOrBefore
        (Wall.initialDeadline (decisionStart r (seedSample r env n) n k true) n.duressDelay env.eff
          ea n.epsilon)
        (Wall.initialDeadline (decisionStart r (seedSample r env n) n k false) n.duressDelay env.eff
          eb n.epsilon) = true :=
    fun ea eb h => Wall.initialDeadline_mono_start _ _ _ (decisionStart_le r (seedSample r env n) n k) h
  unfold newDeadline unarmedDeadline
  refine ⟨fun hT => ?_, fun hp hT => ?_⟩
  · refine dead _ _ (foldEarliest_mono _ _ none none ?_ rfl)
    exact pw F Gh n.T n.unarmedT hT (fun _ _ => .inl rfl) (fun _ _ => .inr rfl)
      (fun c hc => ⟨(shape c hc).1, (shape c hc).2⟩)
  · rw [decisionStart_eq_of_pairDuress r (seedSample r env n) n k hp]
    refine Wall.initialDeadline_mono _ _ _ _ (foldEarliest_mono _ _ none none ?_ rfl)
    exact pw Gh F n.unarmedT n.T hT (fun _ _ => .inr rfl) (fun _ _ => .inl rfl)
      (fun c hc => ⟨fun a b d => ((shape c hc).1 a b d).symm, fun h => ((shape c hc).2 h).symm⟩)

/-- The written `T` is at most the computed one, under every value of `Rules.clampOn`. -/
theorem writtenDeadline_le (r : Rules) (env : Env) (n : Node) (k : Carrier) :
    Wall.atOrBefore (writtenDeadline r env n k) (newDeadline r env n k) = true := by
  unfold writtenDeadline
  split
  · exact Wall.clamp_le_initial _ _ _ _ _ _
  · exact Wall.atOrBefore_refl _

/-- A decision that leaves its node unarmed writes the computed value, under every value of
`Rules.clampOn`: no selector picks the clamp on a node unarmed before and after. -/
theorem writtenDeadline_eq_of_unarmed {r : Rules} {env : Env} {n : Node} {k : Carrier}
    (ha : n.armed = false) (hp : pairDuress r n k = false) :
    writtenDeadline r env n k = newDeadline r env n k := by
  unfold writtenDeadline clampSelected
  cases r.clampOn <;> simp [ha, hp]

/-! ### Each event through the projection -/

/-- What a holder decision does to a projected candidate: `DUR-5`'s pin-uniform quorum write,
and the window of an entry the same decision selected — installed, its value erased because it
is written from `T`. -/
def holderG (r : Rules) (newIds : List Nat) (opening : Nat → Bool) (ec : Cand) : Cand :=
  if selEsc r newIds ec then
    { ec with quorum := ec.quorum || opening ec.id, frozen := false,
              fireAt := none, windowClose := some (Wall.sample 0) }
  else { ec with quorum := ec.quorum || opening ec.id, frozen := false }

theorem pubCand_holder (selPairs : List (Nat × Bool)) (T : Wall) (slack : Secs)
    (opening : Nat → Bool) (d : Bool) (oldIds : List Nat) (c : Cand)
    (hsub : ∀ i, inSel oldIds i = true → inSel (selPairs.map (·.1)) i = true) :
    pubCand r (selPairs.map (·.1))
        (withWindow r selPairs T slack
          { c with quorum := c.quorum || opening c.id,
                   frozen := c.frozen || (c.hot && d) })
      = holderG r (selPairs.map (·.1)) opening (pubCand r oldIds c) := by
  rw [pubCand_withWindow]
  by_cases hnew : selEsc r (selPairs.map (·.1)) c = true
  · by_cases hold : selEsc r oldIds c = true <;> simp only [selEsc_def] at hnew hold <;>
      simp [pubCand, holderG, winMark, selEsc_def, hnew, hold]
  · simp only [Bool.not_eq_true] at hnew
    have hold : selEsc r oldIds c = false := by
      cases hh : selEsc r oldIds c with
      | false => rfl
      | true =>
        simp only [selEsc, Bool.and_eq_true] at hh
        have := hsub c.id hh.2
        simp [selEsc, hh.1, this] at hnew
    simp only [selEsc_def] at hnew hold
    simp [pubCand, holderG, winMark, selEsc_def, hnew, hold]

/-- `DUR-5`'s holder decision: one write, and every field of it that differs between the two runs
is one the projection erases — the arm bit, the entry's duress bit, `T`, and every window `T`
writes. -/
theorem holderDecision_pub {r : Rules} {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb)
    {ka kb : Carrier} (hk : pubCarrier ka = pubCarrier kb) :
    pubNode r (holderDecision r env na ka) = pubNode r (holderDecision r env nb kb) := by
  have hsel : selIds na = selIds nb := pub_sel hn
  have hopen := pubCarrier_opens_eq hk
  have hcid : ka.cid = kb.cid := pubCarrier_cid_eq hk
  have hids := selectIntent_ids hsel hk (pairDuress r na ka) (pairDuress r nb kb) env.reservedSelection
  refine pubNode_ext (by show na.id = nb.id; exact pub_id hn)
    (by show na.t = nb.t; exact pub_t hn)
    (by show na.poisoned = nb.poisoned; exact pub_poisoned hn)
    (by show na.lockedDown = nb.lockedDown; exact pub_lockedDown hn) ?_ ?_
    (by show (selectIntent na.selected ka (pairDuress r na ka) env.reservedSelection).map (·.1)
          = (selectIntent nb.selected kb (pairDuress r nb kb) env.reservedSelection).map (·.1); exact hids)
    (by show na.duressDelay = nb.duressDelay; exact pub_duressDelay hn)
    (by show na.epsilon = nb.epsilon; exact pub_epsilon hn)
    (by show na.combineSlack = nb.combineSlack; exact pub_combineSlack hn)
    (by show na.holdSecs = nb.holdSecs; exact pub_holdSecs hn)
    (by
      have hm := congrArg (fun k => pubTombstone k.tombstone) hk
      simpa [holderDecision, pubTombstone, Carrier.tombstone, pubCarrier, pub_tombstones hn] using hm)
    (by
      have hmo : ka.mayOpen = kb.mayOpen := by simpa [pubCarrier] using congrArg Carrier.mayOpen hk
      dsimp only [holderDecision]
      first
        | (simp only [advanceRatchet, pub_ratchet hn]; done)
        | simp only [advanceRatchet, pub_ratchet hn, hmo])
    (by show unarmedDeadline r env na ka = unarmedDeadline r env nb kb
        exact unarmedDeadline_pub hn hk)
    (by show na.pendingLog = nb.pendingLog; exact pub_pendingLog hn)
  · show (na.carriers.filter (·.cid != ka.cid)).map pubCarrier
      = (nb.carriers.filter (·.cid != kb.cid)).map pubCarrier
    rw [hcid,
      filter_comm pubCarrier (fun k => k.cid != kb.cid) na.carriers (fun k => k.cid != kb.cid)
        (fun k _ => rfl),
      filter_comm pubCarrier (fun k => k.cid != kb.cid) nb.carriers (fun k => k.cid != kb.cid)
        (fun k _ => rfl),
      pub_carriers hn]
  · have hGa : ∀ c ∈ na.cands,
        (pubCand r ((selectIntent na.selected ka (pairDuress r na ka) env.reservedSelection).map (·.1))
          (withWindow r (selectIntent na.selected ka (pairDuress r na ka) env.reservedSelection) (writtenDeadline r env na ka)
            na.combineSlack
            { c with quorum := c.quorum || opens ka c.id,
                     frozen := c.frozen || (c.hot && (pairDuress r na ka)) }))
          = holderG r ((selectIntent na.selected ka (pairDuress r na ka) env.reservedSelection).map (·.1)) (opens ka)
              (pubCand r (selIds na) c) := by
      intro c _
      exact pubCand_holder _ _ _ _ _ _ c
        (fun i hi => inSel_selectIntent_of_inSel na.selected ka (pairDuress r na ka) env.reservedSelection i hi)
    have hGb : ∀ c ∈ nb.cands,
        (pubCand r ((selectIntent nb.selected kb (pairDuress r nb kb) env.reservedSelection).map (·.1))
          (withWindow r (selectIntent nb.selected kb (pairDuress r nb kb) env.reservedSelection) (writtenDeadline r env nb kb)
            nb.combineSlack
            { c with quorum := c.quorum || opens kb c.id,
                     frozen := c.frozen || (c.hot && (pairDuress r nb kb)) }))
          = holderG r ((selectIntent nb.selected kb (pairDuress r nb kb) env.reservedSelection).map (·.1)) (opens kb)
              (pubCand r (selIds nb) c) := by
      intro c _
      exact pubCand_holder _ _ _ _ _ _ c
        (fun i hi => inSel_selectIntent_of_inSel nb.selected kb (pairDuress r nb kb) env.reservedSelection i hi)
    show (na.cands.map _).map (pubCand r ((selectIntent na.selected ka (pairDuress r na ka) env.reservedSelection).map (·.1)))
      = (nb.cands.map _).map (pubCand r ((selectIntent nb.selected kb (pairDuress r nb kb) env.reservedSelection).map (·.1)))
    simp only [List.map_map, Function.comp_def]
    rw [map_comm (pubCand r (selIds na))
        (holderG r ((selectIntent na.selected ka (pairDuress r na ka) env.reservedSelection).map (·.1)) (opens ka))
        na.cands _ hGa,
      map_comm (pubCand r (selIds nb))
        (holderG r ((selectIntent nb.selected kb (pairDuress r nb kb) env.reservedSelection).map (·.1)) (opens kb))
        nb.cands _ hGb,
      pub_cands hn, hids, hopen]

/-- A step that maps over the registry: both runs' updates factor through one function of the
projected candidate. -/
theorem map_pub {x y : Node} (h : pubNode r x = pubNode r y) {F₁ F₂ G : Cand → Cand}
    (h₁ : ∀ c ∈ x.cands, pubCand r (selIds x) (F₁ c) = G (pubCand r (selIds x) c))
    (h₂ : ∀ c ∈ y.cands, pubCand r (selIds y) (F₂ c) = G (pubCand r (selIds y) c)) :
    (x.cands.map F₁).map (pubCand r (selIds x)) = (y.cands.map F₂).map (pubCand r (selIds y)) := by
  simp only [List.map_map, Function.comp_def]
  rw [map_comm (pubCand r (selIds x)) G x.cands _ h₁, map_comm (pubCand r (selIds y)) G y.cands _ h₂,
    pub_cands h]

/-- A step that reads the registry: a filter and a map over it, both factoring. -/
theorem filter_map_pub {α : Type} {x y : Node} (h : pubNode r x = pubNode r y)
    {p₁ p₂ q : Cand → Bool} {f₁ f₂ : Cand → α} {g : Cand → α}
    (hp₁ : ∀ c ∈ x.cands, p₁ c = q (pubCand r (selIds x) c))
    (hp₂ : ∀ c ∈ y.cands, p₂ c = q (pubCand r (selIds y) c))
    (hf₁ : ∀ c, f₁ c = g (pubCand r (selIds x) c)) (hf₂ : ∀ c, f₂ c = g (pubCand r (selIds y) c)) :
    (x.cands.filter p₁).map f₁ = (y.cands.filter p₂).map f₂ := by
  rw [map_comm (pubCand r (selIds x)) g (x.cands.filter p₁) f₁ (fun c _ => hf₁ c),
    map_comm (pubCand r (selIds y)) g (y.cands.filter p₂) f₂ (fun c _ => hf₂ c),
    filter_comm (pubCand r (selIds x)) q x.cands p₁ hp₁,
    filter_comm (pubCand r (selIds y)) q y.cands p₂ hp₂, pub_cands h]

/-- Everything but the candidate list and the Carrier list is pin-uniform in one place. -/
theorem pubNode_ext_cands {x y : Node} (h : pubNode r x = pubNode r y) {cx cy : List Cand}
    (hc : cx.map (pubCand r (selIds x)) = cy.map (pubCand r (selIds y))) :
    pubNode r { x with cands := cx } = pubNode r { y with cands := cy } :=
  pubNode_ext (by show x.id = y.id; exact pub_id h) (by show x.t = y.t; exact pub_t h)
    (by show x.poisoned = y.poisoned; exact pub_poisoned h)
    (by show x.lockedDown = y.lockedDown; exact pub_lockedDown h)
    (by show x.carriers.map pubCarrier = y.carriers.map pubCarrier; exact pub_carriers h)
    (by show cx.map (pubCand r (selIds x)) = cy.map (pubCand r (selIds y)); exact hc)
    (by show selIds x = selIds y; exact pub_sel h)
    (by show x.duressDelay = y.duressDelay; exact pub_duressDelay h)
    (by show x.epsilon = y.epsilon; exact pub_epsilon h)
    (by show x.combineSlack = y.combineSlack; exact pub_combineSlack h)
    (by show x.holdSecs = y.holdSecs; exact pub_holdSecs h)
    (by show x.tombstones.map pubTombstone = y.tombstones.map pubTombstone; exact pub_tombstones h)
    (by show x.ratchet = y.ratchet; exact pub_ratchet h)
    (by show x.unarmedT = y.unarmedT; exact pub_unarmedT h)
    (by show x.pendingLog = y.pendingLog; exact pub_pendingLog h)

/-- The same, for a step that also writes the pending log, with one value in both runs. -/
theorem pubNode_ext_cands_log {x y : Node} (h : pubNode r x = pubNode r y) {cx cy : List Cand}
    (hc : cx.map (pubCand r (selIds x)) = cy.map (pubCand r (selIds y))) {lx ly : PendingLog}
    (hl : lx = ly) :
    pubNode r { x with cands := cx, pendingLog := lx } = pubNode r { y with cands := cy, pendingLog := ly } :=
  pubNode_ext (by show x.id = y.id; exact pub_id h) (by show x.t = y.t; exact pub_t h)
    (by show x.poisoned = y.poisoned; exact pub_poisoned h)
    (by show x.lockedDown = y.lockedDown; exact pub_lockedDown h)
    (by show x.carriers.map pubCarrier = y.carriers.map pubCarrier; exact pub_carriers h)
    (by show cx.map (pubCand r (selIds x)) = cy.map (pubCand r (selIds y)); exact hc)
    (by show selIds x = selIds y; exact pub_sel h)
    (by show x.duressDelay = y.duressDelay; exact pub_duressDelay h)
    (by show x.epsilon = y.epsilon; exact pub_epsilon h)
    (by show x.combineSlack = y.combineSlack; exact pub_combineSlack h)
    (by show x.holdSecs = y.holdSecs; exact pub_holdSecs h)
    (by show x.tombstones.map pubTombstone = y.tombstones.map pubTombstone; exact pub_tombstones h)
    (by show x.ratchet = y.ratchet; exact pub_ratchet h)
    (by show x.unarmedT = y.unarmedT; exact pub_unarmedT h)
    hl

/-- `DUR-5`'s holder set is pin-uniform: the relay's `sender_node_id` is one common input and
`pubCarrier` erases only the duress bit, so the set the two runs admit it into is the same set.
The two runs' own node ids are the other thing `addSender` reads, and `hs` is that they agree —
`pub_id` supplies it, since `PubNode` keeps `id`. -/
theorem pubCarrier_admit {k k' : Carrier} (h : pubCarrier k = pubCarrier k')
    {selfA selfB : Nat} (hs : selfA = selfB) (sender : Nat) :
    pubCarrier { k with relaySenders := addSender selfA k.relaySenders sender }
      = pubCarrier { k' with relaySenders := addSender selfB k'.relaySenders sender } := by
  subst hs
  simp only [pubCarrier] at h ⊢
  cases k; cases k'; simp_all

/-- A relay (`NCH-31`), and the holder decision it may run. -/
theorem receipt_pub {r : Rules} {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb)
    (cid sender : Nat) :
    pubNode r (receipt r env na cid sender) = pubNode r (receipt r env nb cid sender) := by
  have hf := find?_pub hn cid
  cases hx : na.carriers.find? (·.cid == cid) with
  | none =>
    cases hy : nb.carriers.find? (·.cid == cid) with
    | none => simp only [receipt, hx, hy]; exact hn
    | some k' => rw [hx, hy] at hf; simp at hf
  | some k =>
    cases hy : nb.carriers.find? (·.cid == cid) with
    | none => rw [hx, hy] at hf; simp at hf
    | some k' =>
      rw [hx, hy] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      have hguard : (!env.mono.before k.D || !env.eff.before k.E)
          = (!env.mono.before k'.D || !env.eff.before k'.E) := by
        rw [pubCarrier_D_eq hf, pubCarrier_E_eq hf]
      simp only [receipt, hx, hy, hguard]
      split
      · exact hn
      · rw [commits_pub hn env cid sender]
        split
        · exact holderDecision_pub hn (pubCarrier_admit hf (pub_id hn) sender)
        · refine pubNode_ext (by show na.id = nb.id; exact pub_id hn)
            (by show na.t = nb.t; exact pub_t hn)
            (by show na.poisoned = nb.poisoned; exact pub_poisoned hn)
            (by show na.lockedDown = nb.lockedDown; exact pub_lockedDown hn) ?_
            (by show na.cands.map (pubCand r (selIds na)) = nb.cands.map (pubCand r (selIds nb))
                exact pub_cands hn)
            (by show selIds na = selIds nb; exact pub_sel hn)
            (by show na.duressDelay = nb.duressDelay; exact pub_duressDelay hn)
            (by show na.epsilon = nb.epsilon; exact pub_epsilon hn)
            (by show na.combineSlack = nb.combineSlack; exact pub_combineSlack hn)
            (by show na.holdSecs = nb.holdSecs; exact pub_holdSecs hn)
            (by show na.tombstones.map pubTombstone = nb.tombstones.map pubTombstone; exact pub_tombstones hn)
            (by show na.ratchet = nb.ratchet; exact pub_ratchet hn)
            (by show na.unarmedT = nb.unarmedT; exact pub_unarmedT hn)
            (by show na.pendingLog = nb.pendingLog; exact pub_pendingLog hn)
          show (na.carriers.map _).map pubCarrier = (nb.carriers.map _).map pubCarrier
          simp only [List.map_map, Function.comp_def]
          rw [map_comm pubCarrier
              (fun ek => if ek.cid == cid then
                pubCarrier { k with relaySenders := addSender na.id k.relaySenders sender }
                else ek)
              na.carriers _ (fun x _ => by
                by_cases hb : (x.cid == cid) = true
                · simp only [pubCarrier_cid, hb, if_true]
                · simp only [Bool.not_eq_true] at hb
                  simp only [pubCarrier_cid, hb, Bool.false_eq_true, if_false]),
            map_comm pubCarrier
              (fun ek => if ek.cid == cid then
                pubCarrier { k with relaySenders := addSender na.id k.relaySenders sender }
                else ek)
              nb.carriers _ (fun x _ => by
                by_cases hb : (x.cid == cid) = true
                · simp only [pubCarrier_cid, hb, if_true]
                  exact (pubCarrier_admit hf (pub_id hn) sender).symm
                · simp only [Bool.not_eq_true] at hb
                  simp only [pubCarrier_cid, hb, Bool.false_eq_true, if_false]),
            pub_carriers hn]

/-- The fire pass (`DUR-8`, `SPN-38`): the release decision and the partial it queues. -/
theorem firePass_pub {r : Rules} (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb)
    (hia : NodeInv r na na.ratchet) (hib : NodeInv r nb nb.ratchet)
    (hpa : preHorizon r env na = true) (hpb : preHorizon r env nb = true) :
    pubNode r (firePass r env na).1 = pubNode r (firePass r env nb).1 ∧
      (firePass r env na).2 = (firePass r env nb).2 := by
  have hsel : selIds na = selIds nb := pub_sel hn
  have hra := release_factor hcl hdr env na nb hsel (pub_cands hn) (pub_ratchet hn)
    (pub_combineSlack hn) (pub_holdSecs hn) hia hib hpa hpb
  have hrb := release_factor hcl hdr env nb na hsel.symm (pub_cands hn).symm (pub_ratchet hn).symm
    (pub_combineSlack hn).symm (pub_holdSecs hn).symm hib hia hpb hpa
  rw [releaseErased_congr (pub_ratchet hn).symm (pub_combineSlack hn).symm (pub_holdSecs hn).symm] at hrb
  have hguard : (r.poison == .asserted && na.poisoned) = (r.poison == .asserted && nb.poisoned) := by
    rw [pub_poisoned hn]
  simp only [firePass, hguard]
  split
  · refine ⟨?_, rfl⟩
    show pubNode r { na with lockedDown := true } = pubNode r { nb with lockedDown := true }
    exact pubNode_ext (by show na.id = nb.id; exact pub_id hn) (by show na.t = nb.t; exact pub_t hn)
      (by show na.poisoned = nb.poisoned; exact pub_poisoned hn) rfl
      (by show na.carriers.map pubCarrier = nb.carriers.map pubCarrier; exact pub_carriers hn)
      (by show na.cands.map (pubCand r (selIds na)) = nb.cands.map (pubCand r (selIds nb))
          exact pub_cands hn)
      (by show selIds na = selIds nb; exact pub_sel hn)
      (by show na.duressDelay = nb.duressDelay; exact pub_duressDelay hn)
      (by show na.epsilon = nb.epsilon; exact pub_epsilon hn)
      (by show na.combineSlack = nb.combineSlack; exact pub_combineSlack hn)
      (by show na.holdSecs = nb.holdSecs; exact pub_holdSecs hn)
      (by show na.tombstones.map pubTombstone = nb.tombstones.map pubTombstone; exact pub_tombstones hn)
      (by show na.ratchet = nb.ratchet; exact pub_ratchet hn)
      (by show na.unarmedT = nb.unarmedT; exact pub_unarmedT hn)
      (by show na.pendingLog = nb.pendingLog; exact pub_pendingLog hn)
  · constructor
    · show pubNode r { na with cands := (na.cands.map fun c =>
            if due r env na c && releaseAuthorized r na c && !env.withholds c && !env.starves c then
              if c.released then c
              else { c with released := true, track := { c.track with floor := max c.track.floor 1 } }
            else c) }
          = pubNode r { nb with cands := (nb.cands.map fun c =>
            if due r env nb c && releaseAuthorized r nb c && !env.withholds c && !env.starves c then
              if c.released then c
              else { c with released := true, track := { c.track with floor := max c.track.floor 1 } }
            else c) }
      refine pubNode_ext_cands hn (map_pub hn (G := fun ec =>
        if releaseErased r env na (selIds na) (na.armed || nb.armed) ec && !env.withholds ec &&
            !env.starves ec then
          if ec.released then ec
          else { ec with released := true, track := { ec.track with floor := max ec.track.floor 1 } }
        else ec) ?_ ?_)
      · intro c hc
        simp only [hra c hc, withholds_pubCand, starves_pubCand]
        by_cases hq : (releaseErased r env na (selIds na) (na.armed || nb.armed)
            (pubCand r (selIds na) c) && !env.withholds c && !env.starves c) = true
        · rw [if_pos hq, if_pos hq, pubCand_released]
          by_cases hr : c.released = true
          · rw [if_pos hr, if_pos hr]
          · rw [if_neg hr, if_neg hr, pubCand_set_track_released, pubCand_track]
        · rw [if_neg hq, if_neg hq]
      · intro c hc
        simp only [hrb c hc, Bool.or_comm nb.armed na.armed, ← hsel, withholds_pubCand, starves_pubCand]
        by_cases hq : (releaseErased r env na (selIds na) (na.armed || nb.armed)
            (pubCand r (selIds na) c) && !env.withholds c && !env.starves c) = true
        · rw [if_pos hq, if_pos hq, pubCand_released]
          by_cases hr : c.released = true
          · rw [if_pos hr, if_pos hr]
          · rw [if_neg hr, if_neg hr, pubCand_set_track_released, pubCand_track]
        · rw [if_neg hq, if_neg hq]
    · show ((na.cands.filter fun c =>
              due r env na c && releaseAuthorized r na c && !env.withholds c && !env.starves c &&
                !c.released).map
            fun c => Effect.queuePartial (sighash c.tx 0) 0 c.hot c.id)
          = ((nb.cands.filter fun c =>
              due r env nb c && releaseAuthorized r nb c && !env.withholds c && !env.starves c &&
                !c.released).map
            fun c => Effect.queuePartial (sighash c.tx 0) 0 c.hot c.id)
      refine filter_map_pub hn (q := fun ec =>
        releaseErased r env na (selIds na) (na.armed || nb.armed) ec && !env.withholds ec &&
          !env.starves ec && !ec.released)
        (g := fun ec => Effect.queuePartial (sighash ec.tx 0) 0 ec.hot ec.id)
        (fun c hc => by simp [hra c hc, pubCand_released, withholds_pubCand, starves_pubCand]) ?_
        (fun c => by simp [pubCand_tx, pubCand_hot, pubCand_id])
        (fun c => by simp [pubCand_tx, pubCand_hot, pubCand_id])
      intro c hc
      simp [hrb c hc, Bool.or_comm nb.armed na.armed, ← hsel, pubCand_released, withholds_pubCand,
        starves_pubCand]

/-- The ladder pass's release for one candidate as the projection sees it, given whether either run is
armed: `Kernel.ladderAt` with `releaseErased` in place of the due and authorization test. -/
def ladderErased (r : Rules) (env : Env) (n : Node) (sel : List Nat) (anyArmed : Bool) (ec : Cand) :
    Option (Track × List Nat) :=
  if ec.isEscape && !ec.hot && releaseErased r env n sel anyArmed ec then
    (env.ladder.find? (·.1 == ec.id)).map (·.2)
  else none

/-- The ladder pass (`DUR-27`, `SPN-38`): the release states it writes and the rung partials it queues.
Its per-candidate test is the fire pass's due and authorization test (`release_factor`) on an Escape-role
candidate that is not hot, with the step's `Env.ladder`, which both runs share; the release states and
rungs it writes and reads are pin-uniform. -/
theorem ladderPass_pub {r : Rules} (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb)
    (hia : NodeInv r na na.ratchet) (hib : NodeInv r nb nb.ratchet)
    (hpa : preHorizon r env na = true) (hpb : preHorizon r env nb = true) :
    pubNode r (ladderPass r env na).1 = pubNode r (ladderPass r env nb).1 ∧
      (ladderPass r env na).2 = (ladderPass r env nb).2 := by
  have hsel : selIds na = selIds nb := pub_sel hn
  have hra := release_factor hcl hdr env na nb hsel (pub_cands hn) (pub_ratchet hn)
    (pub_combineSlack hn) (pub_holdSecs hn) hia hib hpa hpb
  have hrb := release_factor hcl hdr env nb na hsel.symm (pub_cands hn).symm (pub_ratchet hn).symm
    (pub_combineSlack hn).symm (pub_holdSecs hn).symm hib hia hpb hpa
  rw [releaseErased_congr (pub_ratchet hn).symm (pub_combineSlack hn).symm (pub_holdSecs hn).symm] at hrb
  have hla : ∀ c ∈ na.cands, ladderAt r env na c =
      ladderErased r env na (selIds na) (na.armed || nb.armed) (pubCand r (selIds na) c) := by
    intro c hc
    simp only [ladderAt, ladderErased, hra c hc, pubCand_isEscape, pubCand_hot, pubCand_id]
  have hlb : ∀ c ∈ nb.cands, ladderAt r env nb c =
      ladderErased r env na (selIds na) (na.armed || nb.armed) (pubCand r (selIds nb) c) := by
    intro c hc
    simp only [ladderAt, ladderErased, hrb c hc, Bool.or_comm nb.armed na.armed, ← hsel,
      pubCand_isEscape, pubCand_hot, pubCand_id]
  have hguard : (r.poison == .asserted && na.poisoned) = (r.poison == .asserted && nb.poisoned) := by
    rw [pub_poisoned hn]
  simp only [ladderPass, hguard]
  split
  · refine ⟨?_, rfl⟩
    show pubNode r { na with lockedDown := true } = pubNode r { nb with lockedDown := true }
    exact pubNode_ext (by show na.id = nb.id; exact pub_id hn) (by show na.t = nb.t; exact pub_t hn)
      (by show na.poisoned = nb.poisoned; exact pub_poisoned hn) rfl
      (by show na.carriers.map pubCarrier = nb.carriers.map pubCarrier; exact pub_carriers hn)
      (by show na.cands.map (pubCand r (selIds na)) = nb.cands.map (pubCand r (selIds nb))
          exact pub_cands hn)
      (by show selIds na = selIds nb; exact pub_sel hn)
      (by show na.duressDelay = nb.duressDelay; exact pub_duressDelay hn)
      (by show na.epsilon = nb.epsilon; exact pub_epsilon hn)
      (by show na.combineSlack = nb.combineSlack; exact pub_combineSlack hn)
      (by show na.holdSecs = nb.holdSecs; exact pub_holdSecs hn)
      (by show na.tombstones.map pubTombstone = nb.tombstones.map pubTombstone; exact pub_tombstones hn)
      (by show na.ratchet = nb.ratchet; exact pub_ratchet hn)
      (by show na.unarmedT = nb.unarmedT; exact pub_unarmedT hn)
      (by show na.pendingLog = nb.pendingLog; exact pub_pendingLog hn)
  · constructor
    · let L := ladderErased r env na (selIds na) (na.armed || nb.armed)
      refine pubNode_ext_cands hn (map_pub hn (G := fun ec =>
        { ec with track := ((L ec).map (·.1)).getD ec.track,
                  released := ec.released || (((L ec).map (·.2)).getD []).contains 0 }) ?_ ?_)
      · intro c hc
        rw [pubCand_set_track_released, hla c hc]; simp only [pubCand_track, pubCand_released]; rfl
      · intro c hc
        rw [pubCand_set_track_released, hlb c hc]; simp only [pubCand_track, pubCand_released]; rfl
    · let g : Cand → List Effect := fun ec =>
        baseEffects ec (((ladderErased r env na (selIds na) (na.armed || nb.armed) ec).map (·.2)).getD []) ++
          rungEffects ec (((ladderErased r env na (selIds na) (na.armed || nb.armed) ec).map (·.2)).getD [])
      simp only [List.flatMap_def]
      rw [map_comm (pubCand r (selIds na)) g na.cands _ (fun c hc => by
            simp only [g, ← hla c hc, rungEffects_pubCand, baseEffects_pubCand]),
        map_comm (pubCand r (selIds nb)) g nb.cands _ (fun c hc => by
            simp only [g, ← hlb c hc, rungEffects_pubCand, baseEffects_pubCand]),
        pub_cands hn]

/-- `SPN-39`'s package test, with `DUR-29`'s Escape half of the re-authorization. The quorum it
reads is this node's possession — `released` and the held set, both of them pin-uniform
(`pubCand_released`, `pubCand_held`) — and not the world's exposure, so no hypothesis on the
exposure is needed. -/
theorem packageAccepted_pub {r : Rules} (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) {env : Env} {wa wb : World}
    (hn : pubNode r wa.node = pubNode r wb.node)
    (hia : NodeInv r wa.node wa.node.ratchet) (hib : NodeInv r wb.node wb.node.ratchet)
    (hpa : preHorizon r env wa.node = true) (hpb : preHorizon r env wb.node = true) (cid : Nat) :
    pubNode r (packageAccepted r env wa cid) = pubNode r (packageAccepted r env wb cid) := by
  have hsel : selIds wa.node = selIds wb.node := pub_sel hn
  have hra := release_factor hcl hdr env wa.node wb.node hsel (pub_cands hn) (pub_ratchet hn)
    (pub_combineSlack hn) (pub_holdSecs hn) hia hib hpa hpb
  have hrb := release_factor hcl hdr env wb.node wa.node hsel.symm (pub_cands hn).symm
    (pub_ratchet hn).symm (pub_combineSlack hn).symm (pub_holdSecs hn).symm hib hia hpb hpa
  rw [releaseErased_congr (pub_ratchet hn).symm (pub_combineSlack hn).symm (pub_holdSecs hn).symm] at hrb
  refine pubNode_ext_cands hn (map_pub hn (G := fun ec =>
    if ec.id == cid && releaseErased r env wa.node (selIds wa.node) (wa.node.armed || wb.node.armed) ec
        && ec.released && heldQuorum wa.node.t ec then { ec with packageOk := true } else ec) ?_ ?_)
  · intro c hc
    have hp : (c.id == cid && due r env wa.node c && releaseAuthorized r wa.node c && c.released
          && heldQuorum wa.node.t c)
        = ((pubCand r (selIds wa.node) c).id == cid
            && releaseErased r env wa.node (selIds wa.node) (wa.node.armed || wb.node.armed)
              (pubCand r (selIds wa.node) c)
            && (pubCand r (selIds wa.node) c).released
            && heldQuorum wa.node.t (pubCand r (selIds wa.node) c)) := by
      simp [Bool.and_assoc, hra c hc, pubCand_id, pubCand_released, heldQuorum, pubCand_held]
    simp only [hp]
    by_cases hq : ((pubCand r (selIds wa.node) c).id == cid
        && releaseErased r env wa.node (selIds wa.node) (wa.node.armed || wb.node.armed)
          (pubCand r (selIds wa.node) c)
        && (pubCand r (selIds wa.node) c).released
        && heldQuorum wa.node.t (pubCand r (selIds wa.node) c)) = true
    · rw [if_pos hq, if_pos hq]; exact pubCand_set_packageOk _ c
    · rw [if_neg hq, if_neg hq]
  · intro c hc
    have hp : (c.id == cid && due r env wb.node c && releaseAuthorized r wb.node c && c.released
          && heldQuorum wb.node.t c)
        = ((pubCand r (selIds wb.node) c).id == cid
            && releaseErased r env wa.node (selIds wa.node) (wa.node.armed || wb.node.armed)
              (pubCand r (selIds wb.node) c)
            && (pubCand r (selIds wb.node) c).released
            && heldQuorum wa.node.t (pubCand r (selIds wb.node) c)) := by
      simp [Bool.and_assoc, hrb c hc, pubCand_id, pubCand_released, heldQuorum, pubCand_held,
        Bool.or_comm wb.node.armed wa.node.armed, ← hsel, pub_t hn]
    simp only [hp]
    by_cases hq : ((pubCand r (selIds wb.node) c).id == cid
        && releaseErased r env wa.node (selIds wa.node) (wa.node.armed || wb.node.armed)
          (pubCand r (selIds wb.node) c)
        && (pubCand r (selIds wb.node) c).released
        && heldQuorum wa.node.t (pubCand r (selIds wb.node) c)) = true
    · rw [if_pos hq, if_pos hq]; exact pubCand_set_packageOk _ c
    · rw [if_neg hq, if_neg hq]

/-- Candidate lookup, the input and message guard and held insertion all survive the projection.
The same `Input.pinless` partial is used in both runs. -/
theorem receivePartial_pub {na nb : Node} (hn : pubNode r na = pubNode r nb)
    (msg : Sighash) (input signer cid : Nat) :
    pubNode r (receivePartial na msg input signer cid)
      = pubNode r (receivePartial nb msg input signer cid) := by
  simp only [receivePartial]
  apply pubNode_ext_cands hn
  apply map_pub hn (G := fun c => if c.id == cid && input == 0 && msg == sighash c.tx 0 then
    { c with heldSigners := addHeld c.heldSigners signer } else c)
  all_goals
    intro c _
    simp only [pubCand_id, pubCand_tx, pubCand_held]
    split
    · simpa only [pubCand_id, pubCand_tx] using pubCand_set_held _ c (addHeld c.heldSigners signer)
    · rfl

theorem find?_cands_pub {x y : Node} (h : pubNode r x = pubNode r y) (cid : Nat) :
    (x.cands.find? (·.id == cid)).map (pubCand r (selIds x))
      = (y.cands.find? (·.id == cid)).map (pubCand r (selIds y)) := by
  rw [find?_comm (pubCand r (selIds x)) (fun c => c.id == cid) x.cands (fun c => c.id == cid)
        (fun c _ => by simp [pubCand_id]),
      find?_comm (pubCand r (selIds y)) (fun c => c.id == cid) y.cands (fun c => c.id == cid)
        (fun c _ => by simp [pubCand_id]), pub_cands h]

/-- `DUR-29`'s linearization point: the re-authorization immediately before the send, and the
broadcast it emits. -/
theorem send_pub {r : Rules} (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb)
    (hia : NodeInv r na na.ratchet) (hib : NodeInv r nb nb.ratchet)
    (hpa : preHorizon r env na = true) (hpb : preHorizon r env nb = true) (cid : Nat) :
    pubNode r (send r env na cid).1 = pubNode r (send r env nb cid).1 ∧
      (send r env na cid).2 = (send r env nb cid).2 := by
  have hsel : selIds na = selIds nb := pub_sel hn
  have hra := release_factor hcl hdr env na nb hsel (pub_cands hn) (pub_ratchet hn)
    (pub_combineSlack hn) (pub_holdSecs hn) hia hib hpa hpb
  have hrb := release_factor hcl hdr env nb na hsel.symm (pub_cands hn).symm (pub_ratchet hn).symm
    (pub_combineSlack hn).symm (pub_holdSecs hn).symm hib hia hpb hpa
  rw [releaseErased_congr (pub_ratchet hn).symm (pub_combineSlack hn).symm (pub_holdSecs hn).symm] at hrb
  have hf := find?_cands_pub hn cid
  cases hx : na.cands.find? (·.id == cid) with
  | none =>
    cases hy : nb.cands.find? (·.id == cid) with
    | none => simp only [send, hx, hy]; exact ⟨hn, trivial⟩
    | some c' => rw [hx, hy] at hf; simp at hf
  | some c =>
    cases hy : nb.cands.find? (·.id == cid) with
    | none => rw [hx, hy] at hf; simp at hf
    | some c' =>
      rw [hx, hy] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      have hca : c ∈ na.cands := List.mem_of_find?_eq_some hx
      have hcb : c' ∈ nb.cands := List.mem_of_find?_eq_some hy
      have hpk : c.packageOk = c'.packageOk := by
        rw [← pubCand_packageOk (selIds na) c, ← pubCand_packageOk (selIds nb) c', hf]
      have hrel : (due r env na c && releaseAuthorized r na c)
          = (due r env nb c' && releaseAuthorized r nb c') := by
        rw [hra c hca, hrb c' hcb, hf, hsel, Bool.or_comm nb.armed na.armed]
      have hgo : (c.packageOk && (r.reauth == .beforeAssembly || (due r env na c && releaseAuthorized r na c)))
          = (c'.packageOk && (r.reauth == .beforeAssembly
              || (due r env nb c' && releaseAuthorized r nb c'))) := by
        rw [hpk, hrel]
      have htx : c.tx = c'.tx := by
        rw [← pubCand_tx (selIds na) c, ← pubCand_tx (selIds nb) c', hf]
      simp only [send, hx, hy, hgo, htx]
      refine ⟨pubNode_ext_cands hn (map_pub hn (G := fun ec =>
        if ec.id == cid then
          { ec with packageOk := false, broadcast := ec.broadcast
            || (c'.packageOk && (r.reauth == .beforeAssembly
                || (due r env nb c' && releaseAuthorized r nb c'))) } else ec) ?_ ?_), trivial⟩
      · intro d hd
        simp only []
        by_cases hb : (d.id == cid) = true
        · rw [if_pos hb, if_pos (by rw [pubCand_id]; exact hb)]
          exact pubCand_set_send _ d _
        · simp only [Bool.not_eq_true] at hb
          rw [if_neg (by simp [hb]), if_neg (by rw [pubCand_id]; simp [hb])]
      · intro d hd
        simp only []
        by_cases hb : (d.id == cid) = true
        · rw [if_pos hb, if_pos (by rw [pubCand_id]; exact hb)]
          exact pubCand_set_send _ d _
        · simp only [Bool.not_eq_true] at hb
          rw [if_neg (by simp [hb]), if_neg (by rw [pubCand_id]; simp [hb])]

theorem conflicts_pub (sel : List Nat) (tx : Tx) (c : Cand) :
    conflicts tx (pubCand r sel c) = conflicts tx c := by simp [conflicts, pubCand_tx]

/-- `SPN-33`'s settlement: the chain view is an input held equal. -/
theorem settle_pub {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb) (tx : Tx) :
    pubNode r (settle env na tx) = pubNode r (settle env nb tx) := by
  simp only [settle]
  split
  · exact hn
  · refine pubNode_ext_cands_log hn (map_pub hn (G := fun ec =>
      if ec.tx.id == tx.id then { ec with settled := true }
      else if ec.hot && conflicts tx ec then { ec with terminal := true } else ec) ?_ ?_)
      (by rw [pub_pendingLog hn]) <;>
    · intro c hc
      simp only [pubCand_tx, pubCand_hot, conflicts_pub]
      by_cases h1 : (c.tx.id == tx.id) = true
      · simp only [h1, ↓reduceIte]
        rw [pubCand_set_settled]
        simp [pubCand_tx, pubCand_hot]
      · simp only [Bool.not_eq_true] at h1
        by_cases h2 : (c.hot && conflicts tx c) = true
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          rw [pubCand_set_terminal]
          simp [pubCand_tx, pubCand_hot]
        · simp only [Bool.not_eq_true] at h2
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- `DUR-36`: "a claw-back records no intent and reads no arm state". Its ingress reads the Lockdown
latch, the resident ids, this node's id and `combine_slack_secs`, all of which the projection keeps,
so two runs with one projection before it have one after it. -/
@[req "DUR-36"]
theorem clawback_pub {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb) (c : Cand) :
    pubNode r (clawback env na c) = pubNode r (clawback env nb c) := by
  have hany : na.cands.any (·.id == c.id) = nb.cands.any (·.id == c.id) :=
    cands_any_pub' hn _ (fun sel d => by simp [pubCand_id])
  have hg : (na.lockedDown || na.cands.any (·.id == c.id)) =
      (nb.lockedDown || nb.cands.any (·.id == c.id)) := by rw [pub_lockedDown hn, hany]
  unfold clawback
  by_cases ha : (na.lockedDown || na.cands.any (·.id == c.id)) = true
  · rw [if_pos ha, if_pos (hg ▸ ha)]; exact hn
  · rw [if_neg ha, if_neg (hg ▸ ha)]
    refine pubNode_ext_cands hn ?_
    rw [pub_id hn, pub_combineSlack hn, List.map_cons, List.map_cons, pub_cands hn, pub_sel hn]

/-- `SPN-41`'s exemption through the projection. A selected Escape's installed window closes at
its own run's `T + combine_slack_secs` (`NodeInv.selWin`), which the projection erases; what it
keeps is that the window is installed, and `selOpen` stands for whether that close is still ahead.
Off the candidates a selected entry acts on the window is the projection's own. -/
def exemptPub (r : Rules) (env : Env) (sel : List Nat) (selOpen : Bool) (ec : Cand) : Bool :=
  !ec.broadcast && ec.isEscape &&
    (match ec.windowClose with
     | some wc => if selEsc r sel ec then selOpen else env.eff.atOrBefore wc
     | none => false)

/-- On one run inside its horizon, whether a selected Escape's installed window is still open is
read off `unarmedT`, which the projection keeps: an unarmed node's `T` is `unarmedT`, and an armed
node inside its horizon is strictly before its `T`, which is at or below `unarmedT`, so every
installed window is open on both readings. -/
theorem exemptEscape_factor {r : Rules} (hdr : r.driverTime = .ratchet) {env : Env} {n : Node}
    {L : Effective} (hi : NodeInv r n L) (hp : preHorizon r env n = true) :
    ∀ e ∈ n.cands, exemptEscape env e =
      exemptPub r env (selIds n) (env.eff.atOrBefore (n.unarmedT.plus n.combineSlack))
        (pubCand r (selIds n) e) := by
  have hclose : env.eff.atOrBefore (n.T.plus n.combineSlack) =
      env.eff.atOrBefore (n.unarmedT.plus n.combineSlack) := by
    cases ha : n.armed with
    | false => rw [hi.unarmed.1 ha]
    | true =>
      have hT := (Effective.deadlineReached_latest (preHorizon_below hdr hp ha)).2
      rw [Effective.atOrBefore_plus_of_not_reached _ hT,
        Effective.atOrBefore_plus_of_not_reached _
          (Effective.not_reached_of_atOrBefore hT (hi.unarmed.2 ha))]
  intro e he
  rw [exemptPub, pubCand_isEscape, selEsc_pubCand]
  by_cases hs : selEsc r (selIds n) e = true
  · obtain ⟨hw, _⟩ := hi.selWin e he hs
    rcases hw with hw | hw
    · simp [exemptEscape, pubCand, hs, hw]
    · simp [exemptEscape, pubCand, hs, hw, hclose]
  · simp only [Bool.not_eq_true] at hs
    simp only [exemptEscape, pubCand, hs, Bool.false_eq_true, if_false]
    cases e.windowClose <;> rfl

/-- `BtcPolicy.Kernel.prune`'s removal conjunct never removes a selected Escape or its pair inside
the concealment horizon, on either run: on a node whose `DUR-10` `active` bit is clear it is false outright, and
on an armed node the horizon puts `max(ratchet, effective)` strictly below `T`, so effective time
is at or before `T + combine_slack_secs`. It reads the selected set nowhere, so the condition is
false before the candidate it would remove is consulted. -/
@[req "SPN-41"]
theorem removal_false_preHorizon {r : Rules} (hdr : r.driverTime = .ratchet) {env : Env}
    {n : Node} (hp : preHorizon r env n = true) :
    (n.armed && !env.eff.atOrBefore (n.T.plus n.combineSlack)) = false := by
  cases ha : n.armed with
  | false => rfl
  | true =>
    have hT := (Effective.deadlineReached_latest (preHorizon_below hdr hp ha)).2
    simp [Effective.atOrBefore_plus_of_not_reached _ hT]

/-- `SPN-41`'s pruning: a comparison against a candidate's own expiry, and the exemption of an
Escape whose window has not closed, with its pair. The exemption reads the window `T` wrote, which
inside each run's horizon is read off `unarmedT`, so it is pin-uniform where the walk uses it:
`SPN-41`'s "the exemption is granted to the normal PIN's inert slot too". `BtcPolicy.Kernel.prune`'s
removal conjunct, the one that reads the arm bit and removes every selected Escape and its pair, is false on both runs
inside the horizon (`removal_false_preHorizon`), so on both the keep test is the expiry-or-exemption
test alone: a candidate stays if its expiry has not passed or if an exempt Escape shares its pair.
The pass also prunes the pending log at expiry, reading only the log and the effective sample, and
the projection carries the log whole. -/
theorem prune_pub {r : Rules} (hdr : r.driverTime = .ratchet) {env : Env} {na nb : Node}
    (hn : pubNode r na = pubNode r nb) {La Lb : Effective} (hia : NodeInv r na La) (hib : NodeInv r nb Lb)
    (hpa : preHorizon r env na = true) (hpb : preHorizon r env nb = true) :
    pubNode r (prune env na) = pubNode r (prune env nb) := by
  have hsel := pub_sel hn
  let Q : Cand → Bool := fun ec => env.eff.atOrBefore ec.expiry ||
    (na.cands.map (pubCand r (selIds na))).any fun ee =>
      ee.pair == ec.pair &&
        exemptPub r env (selIds na) (env.eff.atOrBefore (na.unarmedT.plus na.combineSlack)) ee
  have keep : ∀ (n : Node) (L : Effective), NodeInv r n L → preHorizon r env n = true →
      selIds n = selIds na →
      n.cands.map (pubCand r (selIds n)) = na.cands.map (pubCand r (selIds na)) →
      n.unarmedT = na.unarmedT → n.combineSlack = na.combineSlack →
      ∀ c ∈ n.cands, (env.eff.atOrBefore c.expiry ||
        n.cands.any fun e => e.pair == c.pair && exemptEscape env e) = Q (pubCand r (selIds n) c) := by
    intro n L hi hp hs hm hu hcs c _
    simp only [Q, pubCand_expiry]
    congr 1
    rw [any_comm (pubCand r (selIds n))
        (fun ee => ee.pair == (pubCand r (selIds n) c).pair &&
          exemptPub r env (selIds n) (env.eff.atOrBefore (n.unarmedT.plus n.combineSlack)) ee)
        n.cands _ (fun e he => by simp only [exemptEscape_factor hdr hi hp e he, pubCand_pair]),
      hm, hs, hu, hcs]
  refine pubNode_ext_cands_log hn ?_ (by rw [pub_pendingLog hn])
  show (na.cands.filter _).map (pubCand r (selIds na)) = (nb.cands.filter _).map (pubCand r (selIds nb))
  simp only [removal_false_preHorizon hdr hpa, removal_false_preHorizon hdr hpb, Bool.false_and,
    Bool.not_false, Bool.and_true]
  rw [filter_comm (pubCand r (selIds na)) Q na.cands _ (keep na La hia hpa rfl rfl rfl rfl),
    filter_comm (pubCand r (selIds nb)) Q nb.cands _
      (keep nb Lb hib hpb hsel.symm (pub_cands hn).symm (pub_unarmedT hn).symm
        (pub_combineSlack hn).symm),
    pub_cands hn]

/-- `NCH-40` (3)'s retirement driver. -/
theorem tick_pub {r : Rules} {env : Env} {na nb : Node} (hn : pubNode r na = pubNode r nb) :
    pubNode r (tick r env na) = pubNode r (tick r env nb) := by
  have live : (na.carriers.filter (carrierRetained r env)).map pubCarrier =
      (nb.carriers.filter (carrierRetained r env)).map pubCarrier := by
    rw [filter_comm pubCarrier (carrierRetained r env) na.carriers (carrierRetained r env)
        (fun _ _ => rfl),
      filter_comm pubCarrier (carrierRetained r env) nb.carriers (carrierRetained r env)
        (fun _ _ => rfl), pub_carriers hn]
  have dead : ((na.carriers.filter fun k => !carrierRetained r env k).map Carrier.tombstone).map pubTombstone =
      ((nb.carriers.filter fun k => !carrierRetained r env k).map Carrier.tombstone).map pubTombstone := by
    have hfilter : (na.carriers.filter fun k => !carrierRetained r env k).map pubCarrier =
        (nb.carriers.filter fun k => !carrierRetained r env k).map pubCarrier := by
      rw [filter_comm pubCarrier (fun k => !carrierRetained r env k) na.carriers
          (fun k => !carrierRetained r env k) (fun _ _ => rfl),
        filter_comm pubCarrier (fun k => !carrierRetained r env k) nb.carriers
          (fun k => !carrierRetained r env k) (fun _ _ => rfl), pub_carriers hn]
    simpa [List.map_map, Function.comp_def, pubTombstone, pubCarrier, Carrier.tombstone]
      using congrArg (List.map Carrier.tombstone) hfilter
  apply pubNode_ext (x := tick r env na) (y := tick r env nb)
    (pub_id (x := na) (y := nb) hn) (pub_t (x := na) (y := nb) hn) (pub_poisoned (x := na) (y := nb) hn) (pub_lockedDown (x := na) (y := nb) hn)
    live (pub_cands (x := na) (y := nb) hn) (pub_sel (x := na) (y := nb) hn) (pub_duressDelay (x := na) (y := nb) hn) (pub_epsilon (x := na) (y := nb) hn) (pub_combineSlack (x := na) (y := nb) hn)
    (pub_holdSecs (x := na) (y := nb) hn) _ (pub_ratchet (x := na) (y := nb) hn) (pub_unarmedT (x := na) (y := nb) hn)
    (pub_pendingLog (x := na) (y := nb) hn)
  change ((na.tombstones ++ _).filter (Tombstone.retained env)).map pubTombstone =
    ((nb.tombstones ++ _).filter (Tombstone.retained env)).map pubTombstone
  rw [filter_comm pubTombstone (Tombstone.retained env) _ (Tombstone.retained env) (fun _ _ => rfl),
    filter_comm pubTombstone (Tombstone.retained env) _ (Tombstone.retained env) (fun _ _ => rfl),
    List.map_append, List.map_append, pub_tombstones hn, dead]

/-- One kernel step of each run: the node projection, the exposure history and the effects. -/
theorem step_pub {r : Rules} (ht : r.traversal = .always) (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) {env : Env} {wa wb : World}
    (hn : pubNode r wa.node = pubNode r wb.node) (hx : wa.exposure = wb.exposure)
    (hia : NodeInv r wa.node wa.node.ratchet) (hib : NodeInv r wb.node wb.node.ratchet)
    (hpa : preHorizon r env wa.node = true) (hpb : preHorizon r env wb.node = true)
    (i : Input) (tbl₀ tbl₁ : Enrolment) :
    pubNode r (step r env wa (i.event tbl₀)).1.node = pubNode r (step r env wb (i.event tbl₁)).1.node ∧
      (step r env wa (i.event tbl₀)).1.exposure = (step r env wb (i.event tbl₁)).1.exposure ∧
      (step r env wa (i.event tbl₀)).2 = (step r env wb (i.event tbl₁)).2 := by
  cases i with
  | request cid pin E sp es =>
    exact ⟨accept_pub ht env hn cid (tbl₀ pin) (tbl₁ pin) E sp es, hx, rfl⟩
  | refusal cid pin E pair code =>
    exact ⟨refuse_pub env hn cid (tbl₀ pin) (tbl₁ pin) E pair (code == .HISTORY_CAPACITY), hx, rfl⟩
  | pinless e =>
    cases e with
    | accept cid d E sp es => exact ⟨accept_pub ht env hn cid d d E sp es, hx, rfl⟩
    | refuse cid d E pair code =>
      exact ⟨refuse_pub env hn cid d d E pair (code == .HISTORY_CAPACITY), hx, rfl⟩
    | receipt cid s => exact ⟨receipt_pub hn cid s, hx, rfl⟩
    | firePass =>
      obtain ⟨h1, h2⟩ := firePass_pub (r := r) (env := env) hcl hdr hn hia hib hpa hpb
      refine ⟨h1, ?_, h2⟩
      simp only [Input.event, step]
      rw [hx, h2, pub_id hn]
    | packageAccepted c => exact ⟨packageAccepted_pub hcl hdr hn hia hib hpa hpb c, hx, rfl⟩
    | ladderPass =>
      obtain ⟨h1, h2⟩ := ladderPass_pub (r := r) (env := env) hcl hdr hn hia hib hpa hpb
      refine ⟨h1, ?_, h2⟩
      simp only [Input.event, step]
      rw [hx, h2, pub_id hn]
    | send c =>
      obtain ⟨h1, h2⟩ := send_pub hcl hdr hn hia hib hpa hpb c
      exact ⟨h1, hx, h2⟩
    | settle tx => exact ⟨settle_pub hn tx, hx, rfl⟩
    | clawback c => exact ⟨clawback_pub hn c, hx, rfl⟩
    | prune => exact ⟨prune_pub hdr hn hia hib hpa hpb, hx, rfl⟩
    | tick => exact ⟨tick_pub hn, hx, rfl⟩
    | panic =>
      refine ⟨?_, hx, rfl⟩
      show pubNode r { wa.node with poisoned := true } = pubNode r { wb.node with poisoned := true }
      exact pubNode_ext (by show wa.node.id = wb.node.id; exact pub_id hn)
        (by show wa.node.t = wb.node.t; exact pub_t hn) rfl
        (by show wa.node.lockedDown = wb.node.lockedDown; exact pub_lockedDown hn)
        (by show wa.node.carriers.map pubCarrier = wb.node.carriers.map pubCarrier
            exact pub_carriers hn)
        (by show wa.node.cands.map (pubCand r (selIds wa.node))
              = wb.node.cands.map (pubCand r (selIds wb.node))
            exact pub_cands hn)
        (by show selIds wa.node = selIds wb.node; exact pub_sel hn)
        (by show wa.node.duressDelay = wb.node.duressDelay; exact pub_duressDelay hn)
        (by show wa.node.epsilon = wb.node.epsilon; exact pub_epsilon hn)
        (by show wa.node.combineSlack = wb.node.combineSlack; exact pub_combineSlack hn)
        (by show wa.node.holdSecs = wb.node.holdSecs; exact pub_holdSecs hn)
        (by show wa.node.tombstones.map pubTombstone = wb.node.tombstones.map pubTombstone; exact pub_tombstones hn)
        (by show wa.node.ratchet = wb.node.ratchet; exact pub_ratchet hn)
        (by show wa.node.unarmedT = wb.node.unarmedT; exact pub_unarmedT hn)
        (by show wa.node.pendingLog = wb.node.pendingLog; exact pub_pendingLog hn)
    | receivePartial m j sg c =>
      refine ⟨receivePartial_pub hn m j sg c, ?_, rfl⟩
      simp only [Input.event, step]
      rw [hx]
    | adversaryExposes m j sg c =>
      refine ⟨hn, ?_, rfl⟩
      simp only [Input.event, step]
      rw [hx]

/-! ## The Hot ledger is one ledger between the two runs

`POL-21`: "The duress freeze MUST NOT touch the ledger because a refund that happened only under duress
would be the timing signal `DUR-1` forbids". Every ledger transition reads the candidate's
commitment id, its exposure flags and its settlement flags, and none of them is the overlay's. -/

theorem cands_any_pub {x y : Node} (h : pubNode r x = pubNode r y) (p : Cand → Bool)
    (hp : ∀ c, p c = p (pubCand r (selIds x) c)) (hp' : ∀ c, p c = p (pubCand r (selIds y) c)) :
    x.cands.any p = y.cands.any p := by
  rw [any_comm (pubCand r (selIds x)) p x.cands p (fun c _ => hp c),
    any_comm (pubCand r (selIds y)) p y.cands p (fun c _ => hp' c), pub_cands h]

@[req "POL-21"]
theorem markExposed_pub {x y : Node} (h : pubNode r x = pubNode r y) (l : Ledger) :
    markExposed x l = markExposed y l := by
  unfold markExposed
  refine congrArg (List.map · l) (funext fun row => ?_)
  rw [cands_any_pub h (fun c => c.id == row.cid && (c.released || c.broadcast))
    (fun c => by simp [pubCand_id, pubCand_released, pubCand_broadcast])
    (fun c => by simp [pubCand_id, pubCand_released, pubCand_broadcast])]

theorem refundOnSettlement_pub {x y : Node} (h : pubNode r x = pubNode r y) (l : Ledger) :
    refundOnSettlement x l = refundOnSettlement y l := by
  unfold refundOnSettlement
  refine congrArg (List.filter · l) (funext fun row => ?_)
  rw [cands_any_pub h (fun c => c.id == row.cid && (c.settled || c.terminal))
    (fun c => by simp [pubCand_id, pubCand_settled, pubCand_terminal])
    (fun c => by simp [pubCand_id, pubCand_settled, pubCand_terminal])]

/-- Whether the request was accepted is read off the Carriers' local acceptance status, which the
projection keeps: `POL-19`'s release persists, and `POL-18`'s reservation is placed, in both runs
or in neither. -/
theorem admitted_pub {ba bb aa ab : World}
    (hb : pubNode r ba.node = pubNode r bb.node) (ha : pubNode r aa.node = pubNode r ab.node)
    (i : Input) (tbl₀ tbl₁ : Enrolment) :
    admitted ba aa (i.event tbl₀) = admitted bb ab (i.event tbl₁) := by
  have hcar : ∀ cid : Nat, ba.node.carriers.any (·.cid == cid) = bb.node.carriers.any (·.cid == cid) :=
    fun cid => carriers_any_pub hb _ (fun _ => rfl)
  have hac : ∀ cid, aa.node.carriers.any (fun k => k.cid == cid && k.accepted) =
      ab.node.carriers.any (fun k => k.cid == cid && k.accepted) :=
    fun cid => carriers_any_pub ha _ (fun _ => rfl)
  cases i with
  | request cid pin E sp es => simp only [Input.event, admitted, hac cid, hcar cid]
  | refusal cid pin E pair code => rfl
  | pinless e =>
    cases e with
    | accept cid d E sp es => simp only [Input.event, admitted, hac cid, hcar cid]
    | _ => rfl

/-- `POL-19`'s release is evaluated at the same steps in both runs: a hot request's class is the
request's own. -/
theorem checked_pin (g : Release) (env : Env) (window : Secs) (l : Ledger) (i : Input)
    (tbl₀ tbl₁ : Enrolment) :
    checked g env window l (i.event tbl₀) = checked g env window l (i.event tbl₁) := by
  cases i <;> rfl

theorem afterEvent_pub (g : Guards) {env : Env} {ba bb aa ab : World}
    (hb : pubNode r ba.node = pubNode r bb.node) (ha : pubNode r aa.node = pubNode r ab.node)
    (i : Input) (tbl₀ tbl₁ : Enrolment) (l : Ledger) :
    afterEvent g env ba aa (i.event tbl₀) l = afterEvent g env bb ab (i.event tbl₁) l := by
  have hadm := admitted_pub hb ha i tbl₀ tbl₁
  have hres : ∀ (sp₀ sp₁ : Cand), sp₀ = sp₁ → ∀ (b : Bool) (b' : Bool), b = b' →
      (if b then reserve l sp₀ env.mono else l) = (if b' then reserve l sp₁ env.mono else l) := by
    intro _ _ h _ _ h'; subst h; subst h'; rfl
  cases i with
  | request cid pin E sp es => exact hres sp sp rfl _ _ hadm
  | refusal cid pin E pair code => rfl
  | pinless e =>
    cases e with
    | accept cid d E sp es => exact hres sp sp rfl _ _ hadm
    | prune =>
      show refundAtPrune g.refund env aa.node l = refundAtPrune g.refund env ab.node l
      unfold refundAtPrune
      refine congrArg (List.filter · l) (funext fun row => ?_)
      rw [cands_any_pub ha (fun c => c.id == row.cid) (fun c => by simp [pubCand_id])
        (fun c => by simp [pubCand_id])]
    | settle tx =>
      show (match g.settlement with
          | .retainOnMempool => l | .refundOnAnySettlement => refundOnSettlement aa.node l) =
        (match g.settlement with
          | .retainOnMempool => l | .refundOnAnySettlement => refundOnSettlement ab.node l)
      cases g.settlement with
      | retainOnMempool => rfl
      | refundOnAnySettlement => exact refundOnSettlement_pub ha l
    | refuse cid d E pair code | receipt cid s | firePass | ladderPass | packageAccepted c | send c | tick | panic
    | adversaryExposes m j sg c | receivePartial m j sg c | clawback _ => rfl

/-- `POL-16`'s admission check reads the ledger as `POL-19`'s release leaves it at that check
(`Ledger.checked`) and the spend, and no overlay field. -/
@[req "POL-16"]
theorem refusedByBudget_pin (cfg : Config) (l : Ledger) (i : Input) (tbl₀ tbl₁ : Enrolment) :
    refusedByBudget cfg l (i.event tbl₀) = refusedByBudget cfg l (i.event tbl₁) := by
  cases i with
  | request cid pin E sp es => rfl
  | refusal cid pin E pair code => rfl
  | pinless e => rfl

/-- One composed step of each run (`Ledger.sysStep`): the coupling and the effects. -/
theorem sysStep_coupled {g : Guards} {cfg : Config} {r : Rules} (ht : r.traversal = .always)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    {env : Env} {a b : Sys} (hc : Coupled r a b)
    (hia : NodeInv r a.world.node a.world.node.ratchet) (hib : NodeInv r b.world.node b.world.node.ratchet)
    (hpa : preHorizon r env a.world.node = true) (hpb : preHorizon r env b.world.node = true)
    (i : Input) (tbl₀ tbl₁ : Enrolment) :
    Coupled r (sysStep g cfg r env a (i.event tbl₀)).1 (sysStep g cfg r env b (i.event tbl₁)).1 ∧
      (sysStep g cfg r env a (i.event tbl₀)).2 = (sysStep g cfg r env b (i.event tbl₁)).2 := by
  obtain ⟨hnode, hexp, hled⟩ := hc
  obtain ⟨h1, h2, h3⟩ := step_pub ht hcl hdr hnode hexp hia hib hpa hpb i tbl₀ tbl₁
  simp only [sysStep, hled, checked_pin g.release env cfg.window b.led i tbl₀ tbl₁,
    refusedByBudget_pin cfg (checked g.release env cfg.window b.led (i.event tbl₁)) i tbl₀ tbl₁]
  split
  · refine ⟨⟨?_, hexp, markExposed_pub hnode _⟩, rfl⟩
    cases i with
    | request cid pin E sp es => exact refuse_pub env hnode cid (tbl₀ pin) (tbl₁ pin) E _
    | refusal cid pin E pair code => exact hnode
    | pinless e =>
      cases e <;> try exact hnode
      exact refuse_pub env hnode _ _ _ _ _
  · refine ⟨⟨h1, h2, ?_⟩, h3⟩
    rw [admitted_pub hnode h1 i tbl₀ tbl₁, afterEvent_pub g hnode h1 i tbl₀ tbl₁, markExposed_pub h1]

/-! ## The invariant is preserved, event by event

One run at a time: `NodeInv` is a property of a node and needs no coupling. `frozen` is the clause
`Kernel.Inv` states; the others are this module's own. -/

/-- A step that leaves the overlay alone and carries every candidate's identity, class, freeze
bit and window forward: `SPN-33`'s settlement marks, `SPN-38`'s release bookkeeping, `SPN-39`'s
package flag and `SPN-41`'s pruning are all of this shape, and a broadcast only ever turns on. -/
theorem inv_frame {n n' : Node} {now : Effective} (hi : NodeInv r n now) (harm : n'.armed = n.armed)
    (hsw : n'.sweepActive = n.sweepActive) (hT : n'.T = n.T) (hsel : n'.selected = n.selected)
    (heps : n'.epsilon = n.epsilon) (hcs : n'.combineSlack = n.combineSlack)
    (hu : n'.unarmedT = n.unarmedT) (hn : (n'.cands.map Cand.id).Nodup)
    (hcands : ∀ c' ∈ n'.cands, ∃ c ∈ n.cands, c'.id = c.id ∧ c'.hot = c.hot ∧
      c'.frozen = c.frozen ∧ c'.fireAt = c.fireAt ∧ c'.windowClose = c.windowClose ∧
      c'.expiry = c.expiry ∧ (c.broadcast = true → c'.broadcast = true) ∧
      (c'.quorum = true → c.quorum = true) ∧ c'.pair = c.pair) :
    NodeInv r n' now := by
  have hids : selIds n' = selIds n := by simp [selIds, hsel]
  refine ⟨by rw [hsw, harm, hi.sweep], ?_, ?_, ?_, ?_, ?_, hn, ?_,
    ⟨fun ha => by rw [hT, hu]; exact hi.unarmed.1 (by rw [← harm]; exact ha),
     fun ha => by rw [hT, hu]; exact hi.unarmed.2 (by rw [← harm]; exact ha)⟩⟩
  · intro ha c' hc'
    obtain ⟨c, hc, _, _, hfr, _⟩ := hcands c' hc'
    rw [hfr]; exact hi.unfrozen (by rw [← harm]; exact ha) c hc
  · intro ha c' hc' hhot
    obtain ⟨c, hc, _, hh, hfr, _⟩ := hcands c' hc'
    rw [hfr]; exact hi.frozen (by rw [← harm]; exact ha) c hc (by rw [← hh]; exact hhot)
  · intro c' hc' hs hq
    obtain ⟨c, hc, hid, _, _, hfa, _, _, _, hq', hp⟩ := hcands c' hc'
    rw [hfa, hT]; exact hi.windows c hc (by rw [hids, selEsc_congr hid hp] at hs; exact hs) (hq' hq)
  · intro c' hc' hs
    obtain ⟨c, hc, hid, hh, _, _, hwc, _, _, _, hp⟩ := hcands c' hc'
    rw [hwc, hp, hh]; exact hi.noWindow c hc (by rw [hids, selEsc_congr hid hp] at hs; exact hs)
  · intro ha c' hc' hhot hs f hf
    obtain ⟨c, hc, hid, hh, _, hfa, hwc, hexp, hbc, _, hp⟩ := hcands c' hc'
    have hc0 := hi.hotBound (by rw [← harm]; exact ha) c hc (by rw [← hh]; exact hhot)
      (by rw [hids, selEsc_congr hid hp] at hs; exact hs) f (by rw [← hfa]; exact hf)
    have hwin : windowOpen now n'.combineSlack c' = windowOpen now n.combineSlack c := by
      simp only [windowOpen, hwc, hexp, hh, hfa, hcs]
    rcases hc0 with hb | hx | hw
    · exact .inl (hbc hb)
    · exact .inr (.inl (by rw [hwin]; exact hx))
    · exact .inr (.inr (by rw [hT, heps]; exact hw))
  · intro c' hc' hs
    obtain ⟨c, hc, hid, hh, _, hfa, hwc, _, _, _, hp⟩ := hcands c' hc'
    obtain ⟨h1, h2⟩ := hi.selWin c hc (by rw [hids, selEsc_congr hid hp] at hs; exact hs)
    exact ⟨by rw [hwc, hT, hcs]; exact h1, fun hh' => by rw [hfa, hT]; exact h2 (by rw [← hh]; exact hh')⟩

theorem inv_refuse {r : Rules} {env : Env} {n : Node} {now : Effective} (hi : NodeInv r n now)
    (cid : Nat) (d : Bool) (E : Wall) (pair : Option (Nat × Nat)) (capacity : Bool := false) :
    NodeInv r (refuse r env n cid d E pair capacity) now := by
  apply inv_frame hi <;> try simp
  · exact hi.idsUnique
  intro c hc
  exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, (fun h => h), (fun h => h), rfl⟩

theorem shrunk_eq_of_not_traverses {r : Rules} {env : Env} {n : Node} {sp es : Cand}
    (h : traverses r env n sp es = false) : shrunkDeadline r env n sp es = n.T := by
  simp only [traverses, Bool.and_eq_false_iff, Bool.or_eq_false_iff, bne_iff_ne, ne_eq,
    Decidable.not_not] at h
  rcases h with hhot | ⟨_, heq⟩
  · simp [shrunkDeadline, hhot]
  · simpa using heq

/-- `DUR-14`'s update writes `T` itself, or `max(min(T, g − epsilon_secs), now)` at some fire time
`g`, and the latter only on a node armed before a hot acceptance, under every value of
`Rules.acceptRead` and of `Rules.hotDomain`. -/
theorem shrunk_cases (r : Rules) (env : Env) (n : Node) (sp es : Cand) :
    shrunkDeadline r env n sp es = n.T ∨ (n.armed = true ∧ sp.hot = true ∧
      ∃ g, shrunkDeadline r env n sp es = Wall.shrinkDeadline n.T g n.epsilon env.eff) := by
  unfold shrunkDeadline
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    split
    · split
      · exact .inl rfl
      · exact .inr ⟨hc.1.2, hc.2, _, rfl⟩
    · split
      · split
        · exact .inl rfl
        · exact .inr ⟨hc.1.2, hc.2, _, rfl⟩
      · exact .inl rfl
  · exact .inl rfl

/-- A hot spend an armed acceptance births, its id absent before it, is bounded by `DUR-14`'s
update at the sample the bound is carried at, or its fire window is already closed there: under
`AcceptRead.registered` the update reads the born candidate (`Kernel.shrinkTarget`), the record
`Kernel.register` births with the pair `(sp.id, es.id)`, and one whose window is not open at
`Kernel.closeSample`, which is at or below `max(ratchet, now)`, has it closed at that sample too,
under either value of `Rules.hotDomain`; under `request` it reads the request's own `fire_at`, the
born candidate's. `es` is the request's Escape record, of which the statement reads the id. -/
theorem shrunk_bounds_born {r : Rules} (hd : r.dynamics = .dynamic) {env : Env} {n : Node}
    {sp : Cand} {L : Effective} (ha : n.armed = true) (hh : sp.hot = true)
    (hw0 : sp.windowClose = none)
    (habs : ∀ x ∈ n.cands, x.id ≠ sp.id) (hle : (n.ratchet.latest env.eff).notAfter L = true)
    (f : Wall) (hf : sp.fireAt = some f) (es : Cand) :
    windowOpen L n.combineSlack (born n.id n.armed env { sp with pair := some (sp.id, es.id) })
        = false ∨
      Wall.belowFire (shrunkDeadline r env n sp es) f n.epsilon L = true := by
  have hfind : n.cands.find? (·.id == sp.id) = none := by
    rw [List.find?_eq_none]; intro x hx; simpa using habs x hx
  have htarget : shrinkTarget r env n sp es =
      born n.id n.armed env { sp with pair := some (sp.id, es.id) } := by
    unfold shrinkTarget; rw [hfind]; cases r.registration <;> rfl
  have heff : env.eff.notAfter L = true :=
    Effective.notAfter_trans (Effective.notAfter_latest_right _ _) hle
  have hfb :
      (born n.id n.armed env { sp with pair := some (sp.id, es.id) }).fireAt = some f := by
    simp [born, hf]
  have hshrink : Wall.belowFire (Wall.shrinkDeadline n.T f n.epsilon env.eff) f n.epsilon L = true :=
    Wall.belowFire_weaken (Wall.belowFire_shrink _ _ _ _) heff
  cases hs : r.acceptRead
  · cases hopen : windowOpen
        (closeSample r env n (born n.id n.armed env { sp with pair := some (sp.id, es.id) }))
        n.combineSlack (born n.id n.armed env { sp with pair := some (sp.id, es.id) })
    · exact .inl (windowOpen_weaken hopen
        (Effective.notAfter_trans (closeSample_notAfter_ratchet r env n _) hle))
    · right
      have hexp : env.eff.atOrBefore sp.expiry = true := by
        have h' := hopen
        simp only [windowOpen, born, hw0, Bool.and_eq_true] at h'
        exact Effective.atOrBefore_of_notAfter (eff_notAfter_closeSample r env n _) h'.1
      have hdom : inHotDomain r env n
          (born n.id n.armed env { sp with pair := some (sp.id, es.id) }) = true := by
        simp only [inHotDomain, hopen, Bool.or_true, Bool.and_true]
        simp [pendingHot, born, hh, hexp]
      unfold shrunkDeadline
      rw [if_pos (by simp [hd, ha, hh]), hs]
      dsimp only
      rw [htarget, if_pos hdom, hfb]
      exact hshrink
  · right
    unfold shrunkDeadline
    rw [if_pos (by simp [hd, ha, hh]), hs]
    dsimp only
    rw [hf]
    exact hshrink

/-- An acceptance retains a compatible resident pair or creates closed candidates.
`register_origin` distinguishes the cases; `ids_nodup_step`, using `register_nodup`, carries
resident uniqueness. A selected new candidate needs no window bound while closed.
`shrunkDeadline` supplies the hot-spend bound. This is where `dynamics` is load-bearing — under
the static value the spend
`DUR-14` exists for is accepted with a fire time before `T`, and the bound the whole relation
rests on is false at the next state. The bound is carried at a sample `L` at or above
`max(ratchet, now)` when the spend is hot (`hle`): `DUR-14`'s clamp writes `T` at most at
`max(T, now)`, so a shrink at a sample below the ratchet keeps every bound carried there, and a
spend the acceptance births outside the hot domain has its window closed at `L`, since the update
reads that spend as `Kernel.register` births it and the domain reads its close at
`Kernel.closeSample`, at or below `max(ratchet, now)` (`shrunk_bounds_born`). A repeat reads the
resident (`Kernel.shrinkTarget`), whose bound the invariant already carries. -/
theorem inv_accept_at {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) {env : Env} {n : Node} {L : Effective}
    (hi : NodeInv r n L) (cid : Nat) (d : Bool) (E : Wall) (sp es : Cand)
    (hle : sp.hot = true → (n.ratchet.latest env.eff).notAfter L = true)
    (hlt : n.armed = true → env.eff.deadlineReached n.T = false)
    (hwf : wfEvent r n (.accept cid d E sp es) = true) :
    NodeInv r (accept r env n cid d E sp es) L := by
  have hle' : sp.hot = true → env.eff.notAfter L = true := fun hh =>
    Effective.notAfter_trans (Effective.notAfter_latest_right _ _) (hle hh)
  simp only [wfEvent, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hwf
  obtain ⟨⟨hesh, hspw⟩, hesw⟩ := hwf
  have huniq := ids_nodup_step hr env { node := n, exposure := [] }
    (.accept cid d E sp es) hi.idsUnique
  unfold accept
  split
  · exact inv_refuse hi cid d E _
  · rename_i hg
    have hadmit : pairAdmits r n sp es = true := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true'] at hg
      simpa using hg.2
    split
    · exact hi
    · rename_i D hD
      have hkeep : ∀ f, Wall.belowFire n.T f n.epsilon L = true →
          Wall.belowFire (shrunkDeadline r env n sp es) f n.epsilon L = true := by
        intro f hb
        rcases shrunk_cases r env n sp es with h | ⟨_, hh, g, h⟩
        · rw [h]; exact hb
        · rw [h]; exact Wall.belowFire_shrink_keeps_below hb (hle' hh)
      -- what the new registry carries
      have hmem : ∀ c ∈ (if traverses r env n sp es then
            writeWindows r n.selected (shrunkDeadline r env n sp es) n.combineSlack
              (register r n env sp es)
          else register r n env sp es),
          (selEsc r (selIds n) c = true → c.quorum = true →
            c.fireAt = some (shrunkDeadline r env n sp es)) ∧
          (selEsc r (selIds n) c = true →
            (c.windowClose = none ∨
              c.windowClose = some ((shrunkDeadline r env n sp es).plus n.combineSlack)) ∧
            (c.hot = true → c.fireAt = some (shrunkDeadline r env n sp es))) ∧
          ∃ x ∈ (born n.id n.armed env { sp with pair := some (sp.id, es.id) } ::
              born n.id n.armed env { es with pair := some (sp.id, es.id), fireAt := none } :: n.cands),
            c.frozen = x.frozen ∧ c.hot = x.hot ∧ (selEsc r (selIds n) c = false → c = x) := by
        intro c hc
        by_cases htr : traverses r env n sp es = true
        · rw [if_pos htr] at hc
          simp only [writeWindows, List.mem_map] at hc
          obtain ⟨x, hx, rfl⟩ := hc
          have hx := mem_register hx
          refine ⟨?_, ?_, x, hx, withWindow_frozen _ _ _ _ x, withWindow_hot _ _ _ _ x, ?_⟩
          · intro hs _
            rw [selEsc_withWindow, selEsc_selIds] at hs
            simp [withWindow, hs]
          · intro hs
            rw [selEsc_withWindow, selEsc_selIds] at hs
            simp [withWindow, hs]
          · intro hs
            rw [selEsc_withWindow, selEsc_selIds] at hs
            simp [withWindow, hs]
        · simp only [Bool.not_eq_true] at htr
          rw [if_neg (by simp [htr])] at hc
          refine ⟨?_, ?_, c, mem_register hc, rfl, rfl, fun _ => rfl⟩
          · intro hs hq
            rw [shrunk_eq_of_not_traverses htr]
            rcases register_origin hr hadmit hc with hresident | habsent
            · exact hi.windows c hresident hs hq
            · have hc := mem_register hc
              simp only [List.mem_cons] at hc
              rcases hc with rfl | rfl | hc
              · cases hq
              · cases hq
              · exact False.elim (habsent c hc rfl)
          · -- no traversal: under `ht` the spend is not hot, so `T` stands and the pair is born
            -- with no window
            intro hs
            rw [shrunk_eq_of_not_traverses htr]
            have hsph : sp.hot = false := by simpa [traverses_always ht] using htr
            rcases register_origin hr hadmit hc with hresident | habsent
            · exact hi.selWin c hresident hs
            · have hc := mem_register hc
              simp only [List.mem_cons] at hc
              rcases hc with rfl | rfl | hc
              · exact ⟨.inl (by simpa [born] using hspw), fun h => absurd h (by simp [born, hsph])⟩
              · exact ⟨.inl (by simpa [born] using hesw), fun h => absurd h (by simp [born, hesh])⟩
              · exact False.elim (habsent c hc rfl)
      have hun : (n.armed = false → shrunkDeadline r env n sp es = n.unarmedT) ∧
          (n.armed = true → Wall.atOrBefore (shrunkDeadline r env n sp es) n.unarmedT = true) := by
        refine ⟨fun ha => ?_, fun ha => Wall.atOrBefore_trans ?_ (hi.unarmed.2 ha)⟩
        · rcases shrunk_cases r env n sp es with h | ⟨ha', _⟩
          · rw [h]; exact hi.unarmed.1 ha
          · rw [ha] at ha'; cases ha'
        · rcases shrunk_cases r env n sp es with h | ⟨_, _, g, h⟩
          · rw [h]; exact Wall.atOrBefore_refl _
          · rw [h]; exact Wall.shrinkDeadline_le_of_not_reached _ _ _ _ (hlt ha)
      refine ⟨by exact hi.sweep, ?_, ?_, fun c hc => (hmem c hc).1, ?_, ?_, ?_,
        fun c hc => (hmem c hc).2.1, hun⟩
      · intro ha c hc
        have ha' : n.armed = false := ha
        obtain ⟨_, _, x, hx, hfr, _, _⟩ := hmem c hc
        rw [hfr]
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp [born, ha']
        · simp [born, ha']
        · exact hi.unfrozen ha' x hx
      · intro ha c hc hhot
        have ha' : n.armed = true := ha
        obtain ⟨_, _, x, hx, hfr, hh, _⟩ := hmem c hc
        rw [hh] at hhot
        rw [hfr]
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp only [born] at hhot ⊢; simp [ha', hhot]
        · simp only [born] at hhot ⊢; simp [ha', hhot]
        · exact hi.frozen ha' x hx hhot
      · intro c hc hs
        obtain ⟨_, _, x, hx, _, _, heq⟩ := hmem c hc
        rw [heq hs]
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact .inl (by simpa [born] using hspw)
        · exact .inl (by simpa [born] using hesw)
        · refine hi.noWindow x hx ?_
          rw [← heq hs] at *
          exact hs
      · intro ha c hc hhot hs f hf
        have ha' : n.armed = true := ha
        have hcr : c ∈ register r n env sp es := by
          by_cases htr : traverses r env n sp es = true
          · rw [if_pos htr] at hc
            simp only [writeWindows, List.mem_map] at hc
            obtain ⟨y, hy, rfl⟩ := hc
            have hy' : (entryActs r y && n.selected.any (·.1 == y.id)) = false := by
              have h' := hs; rw [selEsc_withWindow, selEsc_selIds] at h'; exact h'
            simpa [withWindow, hy'] using hy
          · rw [if_neg htr] at hc; exact hc
        rcases register_origin hr hadmit hcr with hres | habs
        · rcases hi.hotBound ha' c hres hhot hs f hf with hb | hw | hbf
          · exact .inl hb
          · exact .inr (.inl hw)
          · exact .inr (.inr (hkeep f hbf))
        · have hx := mem_register hcr
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · have hh : sp.hot = true := by simpa [born] using hhot
            have hf' : sp.fireAt = some f := by simpa [born] using hf
            rcases shrunk_bounds_born hd ha' hh (by simpa using hspw)
                (fun x hx => by simpa [born] using habs x hx) (hle hh) f hf' es
              with hw | hb
            · exact .inr (.inl hw)
            · exact .inr (.inr hb)
          · exact absurd (by simpa [born] using hhot) (by simp [hesh])
          · exact absurd rfl (habs c hx)
      · simpa only [step, accept, if_neg hg, hD] using huniq

/-- `DUR-5`'s holder decision: `DUR-13` computes `T` from the scan over its hot domain, so the
computed value bounds every candidate in it at the moment of the decision — which is why the
scan's domain, `Kernel.inHotDomain`, and the invariant's disjuncts are the same conditions. Where the
clamp is selected the decision writes `max(min(T, T_computed), now)` instead,
which is at most `max(T_computed, now)`, and the bound is monotone downward in `T`
(`Wall.belowFire_clamp`), so the written value keeps it under every value of `Rules.clampOn`.
The bound is carried at a sample `L` at or above `max(ratchet, now)` (`hR`): a candidate no
selected entry acts on that the scan drops is broadcast or closed at `Kernel.closeSample` and so at `L`, and one
it counts is bounded by the computed value. -/
theorem inv_holderDecision_at {r : Rules} {env : Env} {n : Node} {L : Effective}
    (hi : NodeInv r n L) (hR : (n.ratchet.latest env.eff).notAfter L = true) (k : Carrier) :
    NodeInv r (holderDecision r env n k) L := by
  have hle : env.eff.notAfter L = true :=
    Effective.notAfter_trans (Effective.notAfter_latest_right _ _) hR
  have hsub : ∀ i, inSel (selIds (holderDecision r env n k)) i = false → inSel (selIds n) i = false := by
    intro i h
    have h' : inSel ((selectIntent n.selected k (pairDuress r n k) env.reservedSelection).map (·.1)) i = false := h
    cases hh : inSel (selIds n) i with
    | false => rfl
    | true =>
      rw [inSel_selectIntent_of_inSel n.selected k (pairDuress r n k) env.reservedSelection i (by simpa [selIds] using hh)] at h'
      exact absurd h' (by simp)
  have hsubE : ∀ {c' c : Cand}, c'.id = c.id → c'.pair = c.pair →
      selEsc r (selIds (holderDecision r env n k)) c' = false → selEsc r (selIds n) c = false := by
    intro c' c hid hp h
    rw [← selEsc_congr (sel := selIds n) hid hp]
    cases he : entryActs r c'
    · simp [selEsc, he]
    · have : inSel (selIds (holderDecision r env n k)) c'.id = false := by simpa [selEsc, he] using h
      simp [selEsc, he, hsub _ this]
  have hcands : ∀ c' ∈ (holderDecision r env n k).cands, ∃ c ∈ n.cands, c'.id = c.id ∧
      c'.hot = c.hot ∧ c'.broadcast = c.broadcast ∧ c'.expiry = c.expiry ∧
      (c'.frozen = true → c.frozen = true ∨ c.hot = true) ∧
      (selEsc r (selIds (holderDecision r env n k)) c' = false →
        c'.fireAt = c.fireAt ∧ c'.windowClose = c.windowClose) ∧ c'.pair = c.pair := by
    intro c' hc'
    simp only [holderDecision, List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    refine ⟨c, hc, by simp [withWindow_id], by simp [withWindow_hot], by simp [withWindow_broadcast],
      by simp [withWindow]; split <;> rfl, ?_, ?_, by simp [withWindow]; split <;> rfl⟩
    · intro hfr
      rw [withWindow_frozen] at hfr
      simp only [Bool.or_eq_true] at hfr
      rcases hfr with h | h
      · exact .inl h
      · exact .inr (by simpa using (Bool.and_eq_true .. ▸ h : c.hot = true ∧ (pairDuress r n k) = true).1)
    · intro hs
      rw [selEsc_withWindow] at hs
      have : (entryActs r c && (selectIntent n.selected k (pairDuress r n k) env.reservedSelection).any (·.1 == c.id)) = false := by
        simpa [selEsc, selIds, inSel] using hs
      unfold withWindow
      split
      · rename_i h
        simp only [entryActs_with] at h
        exact Bool.noConfusion (h.symm.trans this)
      · exact ⟨rfl, rfl⟩
  have hun : ((n.armed || pairDuress r n k) = false →
        writtenDeadline r env n k = unarmedDeadline r env n k) ∧
      ((n.armed || pairDuress r n k) = true →
        Wall.atOrBefore (writtenDeadline r env n k) (unarmedDeadline r env n k) = true) := by
    have hTU : Wall.atOrBefore n.T n.unarmedT = true := by
      cases ha : n.armed with
      | false => rw [hi.unarmed.1 ha]; exact Wall.atOrBefore_refl _
      | true => exact hi.unarmed.2 ha
    have hle := (newDeadline_unarmed_le (r := r) (env := env) hi k).1 hTU
    refine ⟨fun h => ?_, fun _ => Wall.atOrBefore_trans (writtenDeadline_le r env n k) hle⟩
    simp only [Bool.or_eq_false_iff] at h
    rw [writtenDeadline_eq_of_unarmed h.1 h.2]
    have hUT : Wall.atOrBefore n.unarmedT n.T = true := by
      rw [hi.unarmed.1 h.1]; exact Wall.atOrBefore_refl _
    exact Wall.atOrBefore_antisymm hle ((newDeadline_unarmed_le (r := r) (env := env) hi k).2 h.2 hUT)
  refine ⟨?_, ?_, inv_holderDecision r env n k hi.frozen, ?_, ?_, ?_, ?_, ?_, hun⟩
  · show (n.sweepActive || (pairDuress r n k)) = (n.armed || (pairDuress r n k))
    rw [hi.sweep]
  · intro ha c' hc'
    have ha' : (n.armed || (pairDuress r n k)) = false := ha
    simp only [Bool.or_eq_false_iff] at ha'
    obtain ⟨c, hc, _, _, _, _, hfr, _⟩ := hcands c' hc'
    cases hf : c'.frozen with
    | false => rfl
    | true =>
      rcases hfr hf with h | h
      · exact absurd (hi.unfrozen ha'.1 c hc) (by rw [h]; simp)
      · exact absurd hf (by
          simp only [holderDecision, List.mem_map] at hc'
          obtain ⟨x, hx, rfl⟩ := hc'
          rw [withWindow_frozen]
          simp [ha'.2, hi.unfrozen ha'.1 x hx])
  · intro c' hc' hs _
    simp only [selEsc, Bool.and_eq_true] at hs
    exact (holderDecision_writes_every_window r env n k c' hc' hs.1 (by simpa [selIds, inSel] using hs.2)).1
  · intro c' hc' hs
    obtain ⟨c, hc, hid, hh, _, _, _, hw, hp⟩ := hcands c' hc'
    rw [(hw hs).2, hp, hh]
    exact hi.noWindow c hc (hsubE hid hp hs)
  · intro ha c' hc' hhot hs f hf
    obtain ⟨c, hc, hid, hh, hb, hexp, _, hw, hp⟩ := hcands c' hc'
    have hfc : c.fireAt = some f := by rw [← (hw hs).1]; exact hf
    have hnosel : selEsc r (selIds n) c = false := hsubE hid hp hs
    have hhotc : c.hot = true := by rw [← hh]; exact hhot
    cases hbc : c.broadcast with
    | true => exact .inl (by rw [hb]; exact hbc)
    | false =>
      cases hopen : windowOpen L n.combineSlack c' with
      | false => exact .inr (.inl hopen)
      | true =>
        refine .inr (.inr ?_)
        have hwin : windowOpen L n.combineSlack c = true := by
          rw [show windowOpen L n.combineSlack c' = windowOpen L n.combineSlack c from by
            simp only [windowOpen, (hw hs).2, (hw hs).1, hexp, hh]] at hopen
          exact hopen
        have hexpiryL : L.atOrBefore c.expiry = true := by
          have hnw : c.windowClose = none := (hi.noWindow c hc hnosel).resolve_right
            (fun h => by rw [h.2] at hhotc; cases hhotc)
          simp only [windowOpen, hnw, Bool.and_eq_true] at hwin
          exact hwin.1
        have hwinC : windowOpen (closeSample r env n c) n.combineSlack c = true := by
          cases h' : windowOpen (closeSample r env n c) n.combineSlack c
          · rw [windowOpen_weaken h'
              (Effective.notAfter_trans (closeSample_notAfter_ratchet r env n c) hR)] at hwin
            cases hwin
          · rfl
        have hdom : inHotDomain r env n c = true := by
          simp [inHotDomain, pendingHot, hhotc, hbc, Effective.atOrBefore_of_notAfter hle hexpiryL,
            hwinC]
        obtain ⟨e, he, hfe⟩ := earliestHotFire_le r env n c hc hdom f hfc
        have hb : Wall.belowFire (newDeadline r env n k) f n.epsilon L = true := by
          simp only [newDeadline, he]
          exact Wall.belowFire_weaken (Wall.belowFire_initial _ _ _ _ hfe) hle
        show Wall.belowFire (writtenDeadline r env n k) f n.epsilon L = true
        unfold writtenDeadline
        split
        · exact Wall.belowFire_clamp hb hle
        · exact hb
  · simp only [holderDecision]
    rw [ids_map _ _ (fun c => by rw [withWindow_id])]
    exact hi.idsUnique
  · intro c' hc' hs
    simp only [selEsc, Bool.and_eq_true] at hs
    have hw := holderDecision_writes_every_window r env n k c' hc' hs.1 (by simpa [selIds, inSel] using hs.2)
    exact ⟨.inr hw.2, fun _ => hw.1⟩

/-! ### Carried at the time ratchet

The invariant is carried at each state's own ratchet, not at a step's sample. `DUR-7`'s ratchet is
"the greatest effective time this node has read at a holder decision (`DUR-5`), a refused
Carrier's included, or at a hot acceptance", and those are the events that write `T` from a
sample, so each of them leaves a state whose ratchet is at or above the sample it wrote at.
`DUR-7`: "Nothing else moves it"; every other event touches no bound either, so it may run at any
sample, a backward one included. -/

/-- An acceptance at the ratchet it leaves: the advance, when the spend is hot and accepted, is
to `max(ratchet, effective)`; a refused or non-hot request leaves the ratchet as it was. -/
theorem inv_accept_ratchet {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) {env : Env} {n : Node}
    (hi : NodeInv r n n.ratchet) (cid : Nat) (d : Bool) (E : Wall) (sp es : Cand)
    (hlt : n.armed = true → env.eff.deadlineReached n.T = false)
    (hwf : wfEvent r n (.accept cid d E sp es) = true) :
    NodeInv r (accept r env n cid d E sp es) (accept r env n cid d E sp es).ratchet := by
  have key : ∀ L, NodeInv r n L → (sp.hot = true → (n.ratchet.latest env.eff).notAfter L = true) →
      NodeInv r (accept r env n cid d E sp es) L :=
    fun L hL hle => inv_accept_at ht hd hr hL cid d E sp es hle hlt hwf
  unfold accept
  split
  · rw [refuse_ratchet]; exact inv_refuse hi cid d E _
  · rename_i hg
    split
    · exact hi
    · rename_i D hD
      have hL : n.ratchet.notAfter (accept r env n cid d E sp es).ratchet = true :=
        ratchet_never_lowered r env { node := n, exposure := [] } (.accept cid d E sp es)
      have hle : sp.hot = true →
          (n.ratchet.latest env.eff).notAfter (accept r env n cid d E sp es).ratchet = true := by
        intro hh
        simp only [accept, if_neg hg, hD, hh, if_true, advanceRatchet]
        exact Effective.notAfter_refl _
      simpa only [accept, if_neg hg, hD] using key _ (hi.weaken hL) hle

/-- A holder decision at the ratchet it leaves, `max(ratchet, effective)`. -/
theorem inv_holderDecision_ratchet {r : Rules} {env : Env} {n : Node} (hi : NodeInv r n n.ratchet)
    (k : Carrier) : NodeInv r (holderDecision r env n k) (holderDecision r env n k).ratchet := by
  refine inv_holderDecision_at (hi.weaken ?_) ?_ k
  · dsimp only [holderDecision]
    first
      | exact Effective.notAfter_latest_left _ _
      | (split <;> first | exact Effective.notAfter_latest_left _ _ | exact Effective.notAfter_refl _)
  · dsimp only [holderDecision, advanceRatchet]
    exact Effective.notAfter_refl _

/-- `SPN-50`'s post-check registration, one run. A latched node or a resident id leaves the node
as it was; otherwise `Kernel.clawbackBorn`'s singleton joins the registry: unpaired, not hot, not
frozen, under an id no resident holds and that no selected entry acts on (`wfEvent`), with its own
window, which `NodeInv.noWindow` admits. Nothing the overlay writes is read or written. -/
theorem inv_clawback {r : Rules} {env : Env} {n : Node} {now : Effective} (hi : NodeInv r n now)
    (c : Cand) (hwf : wfEvent r n (.clawback c) = true) : NodeInv r (clawback env n c) now := by
  unfold clawback
  split
  · exact hi
  · rename_i hg
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, beq_iff_eq] at hg
    have habs : ∀ x ∈ n.cands, x.id ≠ c.id := hg.2
    have hsel : selEsc r (selIds n) (clawbackBorn n.id n.combineSlack env c) = false := by
      rw [selEsc_def]
      simp only [wfEvent] at hwf
      cases ht : r.entryTarget <;>
        simp_all [escAt, inSel, selIds, List.any_map, Function.comp_def]
    refine ⟨hi.sweep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi.unarmed⟩
    · intro ha x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [clawbackBorn, born]
      · exact hi.unfrozen ha x hx
    · intro ha x hx hh
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [clawbackBorn, born] at hh
      · exact hi.frozen ha x hx hh
    · intro x hx hs hq
      rcases List.mem_cons.1 hx with rfl | hx
      · change selEsc r (selIds n) _ = true at hs; rw [hsel] at hs; cases hs
      · exact hi.windows x hx hs hq
    · intro x hx hs
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr ⟨rfl, rfl⟩
      · exact hi.noWindow x hx hs
    · intro ha x hx hh hs
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [clawbackBorn, born] at hh
      · exact hi.hotBound ha x hx hh hs
    · refine List.nodup_cons.2 ⟨?_, hi.idsUnique⟩
      simp only [List.mem_map, not_exists, not_and, clawbackBorn_id]
      exact fun x hx he => habs x hx he
    · intro x hx hs
      rcases List.mem_cons.1 hx with rfl | hx
      · change selEsc r (selIds n) _ = true at hs; rw [hsel] at hs; cases hs
      · exact hi.selWin x hx hs

/-- Every event, one run: every clause of `NodeInv`, which the two-run relation consumes, carried
from the entering state's ratchet to the leaving state's, at any sample. -/
theorem inv_step {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) {env : Env} {w : World}
    (hi : NodeInv r w.node w.node.ratchet) (e : Event) (hwf : wfEvent r w.node e = true)
    (hlt : w.node.armed = true → env.eff.deadlineReached w.node.T = false) :
    NodeInv r (step r env w e).1.node (step r env w e).1.node.ratchet := by
  have frame_map : ∀ (f : Cand → Cand) (pl : PendingLog), (∀ c, (f c).id = c.id ∧ (f c).hot = c.hot ∧
      (f c).frozen = c.frozen ∧ (f c).fireAt = c.fireAt ∧ (f c).windowClose = c.windowClose ∧
      (f c).expiry = c.expiry ∧ (c.broadcast = true → (f c).broadcast = true) ∧ (f c).quorum = c.quorum ∧
      (f c).pair = c.pair) →
      NodeInv r { w.node with cands := w.node.cands.map f, pendingLog := pl } w.node.ratchet := by
    intro f pl hf
    refine inv_frame hi rfl rfl rfl rfl rfl rfl rfl ?_ ?_
    · simpa only [ids_map _ _ (fun c => (hf c).1)] using hi.idsUnique
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hf c
      exact ⟨c, hc, h1, h2, h3, h4, h5, h6, h7, fun h => h8 ▸ h, h9⟩
  cases e with
  | refuse cid d E pair code =>
    show NodeInv r (refuse r env w.node cid d E pair (code == .HISTORY_CAPACITY))
      (refuse r env w.node cid d E pair (code == .HISTORY_CAPACITY)).ratchet
    rw [refuse_ratchet]; exact inv_refuse hi cid d E pair (code == .HISTORY_CAPACITY)
  | accept cid d E sp es => exact inv_accept_ratchet ht hd hr hi cid d E sp es hlt hwf
  | receipt cid s =>
    simp only [step, receipt]
    split
    · exact hi
    · split
      · exact hi
      · split
        · exact inv_holderDecision_ratchet hi _
        · exact inv_frame hi rfl rfl rfl rfl rfl rfl rfl hi.idsUnique
            (fun c' hc' => ⟨c', hc', rfl, rfl, rfl, rfl, rfl, rfl, (fun h => h), (fun h => h), rfl⟩)
  | firePass =>
    simp only [step, firePass]
    split
    · exact inv_frame hi rfl rfl rfl rfl rfl rfl rfl hi.idsUnique
        (fun c' hc' => ⟨c', hc', rfl, rfl, rfl, rfl, rfl, rfl, (fun h => h), (fun h => h), rfl⟩)
    · exact frame_map _ _ (fun c => by split <;> (try split) <;> simp)
  | ladderPass =>
    simp only [step, ladderPass]
    split
    · exact inv_frame hi rfl rfl rfl rfl rfl rfl rfl hi.idsUnique
        (fun c' hc' => ⟨c', hc', rfl, rfl, rfl, rfl, rfl, rfl, (fun h => h), (fun h => h), rfl⟩)
    · exact frame_map _ _ (fun c => by simp)
  | packageAccepted c =>
    simp only [step, packageAccepted]
    exact frame_map _ _ (fun c => by split <;> simp)
  | send c =>
    simp only [step, send]
    split
    · exact hi
    · exact frame_map _ _ (fun c => by split <;> simp <;> exact fun h => .inl h)
  | settle tx =>
    simp only [step, settle]
    split
    · exact hi
    · refine frame_map _ _ (fun c => ?_)
      split
      · simp
      · split <;> simp
  | prune =>
    simp only [step, prune]
    exact inv_frame hi rfl rfl rfl rfl rfl rfl rfl
      (List.Nodup.sublist (List.Sublist.map Cand.id List.filter_sublist) hi.idsUnique)
      (fun c' hc' => ⟨c', (List.mem_filter.1 hc').1, rfl, rfl, rfl, rfl, rfl, rfl, (fun h => h), (fun h => h), rfl⟩)
  | tick =>
    simp only [step, tick]
    exact inv_frame hi rfl rfl rfl rfl rfl rfl rfl hi.idsUnique
      (fun c' hc' => ⟨c', hc', rfl, rfl, rfl, rfl, rfl, rfl, (fun h => h), (fun h => h), rfl⟩)
  | panic =>
    exact inv_frame hi rfl rfl rfl rfl rfl rfl rfl hi.idsUnique
      (fun c' hc' => ⟨c', hc', rfl, rfl, rfl, rfl, rfl, rfl, (fun h => h), (fun h => h), rfl⟩)
  | adversaryExposes m j sg c => exact hi
  | receivePartial m j sg c =>
    simp only [step, receivePartial]
    exact frame_map _ _ (fun c => by split <;> simp)
  | clawback x =>
    show NodeInv r (clawback env w.node x) (clawback env w.node x).ratchet
    rw [clawback_ratchet]; exact inv_clawback hi x hwf

/-- And the composed step, which either refuses the spend before signing (`POL-16`) and leaves the
resident candidates unchanged while staging its Carrier, or takes the kernel's. -/
theorem inv_sysStep {g : Guards} {cfg : Config} {r : Rules} (ht : r.traversal = .always)
    (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve)
    {env : Env} {sys : Sys} (hi : NodeInv r sys.world.node sys.world.node.ratchet) (e : Event)
    (hwf : wfEvent r sys.world.node e = true)
    (hlt : sys.world.node.armed = true → env.eff.deadlineReached sys.world.node.T = false) :
    NodeInv r (sysStep g cfg r env sys e).1.world.node (sysStep g cfg r env sys e).1.world.node.ratchet := by
  simp only [sysStep]
  split
  · cases e <;> try exact hi
    simp only [budgetRefusal, refuse_ratchet]
    exact inv_refuse hi _ _ _ _
  · exact inv_step ht hd hr hi e hwf hlt

/-! ## The observation is the same in both runs -/

theorem cands_ids_pub {x y : Node} (h : pubNode r x = pubNode r y) :
    x.cands.map (·.id) = y.cands.map (·.id) := by
  rw [map_comm (pubCand r (selIds x)) (fun ec => ec.id) x.cands (fun c => c.id)
      (fun c _ => by simp [pubCand_id]),
    map_comm (pubCand r (selIds y)) (fun ec => ec.id) y.cands (fun c => c.id)
      (fun c _ => by simp [pubCand_id]), pub_cands h]

theorem cands_map_id_pub {α : Type} {x y : Node} (h : pubNode r x = pubNode r y) (f : Nat → α) :
    x.cands.map (fun c => f c.id) = y.cands.map (fun c => f c.id) := by
  rw [map_comm (pubCand r (selIds x)) (fun ec => f ec.id) x.cands (fun c => f c.id)
      (fun c _ => by simp [pubCand_id]),
    map_comm (pubCand r (selIds y)) (fun ec => f ec.id) y.cands (fun c => f c.id)
      (fun c _ => by simp [pubCand_id]), pub_cands h]

/-- `/pending` is the same in both runs under either value of `Rules.pendingSource`, with no
hypothesis on it: `PubNode` carries the pending log, which every step writes from pin-uniform data
alone, and the registry projection reads only fields the projection keeps. -/
@[req "SPN-30"]
theorem pending_pub {r : Rules} {env : Env} {x y : Node} (h : pubNode r x = pubNode r y) :
    pending r env x = pending r env y := by
  unfold pending
  split
  · rw [pub_pendingLog h]
  refine filter_map_pub h (q := fun ec => ec.hot && !ec.settled && !ec.terminal && !ec.broadcast &&
      env.eff.atOrBefore ec.expiry) (g := fun ec => ec.id) ?_ ?_ ?_ ?_ <;>
  · intro c
    first
    | (intro _
       simp [pubCand_hot, pubCand_settled, pubCand_terminal, pubCand_broadcast, pubCand_expiry])
    | simp [pubCand_id]

/-- Two nodes with equal public projections give the acceptance arm the same recorded instants,
under every rule value. -/
@[req "SPN-34"]
theorem acceptanceTimes_pub {r : Rules} {x y : Node} (h : pubNode r x = pubNode r y)
    (env : Env) (sp es : Cand) :
    (shrinkTarget r env x sp es).acceptanceTimes = (shrinkTarget r env y sp es).acceptanceTimes := by
  have hf := find?_cands_pub h sp.id
  unfold shrinkTarget
  cases hx : x.cands.find? (·.id == sp.id) <;>
    cases hy : y.cands.find? (·.id == sp.id) <;>
    rw [hx, hy] at hf
  · cases r.registration <;> rfl
  · simp at hf
  · simp at hf
  · simp only [Option.map_some, Option.some.injEq] at hf
    have ht := congrArg Cand.acceptanceTimes hf
    simp only [pubCand_acceptanceTimes] at ht
    cases r.registration <;> simp only [born, ht]

/-- The instants a claw-back's `Accepted` reports are pin-uniform: a resident's recorded instants,
which the projection keeps, or the sample `Kernel.clawbackBorn` records. -/
theorem clawTarget_pub {env : Env} {x y : Node} (h : pubNode r x = pubNode r y) (c : Cand) :
    (clawTarget env x c).acceptanceTimes = (clawTarget env y c).acceptanceTimes := by
  have hf := find?_cands_pub h c.id
  unfold clawTarget
  cases hx : x.cands.find? (·.id == c.id) <;> cases hy : y.cands.find? (·.id == c.id) <;>
    rw [hx, hy] at hf <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hf
  · rfl
  · have := congrArg Cand.acceptanceTimes hf
    simpa only [Option.getD_some, pubCand_acceptanceTimes] using this

/-- `ClawbackIngress.register`'s verdict is pin-uniform: it reads the Lockdown latch and whether a
resident under the claw-back's id holds a pair role, which the projection keeps. -/
@[req "SPN-51"]
theorem register_refusal_pub {env : Env} {x y : Node} (h : pubNode r x = pubNode r y) (c : Cand) :
    (ClawbackIngress.register env x c).2 = (ClawbackIngress.register env y c).2 := by
  have hp : ClawbackIngress.paired x c.id = ClawbackIngress.paired y c.id := by
    simp only [ClawbackIngress.paired]
    exact cands_any_pub' h _ (fun sel d => by simp [pubCand_id, pubCand_pair])
  simp only [ClawbackIngress.register_verdict, ClawbackIngress.verdict, pub_lockedDown h, hp]

/-- **The claw-back's answer reads no arm state.** Two nodes with one projection, whatever their arm
bits, `T`, sweep flags, selected bits and freeze bits, answer a claw-back's post-check registration
alike: by `ClawbackIngress.register`'s refusal, or by `Accepted` with the commitment id and the
instants `clawTarget` records. Together with `Kernel.clawback_reads_no_arm` and
`Silence.clawback_pub` for the registration itself, this is `DUR-36`'s "a claw-back records no
intent and reads no arm state" at the response. -/
@[req "DUR-36"]
theorem respond_clawback_pub {cfg : Config} {env : Env} {a b : Sys}
    (hn : pubNode r a.world.node = pubNode r b.world.node) (c : Cand) :
    respond r cfg env a (.clawback c) = respond r cfg env b (.clawback c) := by
  have hv := register_refusal_pub (env := env) hn c
  rw [ClawbackIngress.register_verdict, ClawbackIngress.register_verdict] at hv
  simp only [respond, hv, clawTarget_pub hn c]

/-- The same, with only the overlay changed: the arm bit, `T` and the sweep flag. -/
@[req "DUR-36"]
theorem respond_clawback_arm_blind (cfg : Config) (env : Env) (sys : Sys) (c : Cand)
    (armed sweep : Bool) (T : Wall) :
    respond r cfg env { sys with world := { sys.world with node :=
        { sys.world.node with armed := armed, T := T, sweepActive := sweep } } } (.clawback c) =
      respond r cfg env sys (.clawback c) := by
  apply respond_clawback_pub; rfl

@[req "DUR-1"]
theorem respond_pub {r : Rules} {cfg : Config} {env : Env} {a b : Sys} (hc : Coupled r a b)
    (i : Input) (tbl₀ tbl₁ : Enrolment) :
    respond r cfg env a (i.event tbl₀) = respond r cfg env b (i.event tbl₁) := by
  obtain ⟨hn, hx, hl⟩ := hc
  have hacc : ∀ (cid : Nat) (d₀ d₁ : Bool) (E : Wall) (sp es : Cand),
      respond r cfg env a (.accept cid d₀ E sp es) = respond r cfg env b (.accept cid d₁ E sp es) := by
    intro cid d₀ d₁ E sp es
    simp only [respond, pub_lockedDown hn, carriers_any_pub hn (fun k => k.cid == cid)
      (fun _ => rfl), tombstones_any_pub hn (fun k => k.cid == cid) (fun _ => rfl),
      hl, expiryAdmits_pub r hn, pairAdmits_pub r hn, acceptanceTimes_pub hn]
    rw [show refusedByBudget cfg (ageOut env cfg.window b.led) (.accept cid d₀ E sp es)
        = refusedByBudget cfg (ageOut env cfg.window b.led) (.accept cid d₁ E sp es) from rfl]
  cases i with
  | request cid pin E sp es => exact hacc cid (tbl₀ pin) (tbl₁ pin) E sp es
  | refusal cid pin E pair code => rfl
  | pinless e =>
    cases e with
    | accept cid d E sp es => exact hacc cid d d E sp es
    | receipt cid s =>
      have hf := find?_pub hn cid
      simp only [Input.event, respond]
      cases hxx : a.world.node.carriers.find? (·.cid == cid) with
      | none =>
        cases hyy : b.world.node.carriers.find? (·.cid == cid) with
        | none => rfl
        | some k' => rw [hxx, hyy] at hf; simp at hf
      | some k =>
        cases hyy : b.world.node.carriers.find? (·.cid == cid) with
        | none => rw [hxx, hyy] at hf; simp at hf
        | some k' =>
          rw [hxx, hyy] at hf
          simp only [Option.map_some, Option.some.injEq] at hf
          show (if env.eff.before k.E then Resp.ack else Resp.retry)
            = (if env.eff.before k'.E then Resp.ack else Resp.retry)
          rw [pubCarrier_E_eq hf]
    | clawback c => exact respond_clawback_pub hn c
    | refuse _ _ _ _ _ | firePass | ladderPass | packageAccepted _ | send _ | settle _ | prune | tick | panic
    | adversaryExposes _ _ _ _ | receivePartial _ _ _ _ => rfl

@[req "DEF-12"]
theorem markerOf_pub {g : Marker} (hg : g = .committed) {env : Env} {x y : Node}
    (h : pubNode r x = pubNode r y) (i : Input) (tbl₀ tbl₁ : Enrolment) :
    markerOf g env x (i.event tbl₀) = markerOf g env y (i.event tbl₁) := by
  subst hg
  cases i with
  | request cid pin E sp es => rfl
  | refusal cid pin E pair code => rfl
  | pinless e =>
    cases e with
    | receipt cid s => simp only [Input.event, markerOf, commits_pub h env cid s]
    | refuse _ _ _ _ _ | accept _ _ _ _ _ | firePass | ladderPass | packageAccepted _ | send _ | settle _ | prune | tick | panic
    | adversaryExposes _ _ _ _ | receivePartial _ _ _ _ | clawback _ => rfl

@[req "DUR-1"]
theorem work_pub {r : Rules} (ht : r.traversal = .always) {env : Env} {a b a' b' : Sys}
    (hn : pubNode r a.world.node = pubNode r b.world.node)
    (hn' : pubNode r a'.world.node = pubNode r b'.world.node) (i : Input) (tbl₀ tbl₁ : Enrolment) :
    work r env a a' (i.event tbl₀) = work r env b b' (i.event tbl₁) := by
  have hacc : ∀ (cid : Nat) (d₀ d₁ : Bool) (E : Wall) (sp es : Cand),
      work r env a a' (.accept cid d₀ E sp es) = work r env b b' (.accept cid d₁ E sp es) := by
    intro cid d₀ d₁ E sp es
    have hv := congrArg (List.map (fun c : Cand => Op.visit c.id)) (register_pub r hn env sp es)
    simp only [List.map_map, Function.comp_def, pubCand_id] at hv
    simp only [work, carriers_any_pub hn' (fun k => k.cid == cid && k.accepted) (fun _ => rfl),
      carriers_any_pub hn (fun k => k.cid == cid) (fun _ => rfl), traverses_always ht]
    split
    · exact hv
    · rfl
  cases i with
  | request cid pin E sp es => exact hacc cid (tbl₀ pin) (tbl₁ pin) E sp es
  | refusal cid pin E pair code => rfl
  | pinless e =>
    cases e with
    | accept cid d E sp es => exact hacc cid d d E sp es
    | receipt cid s =>
      have hf := find?_pub hn cid
      simp only [Input.event, work, commits_pub hn env cid s]
      split
      · cases hxx : a.world.node.carriers.find? (·.cid == cid) with
        | none =>
          cases hyy : b.world.node.carriers.find? (·.cid == cid) with
          | none => rfl
          | some k' => rw [hxx, hyy] at hf; simp at hf
        | some k =>
          cases hyy : b.world.node.carriers.find? (·.cid == cid) with
          | none => rw [hxx, hyy] at hf; simp at hf
          | some k' =>
            rw [hxx, hyy] at hf
            simp only [Option.map_some, Option.some.injEq] at hf
            show (k.pair.toList.map fun p => Op.select p.2) ++ _ =
              (k'.pair.toList.map fun p => Op.select p.2) ++ _
            rw [pubCarrier_pair_eq hf, cands_map_id_pub hn Op.visit]
      · rfl
    | refuse _ _ _ _ _ | firePass | ladderPass | packageAccepted _ | send _ | settle _ | prune | tick | panic
    | adversaryExposes _ _ _ _ | receivePartial _ _ _ _ | clawback _ => rfl

/-- One step's observation, in both runs. -/
theorem obsOf_eq {g : Marker} (hg : g = .committed) {gs : Guards} {cfg : Config} {r : Rules}
    (ht : r.traversal = .always) (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    {env : Env} {a b : Sys} (hc : Coupled r a b)
    (hia : NodeInv r a.world.node a.world.node.ratchet) (hib : NodeInv r b.world.node b.world.node.ratchet)
    (hpa : preHorizon r env a.world.node = true) (hpb : preHorizon r env b.world.node = true)
    (i : Input) (tbl₀ tbl₁ : Enrolment) :
    obsOf g cfg r env a (sysStep gs cfg r env a (i.event tbl₀)).1
        (sysStep gs cfg r env a (i.event tbl₀)).2 (i.event tbl₀)
      = obsOf g cfg r env b (sysStep gs cfg r env b (i.event tbl₁)).1
        (sysStep gs cfg r env b (i.event tbl₁)).2 (i.event tbl₁) := by
  obtain ⟨hc', heff⟩ := sysStep_coupled ht hcl hdr hc hia hib hpa hpb i tbl₀ tbl₁
  simp only [obsOf, Obs.mk.injEq]
  exact ⟨respond_pub hc i tbl₀ tbl₁, pending_pub hc'.node, pub_lockedDown hc'.node,
    markerOf_pub hg hc.node i tbl₀ tbl₁, heff, work_pub ht hc.node hc'.node i tbl₀ tbl₁⟩

/-! ## The relation -/

/-- The request-shape boundary is pin-uniform: it reads the request and the selected ids. -/
theorem wfEvent_pub {x y : Node} (h : pubNode r x = pubNode r y) (i : Input) (tbl₀ tbl₁ : Enrolment) :
    wfEvent r x (i.event tbl₀) = wfEvent r y (i.event tbl₁) := by
  have hs : ∀ id, x.selected.any (·.1 == id) = y.selected.any (·.1 == id) := fun id => by
    rw [← inSel_selIds, ← inSel_selIds, pub_sel h]
  cases i with
  | request cid pin E sp es => rfl
  | refusal cid pin E pair code => rfl
  | pinless e => cases e <;> simp only [Input.event, wfEvent, hs]

/-- **No claw-back is outside the shape boundary as the rule stands.** Under
`EntryTarget.escapeRole` no selected entry acts on an unpaired candidate, so `wfEvent` admits every
claw-back, and a claw-back ends a walk only where any step does: at admission or at the horizon. -/
@[req "DUR-36"]
theorem wfEvent_clawback_escapeRole {r : Rules} (he : r.entryTarget = .escapeRole) (n : Node)
    (c : Cand) : wfEvent r n (.clawback c) = true := by
  simp [wfEvent, he]

/-- **SILENCE as a two-run relation.** `DUR-1`: "Every observable a node emits MUST be identical
between a normal-PIN and a duress-PIN request".

One trace of requests, two enrolment tables, one coupled pair of states: the two runs emit equal
observations at every step of the prefix on which both entering states are inside the concealment
horizon (`obsPair`). What carries the induction is that they stay coupled, which is
`sysStep_coupled`; this theorem concludes the equality alone. The walk also stops at the
request-shape boundary `wfEvent`: a non-hot Escape and no incoming window-close values. A
claw-back's post-check registration (`Kernel.Event.clawback`) is inside that boundary as the entry
target stands (`wfEvent_clawback_escapeRole`), answered by `respond` from `ClawbackIngress.verdict`;
the walk that stopped at every claw-back is `obsPairPre`, and `silence_pre` keeps this relation on
it.
There is no restriction on either incoming id's selected membership, nor a requirement that
selected ids be resident. Valid repeats after accepted or refused holder decisions remain covered.

The initial states are coupled and both satisfy `NodeInv` (including duplicate-free resident ids)
at their own time ratchet, assumed here and not derived from reachability; `inv_sysStep` carries it
from each state's ratchet to the next state's, at any sample. These premises narrow no state
`Kernel.Reachable.init` admits with its sweep flag clear: `silence_initial` concludes the relation
for every such state taken in both runs. Registration preserves residents;
`inv_sysStep` carries uniqueness and the opening-qualified window invariant through both kernel
ingress and budget refusal. The other rule premises are explicit: the marker keys on `DUR-5`'s
pin-uniform condition and not on the arm bit (`DEF-12`), `DUR-20`'s traversal is unconditional,
`DUR-14`'s `T` is dynamic, and `DUR-7`'s time ratchet is read at `max(ratchet, effective)` by a
hot window's close (`SPN-38`) and by the deadline driver. No premise is taken on
the trace's samples, which may step backward anywhere. With the close or the driver on the effective
sample alone, `F60`'s backward step opens a hot window below `T` in one world and not the other, and the
relation is false (`BtcPolicy.Exhibits.TwoRun.f60_ratcheted_close_alone_leaks`,
`BtcPolicy.Exhibits.TwoRun.f60_ratcheted_driver_alone_leaks`). -/
@[req "DUR-1"]
theorem silence {g : Marker} (hg : g = .committed) {gs : Guards} {cfg : Config} {r : Rules}
    (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) (tbl₀ tbl₁ : Enrolment) :
    ∀ (tr : List (Env × Input)) (a b : Sys), Coupled r a b →
      NodeInv r a.world.node a.world.node.ratchet → NodeInv r b.world.node b.world.node.ratchet →
      ∀ y ∈ obsPair g gs cfg r tbl₀ tbl₁ a b tr, y.1 = y.2 := by
  intro tr
  induction tr with
  | nil => intro a b _ _ _ y hy; cases hy
  | cons x rest ih =>
    obtain ⟨env, i⟩ := x
    intro a b hc hia hib y hy
    simp only [obsPair] at hy
    split at hy
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      obtain ⟨⟨hpa, hpb⟩, hwf⟩ := hguard
      have hwfb : wfEvent r b.world.node (i.event tbl₁) = true := by
        rw [← wfEvent_pub hc.node i tbl₀ tbl₁]; exact hwf
      rcases List.mem_cons.1 hy with rfl | hy
      · exact obsOf_eq hg ht hcl hdr hc hia hib hpa hpb i tbl₀ tbl₁
      · exact ih _ _ (sysStep_coupled ht hcl hdr hc hia hib hpa hpb i tbl₀ tbl₁).1
          (inv_sysStep ht hd hr hia (i.event tbl₀) hwf
            (fun ha => (Effective.deadlineReached_latest (preHorizon_below hdr hpa ha)).2))
          (inv_sysStep ht hd hr hib (i.event tbl₁) hwfb
            (fun ha => (Effective.deadlineReached_latest (preHorizon_below hdr hpb ha)).2)) y hy
    · cases hy

/-! ## The initial boundary: `unarmedT` is ghost state

`silence` takes `NodeInv` on its initial states, and `NodeInv.unarmed` asks an unarmed node to hold
its `T` as `Node.unarmedT`. `Kernel.Reachable.init` asks no such thing: it admits any node that is
not armed and holds no candidate and no Carrier, whatever its `unarmedT`. No transition reads the
field except a holder decision, through `Kernel.unarmedDeadline`, and only to compute the `unarmedT`
it leaves: no other field a step writes, no effect and no observation depends on it. The coupling
(`pubNode`) and `NodeInv.unarmed` read it as proof state. So a run's observations do not depend on
the `unarmedT` it starts from, and an initial state can be given its `T` there without changing a
single one. -/

/-- A composed state with its node's `unarmedT` replaced. -/
def withUnarmedT (s : Sys) (u : Wall) : Sys :=
  { s with world := { s.world with node := { s.world.node with unarmedT := u } } }

/-- One composed step from two states that differ only in `unarmedT` leaves two states that differ
only in `unarmedT`, and emits the same effects. -/
theorem sysStep_unarmedT (gs : Guards) (cfg : Config) (r : Rules) (env : Env) (s : Sys)
    (u v : Wall) (e : Event) :
    withUnarmedT (sysStep gs cfg r env (withUnarmedT s u) e).1 v =
        withUnarmedT (sysStep gs cfg r env s e).1 v ∧
      (sysStep gs cfg r env (withUnarmedT s u) e).2 = (sysStep gs cfg r env s e).2 := by
  obtain ⟨⟨n, x⟩, l⟩ := s
  cases e <;> dsimp only [sysStep, step, withUnarmedT, budgetRefusal, accept, refuse, receipt,
    firePass, ladderPass, packageAccepted, send, settle, prune, tick, receivePartial, holderDecision,
    clawback] <;>
    (repeat' split) <;> first | exact ⟨rfl, rfl⟩ | contradiction

/-- One step's observation reads no `unarmedT`, before the step or after it. -/
theorem obsOf_unarmedT (g : Marker) (cfg : Config) (r : Rules) (env : Env) (a b : Sys)
    (u v : Wall) (effs : List Effect) (e : Event) :
    obsOf g cfg r env (withUnarmedT a u) (withUnarmedT b v) effs e = obsOf g cfg r env a b effs e :=
  rfl

/-- The two runs walked together emit the same observations, and stop at the same step, whatever
`unarmedT` either starts from. -/
theorem obsPair_unarmedT (g : Marker) (gs : Guards) (cfg : Config) (r : Rules)
    (tbl₀ tbl₁ : Enrolment) :
    ∀ (tr : List (Env × Input)) (a b : Sys) (u v : Wall),
      obsPair g gs cfg r tbl₀ tbl₁ (withUnarmedT a u) (withUnarmedT b v) tr =
        obsPair g gs cfg r tbl₀ tbl₁ a b tr := by
  intro tr
  induction tr with
  | nil => intro _ _ _ _; rfl
  | cons x rest ih =>
    obtain ⟨env, i⟩ := x
    intro a b u v
    have step (s : Sys) (u : Wall) (e : Event) : ∃ u',
        (sysStep gs cfg r env (withUnarmedT s u) e).1 =
            withUnarmedT (sysStep gs cfg r env s e).1 u' ∧
          (sysStep gs cfg r env (withUnarmedT s u) e).2 = (sysStep gs cfg r env s e).2 :=
      ⟨_, (sysStep_unarmedT gs cfg r env s u _ e).1, (sysStep_unarmedT gs cfg r env s u u e).2⟩
    obtain ⟨u', ha, hea⟩ := step a u (i.event tbl₀)
    obtain ⟨v', hb, heb⟩ := step b v (i.event tbl₁)
    have hpa : preHorizon r env (withUnarmedT a u).world.node = preHorizon r env a.world.node := rfl
    have hpb : preHorizon r env (withUnarmedT b v).world.node = preHorizon r env b.world.node := rfl
    have hw : wfEvent r (withUnarmedT a u).world.node (i.event tbl₀) =
        wfEvent r a.world.node (i.event tbl₀) := rfl
    simp only [obsPair, hpa, hpb, hw, ha, hb, hea, heb, obsOf_unarmedT, ih]

/-- **`silence` at every initial state the kernel admits with its sweep flag clear.**
`Kernel.Reachable.init` admits a node that is not armed and holds no candidate and no Carrier
(`hi`, its conjunction as written); taken with its sweep flag clear (`hs`), any ledger and any
exposure history, and run under both enrolments, it emits equal observations at every step of
`obsPair`.

The premises `silence` grew with the clock family (`ADR-0026`) narrow none of these states.
`Coupled` carries `unarmedT`, which one state taken twice satisfies (`coupled_refl`).
`NodeInv.selWin` holds of a node with no candidate. `NodeInv.unarmed` holds once the state
carries its `T` as its `unarmedT`, and `obsPair_unarmedT` makes that a change no observation
sees. `hs` is the `sweep` clause's requirement on the initial node, and that clause predates the
clock family: `Reachable.init` does not clear the sweep flag, and no state that leaves it set is
covered here. -/
theorem silence_initial {g : Marker} (hg : g = .committed) {gs : Guards} {cfg : Config}
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) (tbl₀ tbl₁ : Enrolment) (s : Sys)
    (hi : s.world.node.armed = false ∧ s.world.node.cands = [] ∧ s.world.node.carriers = [])
    (hs : s.world.node.sweepActive = false) :
    ∀ (tr : List (Env × Input)), ∀ y ∈ obsPair g gs cfg r tbl₀ tbl₁ s s tr, y.1 = y.2 := by
  intro tr y hy
  have hinv := nodeInv_initial (r := r) (withUnarmedT s s.world.node.T).world.node
    (withUnarmedT s s.world.node.T).world.node.ratchet hi.2.1 hi.1 hs rfl
  rw [← obsPair_unarmedT g gs cfg r tbl₀ tbl₁ tr s s s.world.node.T s.world.node.T] at hy
  exact silence hg ht hd hr hcl hdr tbl₀ tbl₁ tr _ _ (coupled_refl _) hinv hinv y hy

/-! ## The earlier domain: restriction

Before claw-back ingress was admitted, the walk stopped at `wfEventPre`, which refuses every
claw-back. `obsPairPre` is that walk. It is a prefix of `obsPair` on every trace and every pair of
states (`obsPairPre_prefix`), so the relation `silence` concludes over the expanded walk holds over
the earlier one under the same premises (`silence_pre`), and on a trace with no claw-back the two
walks are one (`obsPairPre_eq`). -/

/-- The two runs walked together with the earlier request-shape boundary. -/
def obsPairPre (g : Marker) (gs : Guards) (cfg : Config) (r : Rules) (tbl₀ tbl₁ : Enrolment) :
    Sys → Sys → List (Env × Input) → List (Obs × Obs)
  | _, _, [] => []
  | a, b, (env, i) :: rest =>
    if preHorizon r env a.world.node && preHorizon r env b.world.node &&
        wfEventPre a.world.node (i.event tbl₀) then
      (obsOf g cfg r env a (sysStep gs cfg r env a (i.event tbl₀)).1
          (sysStep gs cfg r env a (i.event tbl₀)).2 (i.event tbl₀),
        obsOf g cfg r env b (sysStep gs cfg r env b (i.event tbl₁)).1
          (sysStep gs cfg r env b (i.event tbl₁)).2 (i.event tbl₁)) ::
        obsPairPre g gs cfg r tbl₀ tbl₁ (sysStep gs cfg r env a (i.event tbl₀)).1
          (sysStep gs cfg r env b (i.event tbl₁)).1 rest
    else []

/-- The earlier walk is a prefix of the expanded one. -/
theorem obsPairPre_prefix (g : Marker) (gs : Guards) (cfg : Config) (r : Rules)
    (tbl₀ tbl₁ : Enrolment) :
    ∀ (tr : List (Env × Input)) (a b : Sys),
      obsPairPre g gs cfg r tbl₀ tbl₁ a b tr <+: obsPair g gs cfg r tbl₀ tbl₁ a b tr := by
  intro tr
  induction tr with
  | nil => intro _ _; exact List.prefix_refl _
  | cons x rest ih =>
    obtain ⟨env, i⟩ := x
    intro a b
    simp only [obsPairPre, obsPair]
    by_cases hg : (preHorizon r env a.world.node && preHorizon r env b.world.node &&
        wfEventPre a.world.node (i.event tbl₀)) = true
    · have hg' : (preHorizon r env a.world.node && preHorizon r env b.world.node &&
          wfEvent r a.world.node (i.event tbl₀)) = true := by
        simp only [Bool.and_eq_true] at hg ⊢
        exact ⟨hg.1, wfEventPre_le r _ _ hg.2⟩
      rw [if_pos hg, if_pos hg']
      exact List.cons_prefix_cons.2 ⟨rfl, ih _ _⟩
    · rw [if_neg hg]; exact List.nil_prefix

/-- On a trace that presents no claw-back, the two walks are one. -/
theorem obsPairPre_eq (g : Marker) (gs : Guards) (cfg : Config) (r : Rules)
    (tbl₀ tbl₁ : Enrolment) :
    ∀ (tr : List (Env × Input)), (∀ x ∈ tr, ∀ c, x.2 ≠ .pinless (.clawback c)) → ∀ (a b : Sys),
      obsPairPre g gs cfg r tbl₀ tbl₁ a b tr = obsPair g gs cfg r tbl₀ tbl₁ a b tr := by
  intro tr
  induction tr with
  | nil => intro _ _ _; rfl
  | cons x rest ih =>
    obtain ⟨env, i⟩ := x
    intro hn a b
    have hw : wfEventPre a.world.node (i.event tbl₀) = wfEvent r a.world.node (i.event tbl₀) := by
      cases i with
      | request => rfl
      | refusal => rfl
      | pinless e =>
        cases e with
        | clawback c => exact absurd rfl (hn _ (List.mem_cons_self ..) c)
        | _ => rfl
    simp only [obsPairPre, obsPair, hw,
      ih (fun y hy => hn y (List.mem_cons_of_mem _ hy))]

/-- **`silence` on the earlier domain.** Under `silence`'s premises, the two runs emit equal
observations at every step of the walk that stops at every claw-back, which is the statement
`silence` carried before claw-back ingress was admitted. -/
@[req "DUR-1"]
theorem silence_pre {g : Marker} (hg : g = .committed) {gs : Guards} {cfg : Config} {r : Rules}
    (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) (tbl₀ tbl₁ : Enrolment) :
    ∀ (tr : List (Env × Input)) (a b : Sys), Coupled r a b →
      NodeInv r a.world.node a.world.node.ratchet → NodeInv r b.world.node b.world.node.ratchet →
      ∀ y ∈ obsPairPre g gs cfg r tbl₀ tbl₁ a b tr, y.1 = y.2 :=
  fun tr a b hc hia hib y hy =>
    silence hg ht hd hr hcl hdr tbl₀ tbl₁ tr a b hc hia hib y
      ((obsPairPre_prefix g gs cfg r tbl₀ tbl₁ tr a b).subset hy)

namespace RegistrationCases
open Kernel.RegistrationCases

def observerChecks (r : Rules) : Bool :=
  let before := Ledger.RegistrationCases.accepted r
  let cfg := Ledger.RegistrationCases.cfg
  [false, true].all fun d =>
    let conflict := Event.accept 11 d (Wall.sample 200) c1 e2
    respond r cfg envBack before conflict == .refused .PSBT_INCONSISTENT &&
    respond r cfg envBack before (.accept 10 d (Wall.sample 200) c1 e2) ==
      .refused .NONCE_REPLAYED &&
    respond r cfg envBack { before with world := { before.world with node :=
      { before.world.node with lockedDown := true } } } conflict == .refused .FRAUD_SUSPECTED &&
    respond r { cfg with cap := 0 } envBack before
      (.accept 11 d (Wall.sample 200) c2 e1) == .refused .HOT_VELOCITY_EXCEEDED &&
    respond r cfg envBack before (.accept 11 d (Wall.sample 1) c1 e2) ==
      .refused .COMMITMENT_EXPIRED

/-- Actual traversal order for a compatible replay, after registration has retained residents.
Both a shrink and a non-shrink traverse the same resident ids once, under both PINs. -/
def workChecks (r : Rules) : Bool :=
  [false, true].all fun armed =>
    let n := if armed then scheduleBefore r else (lifecycle r).node
    let before : Sys := { world := { node := n, exposure := [] }, led := [] }
    [false, true].all fun d =>
      let ev := Event.accept 11 d (Wall.sample 200) c1 e1
      let after := (sysStep Ledger.current Ledger.RegistrationCases.cfg r env0 before ev).1
      work r env0 before after ev == [.visit 1, .visit 2]

end RegistrationCases

namespace RefusalCases
open Kernel.RegistrationCases

def cfg : Config := { cap := 1000, window := 120 }
def initial : Sys := { world := w0, led := [] }
def normal : Enrolment := fun _ => false
def duress : Enrolment := fun pin => pin == 1

/-- Both the refused ingress and its live holder decision precede the horizon; the fire pass
also lies before `T = 95`. Pin 0's initial registration is normal in both enrolments. -/
def trace (bound : Bool) : List (Env × Input) :=
  [(env0, .request 10 0 (Wall.sample 200) c1 e1),
   (env0, .refusal 11 1 (Wall.sample 200) (Kernel.RefusalCases.binding bound)
     (if bound then .EXPIRY_TOO_SHORT else .BAD_PIN)),
   (envBack, .pinless (.receipt 11 1)), (envAt 70 30, .pinless .firePass)]

def observations (g : Marker) (r : Rules) (bound : Bool) : List (Obs × Obs) :=
  obsPair g Ledger.current cfg r normal duress initial initial (trace bound)

def checks (g : Marker) (r : Rules) : Bool :=
  [false, true].all fun bound =>
    let os := observations g r bound
    os.length == (trace bound).length && os.all (fun o => o.1 == o.2) &&
    os.map (·.1.marker) == [false, false, true, false] &&
    os.map (·.1.ops) == [[.visit 1, .visit 2], [],
      (if bound then [.select 2, .visit 1, .visit 2] else [.visit 1, .visit 2]), []] &&
    os.map (·.1.resp) == [.accepted 1 env0.eff c1.fireAt,
      .refused (if bound then .EXPIRY_TOO_SHORT else .BAD_PIN), .ack, .silent]

end RefusalCases

namespace AcceptanceTimesCases
open Kernel.RegistrationCases (A cand envAt)

/-- Spelled rule, marker and ledger guard values keep this trace independent of the values
that the workflow flips in the owning modules. -/
def rules : Rules := Kernel.EntryTargetCases.rules .idAlone
def guards : Guards :=
  { settlement := .retainOnMempool, release := .acceptedAdmission, refund := .onCollection }
def cfg : Config := { cap := 1000, window := 120 }
def initial : Sys := { world := { node := { A with holdSecs := 300 }, exposure := [] }, led := [] }
def tblD : Enrolment := fun p => p == 1
def tblN : Enrolment := fun _ => false
def spend : Cand := cand 61 { id := 360, inputs := [60], outflow := 10 } true (some 310) 900
def escape : Cand := cand 62 { id := 361, inputs := [60, 61], outflow := 0 } false none 900

/-- Ordinary acceptance at 10, a staged refusal at 20 naming the spend as its Escape,
that refusal's holder decision at 100, and an accepted repeat at 110. Under
`Registration.preserve`, while the pair is resident, the response reads the recorded instants
10 and 310 in both enrolments, although the selected entry under `EntryTarget.idAlone` writes
different resident fire times. The full observation walk reaches the accepted repeat inside
the concealment horizon. -/
@[req "SPN-34"]
def trace : List (Env × Input) :=
  [(envAt 10 10, .request 71 0 (Wall.sample 900) spend escape),
   (envAt 20 20, .refusal 90 1 (Wall.sample 900) (some (80, spend.id)) .HOT_VELOCITY_EXCEEDED),
   (envAt 100 100, .pinless (.receipt 90 1)),
   (envAt 110 110, .request 72 0 (Wall.sample 900) spend escape)]

def entering (tbl : Enrolment) : Sys :=
  (sysRun guards cfg rules initial ((trace.take 3).map fun x => (x.1, x.2.event tbl))).1

/-- `rules`, spelled with `EntryTarget.idAlone`, meets each rule premise `silence` takes. -/
@[req "SPN-34"]
theorem acceptanceTimes_target_premises :
    rules.traversal = .always ∧ rules.dynamics = .dynamic ∧ rules.registration = .preserve ∧
    rules.closeTime = .ratchet ∧ rules.driverTime = .ratchet := by
  decide

@[req "SPN-34"]
theorem accepted_repeat_keeps_instants_under_idAlone :
    (obsPair .committed guards cfg rules tblD tblN initial initial trace).length = trace.length ∧
    respond rules cfg (envAt 110 110) (entering tblD)
      (.accept 72 false (Wall.sample 900) spend escape) =
        .accepted 61 (envAt 10 10).eff (some (Wall.sample 310)) ∧
    respond rules cfg (envAt 110 110) (entering tblN)
      (.accept 72 false (Wall.sample 900) spend escape) =
        .accepted 61 (envAt 10 10).eff (some (Wall.sample 310)) ∧
    ((entering tblD).world.node.cands.find? (·.id == spend.id)).map (·.fireAt) ≠
      ((entering tblN).world.node.cands.find? (·.id == spend.id)).map (·.fireAt) := by
  decide +kernel

end AcceptanceTimesCases

end BtcPolicy.Silence
