import S25Proofs
import S25Exhibits.GateTable

/-! The marked regions and the emitted values (`ADR-0023` decisions 1 and 5).

A **region** is what the lines between `<!-- formal: <decl> -->` and `<!-- /formal -->` in a document
must contain, computed from the declaration named; `home` names the requirement that holds it. An
**emitted value** is a figure a declaration owns, which `tools/check_copies.py` compares to the
figure inline in the owning sentence and in every copy of it. -/

namespace S25.Render

structure Region where
  decl : String
  kind : String
  home : String
  text : String

structure Value where
  decl : String
  req : String
  value : String
  part : String

/-! ## `SPN-5`'s gate table -/

def codeName (code : SignCode) : String :=
  ((toString (repr code)).splitOn ".").getLast!

def outcomeText (o : Exhibits.GateOutcome) : String :=
  match o.refusal with
  | some (code, check) => s!"`{codeName code}` / `{check}`"
  | none => s!"HTTP {o.status}"

/-- Gates whose failure column is prose: a verdict returned or a family of policy codes. -/
def proseRows : List String := ["19", "20", "21", "22", "25", "30"]

def refusalCell (label : String) (cases : List Exhibits.GateOutcome) : String :=
  if proseRows.contains label then "" else "; ".intercalate (cases.map outcomeText).eraseDups

def column (cases : List Exhibits.GateOutcome) (read : Exhibits.GateOutcome → Bool) (yes : String) : String :=
  match (cases.map read).eraseDups with
  | [value] => if value then s!"`{yes}`" else "`no`"
  | _ => ""

/-- One row. A marker's label is a dash, and gate 18 is the withdrawn row. Gate 22 refuses locally
except for the per-transaction Hot cap. -/
def gateRow (row : String × List Exhibits.GateOutcome) : String :=
  let (label, cases) := row
  match label with
  | "consume" => "| — | | | `consumed` | | |"
  | "release" | "preflight" => "| — | | | | | |"
  | "18" | "26" => s!"| {label} | | — | — | — | — |"
  | "22" =>
    let staged := (cases.filter (·.stages)).filterMap (·.refusal) |>.map (fun r => s!"`{codeName r.1}`")
    s!"| 22 | | | `consumed` | only {", ".intercalate staged} | only {", ".intercalate staged} |"
  | _ =>
    s!"| {label} | | {refusalCell label cases} | {column cases (·.consumed) "consumed"} | " ++
      s!"{column cases (·.propagates) "yes"} | {column cases (·.stages) "yes"} |"

/-- A `match` region: the `#` column is the key, and the refusal and the three decided columns are
read off `Exhibits.gateOutcomes`. -/
@[req "SPN-5"]
def spn5Gates : Region :=
  { decl := "S25.Render.spn5Gates", kind := "match", home := "SPN-5",
    text := "\n".intercalate (Exhibits.gateOutcomes.map gateRow) }

/-! ## `API-14`'s refusal inventory -/

/-- The refusals a decoded `/sign` request can meet, one per distinct code and check. -/
def signRefusals : List Refusal := [
  .lockdown, .coordinator, .nonceShape, .version, .expiry, .nonceReplay, .nonceCapacity, .outboxCapacity,
  .horizon, .pin, .pinBudget, .storeCapacity, .txShape, .unknownInput, .destination, .fee, .hotBudget,
  .sighash, .userSignature, .prevout, .replacement, .txClass, .hotVelocity, .schedule, .signing, .identity,
  .candidateCapacity, .refreshSubordinated, .refreshTooSoon, .refreshRate]

@[req "API-14"]
def api14Checks : Region :=
  { decl := "S25.Render.api14Checks", kind := "render", home := "API-14",
    text := "\n".intercalate (["| code | check |", "|---|---|"] ++
      (signRefusals.map (fun r =>
        let (code, check) := r.signCodeCheck
        s!"| `{codeName code}` | `{check}` |")).eraseDups) }

/-- Every region a document may carry. A region emitted and rendered nowhere is a red gate. -/
def regions : List Region := [spn5Gates, api14Checks]

/-! ## Emitted values -/

open Figures

@[req "POL-20"]
def c0Formula : String := s!"({upperMultiple} − {c0Numerator}/t)"

def shapesText : String := ", ".intercalate (shapes.map fun (t, n) => s!"{t}-of-{n}")

/-- `SPN-30`'s re-test refusal, with the code and check the registration path returns. -/
@[req "SPN-30"]
def retestSentence : String :=
  let (code, check) := Refusal.schedule.signCodeCheck
  s!"refusing `{codeName code}` / `{check}` as a registration refusal"

def v (decl req value : String) (part : String := "") : Value :=
  { decl := "S25." ++ decl, req, value, part }

def defaults : Limits := {}

def values : List Value :=
  [ v "Figures.minT" "CHN-2" (toString minT),
    v "Figures.coefficient" "CHN-2" (toString coefficient),
    v "Figures.offset" "CHN-2" (toString offset),
    v "Figures.maxT" "CHN-2" (toString maxT),
    v "Figures.maxN" "CHN-2" (toString maxN),
    v "Figures.nodeLimit" "CHN-2" (toString nodeLimit),
    v "Figures.shapes" "CHN-2" shapesText,
    v "Figures.typeFlagBit" "CHN-4" (toString typeFlagBit),
    v "Figures.secondsPerUnit" "CHN-4" (toString secondsPerUnit),
    v "Figures.minUnits" "CHN-4" (toString minUnits),
    v "Figures.maxUnits" "CHN-4" (toString maxUnits),
    v "Figures.defaultUnits" "CHN-4" (toString defaultUnits),
    v "Figures.defaultNSequence" "CHN-4" (toString defaultNSequence),
    v "Figures.defaultDays" "CHN-4" (toString defaultDays),
    v "Figures.upperMultiple" "POL-20" (toString upperMultiple),
    v "Figures.c0Numerator" "POL-20" (toString c0Numerator),
    v "Render.c0Formula" "POL-20" c0Formula,
    v "Figures.past" "NCH-12" (toString past),
    v "Figures.future" "NCH-12" (toString future),
    v "Figures.pruneOffset" "NCH-13" (toString pruneOffset),
    v "Figures.spendPad" "NCH-21" (toString spendPad),
    v "Figures.refreshPad" "NCH-21" (toString refreshPad),
    v "Figures.envelopeBytes" "NCH-43" (toString envelopeBytes),
    v "Figures.partialPayload" "NCH-43" (toString partialPayload),
    v "Figures.partialWire" "NCH-43" (toString partialWire),
    v "Figures.defaultMaxMessage" "NCH-43" (toString defaultMaxMessage),
    v "Figures.maxPayload" "NCH-43" (toString (maxPayload defaultMaxMessage)),
    v "Figures.coverageFloor" "MAN-9" (toString coverageFloor),
    v "Figures.coverageCeiling" "MAN-9" (toString coverageCeiling),
    v "Figures.defaultCombineSlack" "MAN-7" (toString defaultCombineSlack),
    v "Figures.defaultDeliveryHorizon" "MAN-7" (toString defaultDeliveryHorizon),
    v "Figures.defaultExportWindow" "MAN-7" (toString defaultExportWindow),
    v "Figures.standardWait" "MAN-27" (toString standardWait),
    v "Figures.defaultEpsilon" "MAN-7" (toString defaultEpsilon),
    v "Figures.standardFloor" "SEC-37" (toString standardFloor),
    v "Figures.standardAge" "MAN-9" (toString standardAge),
    v "Figures.maxAncestors" "STO-7" (toString maxAncestors),
    v "Figures.maxEdges" "STO-7" (toString maxEdges),
    v "Figures.maxComparisons" "STO-7" (toString maxComparisons),
    v "Figures.retirementDepth" "STO-7" (toString retirementDepth),
    v "Limits" "STO-7" (toString defaults.candidates) "candidates",
    v "Limits" "STO-7" (toString (defaults.candidateBytes / 1048576)) "candidateMiB",
    v "Limits" "STO-7" (toString defaults.pendingSlots) "pendingSlots",
    v "Limits" "STO-7" (toString defaults.ledgerSlots) "ledgerSlots",
    v "Limits" "STO-7" (toString defaults.nonceSlots) "nonceSlots",
    v "Limits" "STO-7" (toString (defaults.outboxBytes / 1048576)) "outboxMiB",
    v "Limits" "STO-7" (toString (defaults.relayBytes / 1048576)) "relayMiB",
    v "Limits" "STO-7" (toString defaults.alerts) "alerts",
    v "Figures.keyBytes" "MAN-16" (toString keyBytes),
    v "Figures.keyBits" "MAN-16" (toString keyBits),
    v "Figures.pinMaxBytes" "MAN-20" (toString pinMaxBytes),
    v "Figures.slotSaltBytes" "MAN-21" (toString slotSaltBytes),
    v "Figures.slotPasses" "MAN-21" (toString slotPasses),
    v "Figures.slotMemKib" "MAN-21" (toString slotMemKib),
    v "Figures.slotLanes" "MAN-21" (toString slotLanes),
    v "Figures.slotOutputBytes" "MAN-21" (toString slotOutputBytes),
    v "Figures.deltaWindow" "WTC-6" (toString deltaWindow),
    v "Figures.settledDepth" "WTC-7" (toString settledDepth),
    v "Figures.coinbaseMaturity" "OPR-33" (toString coinbaseMaturity),
    v "Figures.clearOffset" "OPR-33" (toString clearOffset),
    v "Figures.extraFormula" "OPR-38" extraFormula,
    v "Render.retestSentence" "SPN-30" retestSentence ]

end S25.Render
