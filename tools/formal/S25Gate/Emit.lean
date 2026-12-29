import Lean.Data.Json
import S25Gate.Render

/-! The two emitters, as library functions so that the gate walks their constants with the rest of the
project. They stand apart from the gate because `tools/check_formal.sh` lets no other module than
`S25Gate/Exe.lean` name the compiler attribute it scans for. -/

open Lean

namespace S25.Emit

/-- `lake exe render` — one JSON object per marked region, for `tools/check_regions.py`. -/
def renderMain : IO UInt32 := do
  for r in S25.Render.regions do
    IO.println (Json.mkObj [("decl", r.decl), ("kind", r.kind), ("home", r.home), ("text", r.text)]).compress
  return 0

/-- `lake exe values` — one JSON object per emitted value, for `tools/check_copies.py`. -/
def valuesMain : IO UInt32 := do
  for v in S25.Render.values do
    IO.println (Json.mkObj [("decl", v.decl), ("req", v.req), ("part", v.part), ("value", v.value)]).compress
  return 0

end S25.Emit
