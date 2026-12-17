prelude
import Lean.Attributes

/-! `@[req "POL-20"]` links a Lean declaration to the requirement it formalizes (`ADR-0023`).
The gate reads the tags to emit the requirement index; no other manifest exists. -/

open Lean

namespace S25

syntax (name := req) "req " str : attr

/-- The requirement identifier a declaration formalizes. One declaration, one identifier. -/
initialize reqAttr : ParametricAttribute String ←
  registerParametricAttribute {
    name := `req
    descr := "the requirement identifier this declaration formalizes"
    getParam := fun _ stx =>
      match stx with
      | `(attr| req $s:str) => pure s.getString
      | _ => throwError "expected @[req \"XXX-n\"]"
  }

end S25
