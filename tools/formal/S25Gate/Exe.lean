import Lean
import S25Gate.Emit
import S25Exhibits

/-! The gate, as a library function so that it walks its own constants with the rest of the project
(`ADR-0023` decision 3). The executable roots `Gate.lean`, `Render.lean` and `Values.lean` are one
import and one `main` each, and `tools/check_formal.sh` holds them to that. The emitters are in
`S25Gate/Emit.lean`: this module names `csimp`, which the script refuses in every other one.

For every constant a project module declares, tagged or not, the gate collects the axioms it
depends on and refuses anything outside `propext`, `Classical.choice` and `Quot.sound`; an axiom
the project declares, written or minted by `native_decide`; and an `implemented_by` or `extern`
attribute, so the emitters print what the kernel proved about. The one override it accepts is the
one Lean writes for the constructor number of a type (`isGeneratedCtorIdx`). For the same reason it
refuses a `csimp` lemma, an `init` procedure, an `unsafe`, `partial` or `opaque` declaration, and a body the compiler
takes in the place of a function by its name (`isGeneratedRec`). It refuses a tag that is not an
identifier, and an empty index, because a gate over nothing is `DEF-16`'s green check. It prints
the requirement index, one JSON object per tagged declaration, and writes `.lake/declarations.txt`,
the declaration list a citation resolves against. Exit 0 = every project constant is within policy. -/

open Lean

namespace S25.Exe

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<gate>", fileMap := default }
  let (axioms, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env := env }
  pure axioms

/-- Lean 4.37.1 names the axiom it mints for `native_decide` `<decl>._native.native_decide.ax_…`.
Named here only for the refusal message: every project axiom is refused, minted or written. -/
def isNativeDecideAxiom (a : Name) : Bool :=
  match a with
  | .str (.str (.str _ "_native") "native_decide") ax => ax.startsWith "ax_"
  | _ => false

/-- `XXX-n` or `ADR-nnnn`. -/
def wellFormedId (s : String) : Bool :=
  match s.splitOn "-" with
  | [prefix_, num] =>
      prefix_.length > 0 && prefix_.all Char.isUpper && num.length > 0 && num.all Char.isDigit
  | _ => false

def underLambdas : Expr → Expr
  | .lam _ _ body _ => underLambdas body
  | e => e

/-- Whether `impl` is the override Lean writes for `n`, the constructor number `T.ctorIdx` of an
inductive type `T` (`Lean/Meta/Constructions/CtorIdx.lean`). Lean writes neither when the name is
taken, so a source can declare the pair itself and the names prove nothing: the bodies are read.
The kernel's body must be `T.casesOn` of the last argument, giving each constructor its own number,
and the compiled one `getObjTagNat` of the last argument, which reads that number from the object.
Both must have as many lambdas as `T` has parameters and indices, and one: with another count "the
last argument" is not the same one in the two bodies.
A type with one constructor gets no override from Lean: its value can be stored as the field
alone, whose tag is another number. -/
def isGeneratedCtorIdx (env : Environment) (n impl : Name) : Bool := Id.run do
  let .str t "ctorIdx" := n | return false
  let some (.inductInfo type) := env.find? t | return false
  let some (.defnInfo proved) := env.find? n | return false
  let some (.defnInfo compiled) := env.find? impl | return false
  let cases := underLambdas proved.value
  let args := cases.getAppArgs
  let major := type.numParams + 1 + type.numIndices
  let numbers := args.extract (major + 1) args.size |>.map underLambdas
  let tag := underLambdas compiled.value
  return impl == .str n "_impl" && env.getModuleIdxFor? t == env.getModuleIdxFor? n
    && type.numCtors != 1
    && cases.getAppFn.isConstOf (.str t "casesOn") && isCasesOnRecursor env (.str t "casesOn")
    && args[major]? == some (.bvar 0)
    && numbers == (Array.range type.numCtors).map mkRawNatLit
    && compiled.type == proved.type
    && proved.value.getNumHeadLambdas == major && compiled.value.getNumHeadLambdas == major
    && tag.isAppOfArity ``getObjTagNat 2 && tag.appArg! == .bvar 0

/-- Whether `n` is the body Lean compiles for a structurally recursive function `f`: the equation of
`f` as written, each recursive call renamed (`Lean/Elab/PreDefinition/Basic.lean`). The compiler
takes `f._unsafe_rec` for any `f` whenever a declaration has that name, so the name proves nothing. -/
def isGeneratedRec (env : Environment) (n : Name) : Bool := Id.run do
  let some f := Compiler.isUnsafeRecName? n | return false
  let some (.defnInfo proved) := env.find? f | return false
  let some (.defnInfo compiled) := env.find? n | return false
  let some written := Elab.Structural.eqnInfoExt.find? env f | return false
  return proved.safety == DefinitionSafety.safe && compiled.type == proved.type
    && compiled.value == written.value.replace fun
      | .const g us => if written.declNames.contains g then some (.const (Compiler.mkUnsafeRecName g) us) else none
      | _ => none

/-- The two declarations of the project the kernel does not unfold: the attribute behind `@[req]`,
and the gate itself. No emitter reads either for a value it prints. -/
def unproved : List Name := [``S25.reqAttr, `S25.Exe.gateMain]

/-- What the kernel does not unfold in `info`, so a program that runs it prints what nothing proved. -/
def unfolds? (info : ConstantInfo) : Option String :=
  match info with
  | .opaqueInfo _ => some "opaque"
  | .defnInfo d => match d.safety with
    | .safe => none
    | .unsafe => some "unsafe"
    | .partial => some "partial"
  | _ => if info.isUnsafe then some "unsafe" else none

def libraries : List Name := [`S25Core, `S25Proofs, `S25Exhibits, `S25Gate]

/-- A constant is the project's when a module of the four libraries declares it, whatever namespace
the declaration chose. -/
def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => libraries.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
  | none => false

unsafe def gateMain : IO UInt32 := do
  enableInitializersExecution
  -- `lake exe` sets no LEAN_PATH for the program it runs; run from `tools/formal`.
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  withImportModules #[{ module := `S25Gate }] {} (trustLevel := 0) fun env => do
    let mut found : Array (Name × String) := #[]
    let mut declared : Array String := #[]
    let mut failures := 0
    -- The overrides accepted below, which are themselves `unsafe`.
    let generated : NameSet := env.constants.fold (init := {}) fun found n _ =>
      match Compiler.implementedByAttr.getParam? env n with
      | some impl => if inProject env n && isGeneratedCtorIdx env n impl then found.insert impl else found
      | none => found
    for (n, info) in env.constants.toList do
      if let some req := S25.reqAttr.getParam? env n then
        found := found.push (n, req)
        if !(wellFormedId req) then
          IO.eprintln s!"FAIL  {n} is tagged @[req \"{req}\"], which is not an identifier"
          failures := failures + 1
        -- A theorem is never conformance (decision 2): the textual scan sees the source, this
        -- sees the tag as Lean read it, string escapes and all.
        if req.startsWith "CNF-" then
          IO.eprintln s!"FAIL  {n} is tagged @[req \"{req}\"], a conformance item; a theorem is never conformance"
          failures := failures + 1
      if inProject env n then
        -- The declaration list a citation resolves against (`tools/check_citations.py`); what it
        -- holds is ADR-0023 decision 1's.
        if !n.isInternalDetail then
          declared := declared.push n.toString
        let isAxiom := match info with | .axiomInfo _ => true | _ => false
        -- No project axiom, tagged or not, in any namespace, minted or written (ADR-0023 decision 3).
        if isAxiom then
          let how := if isNativeDecideAxiom n then " (minted by native_decide)" else ""
          IO.eprintln s!"FAIL  {n} is an axiom{how}; the project declares none"
          failures := failures + 1
        -- The axiom policy holds for every project constant, not only tagged ones: a `csimp`
        -- lemma proved by `sorry` is untagged, yet it reroutes the emitters past a tagged
        -- definition.
        let ax ← axiomsOf env n
        let bad := ax.filter (fun a => !(allowed.contains a))
        if !bad.isEmpty then
          IO.eprintln s!"FAIL  {n} depends on {bad.toList}"
          failures := failures + 1
        -- The emitters print what the kernel proved about: no compiled-evaluation override but
        -- Lean's own for a constructor number, read from the attributes as Lean recorded them, so
        -- a macro that expands to one is seen where a source grep is not.
        if let some impl := Compiler.implementedByAttr.getParam? env n then
          if !(isGeneratedCtorIdx env n impl) then
            IO.eprintln s!"FAIL  {n} has an implemented_by attribute; the emitters must print what the kernel proved about"
            failures := failures + 1
        if (getExternAttrData? env n).isSome then
          IO.eprintln s!"FAIL  {n} has an extern attribute; the emitters must print what the kernel proved about"
          failures := failures + 1
        -- `@[init f] def x : T := v` runs `f` at start and gives `x` its result, while the kernel keeps
        -- `v`. `initialize` writes the same attribute; the tag attribute is the one use of it here.
        if n != ``S25.reqAttr && ((regularInitAttr.getParam? env n).isSome || (builtinInitAttr.getParam? env n).isSome) then
          IO.eprintln s!"FAIL  {n} has an init attribute; the emitters must print what the kernel proved about"
          failures := failures + 1
        if (Compiler.isUnsafeRecName? n).isSome then
          if !(isGeneratedRec env n) then
            IO.eprintln s!"FAIL  {n} has the name of a body the compiler takes for another; the emitters must print what the kernel proved about"
            failures := failures + 1
        else if let some why := unfolds? info then
          if !(unproved.contains n || generated.contains n) then
            IO.eprintln s!"FAIL  {n} is {why}; the emitters must print what the kernel proved about"
            failures := failures + 1
    -- A `csimp` lemma is proved, but it replaces a function of any library in what the compiler runs.
    for (module, idx) in env.header.moduleNames.zipIdx do
      if libraries.any (·.isPrefixOf module) then
        for entry in Compiler.CSimp.ext.ext.getModuleEntries env idx do
          let lemma := match entry with | .global e | .scoped _ e => e.thmName
          IO.eprintln s!"FAIL  {lemma} has a csimp attribute; the emitters must print what the kernel proved about"
          failures := failures + 1
    -- stdout is the requirement index, so the declaration list goes to a file of its own.
    IO.FS.writeFile ".lake/declarations.txt" ("\n".intercalate (declared.qsort (· < ·)).toList ++ "\n")
    let tagged := found.qsort (fun a b => a.1.toString < b.1.toString)
    if tagged.isEmpty then
      IO.eprintln "FAIL: no @[req] declarations found; a gate over nothing is not a gate"
      return 1
    -- The axiom policy was already checked above, over every project constant; a tagged
    -- declaration is one of them.
    for (n, req) in tagged do
      let axioms ← axiomsOf env n
      let kind := if (env.find? n).any (·.isTheorem) then "theorem" else "def"
      let row := Json.mkObj [
        ("req", req), ("decl", n.toString), ("kind", kind),
        ("axioms", Json.arr (axioms.map (Json.str ·.toString))) ]
      IO.println row.compress
    IO.eprintln s!"{tagged.size} tagged declarations, {failures} constants outside the policy"
    return (if failures == 0 then 0 else 1)

end S25.Exe
