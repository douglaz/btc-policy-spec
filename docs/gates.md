# Gates

Run the gates unpiped in the pinned shell. `flake.nix` supplies Lean for the formal layer and
Python with the gates' libraries. A missing toolchain fails the gate.

```sh
nix develop --command bash tools/check-all.sh
```

The full gate runs all stages below and caches the formal outputs after a successful formal
stage in a Git checkout. Changes to the formal inputs require the full gate. Run it detached on
the exact candidate before landing. A failed detached run holds the next landing. CI runs the
full gate.

For changes that leave the formal inputs alone, the quick tier blocks once a full run has
cached those outputs.

```sh
nix develop --command bash tools/check-all.sh --quick
```

The formal inputs are `flake.nix`, `flake.lock`, `tools/check_formal.sh`, which decides what the
other inputs are held to, and the tracked or non-ignored untracked files under `tools/formal/`
outside `.lake`. The cache key is SHA-256 over the bytewise path-sorted
pairs of repository-relative path and Git blob ID, with a NUL after each field. The working
tree's blob IDs come from its raw bytes. The comparison commits supply their blob IDs from Git.
Quick mode always requires the working tree to match the formal inputs at `HEAD`. Append
`--base <commit>` to require a match with that commit as well.

Quick mode verifies and restores the cached formal outputs, then runs the document stages
below. Changed formal inputs or a missing or mismatched cache entry cause exit 3 and require
a full run. An invalid base commit or a busy checkout causes exit 2.

After a full run has cached the inputs at `HEAD`, run the quick gate's planted control in the
pinned shell. It uses disposable copies of the checkout.

```sh
nix develop --command python3 tools/control_quick.py
```

| Gate | What it refuses |
|---|---|
| `tools/check_formal.sh` | A formalized clause whose proof does not hold. Runs first; the gates below that read what it writes are named in `check-all.sh`. `tools/formal/` carries the rules as one executable Lean layer, `S25Core`, whose definitions are tagged `@[req]` with the identifier each formalizes; `S25Proofs` proves the system laws about it and `S25Exhibits` executes named cases (`ADR-0023`, `ADR-0030`). `lake build` refuses a theorem that no longer proves. `lake exe gate` refuses, for every constant of every project module, a dependency on any axiom beyond `propext`, `Classical.choice` and `Quot.sound` — so a `sorry` and a `native_decide` are red anywhere — and an `axiom` written or minted; it refuses an `implemented_by` or `extern` attribute as Lean recorded it, except the one override Lean itself writes for the constructor number of a type, recognised by its body; it refuses a `csimp` lemma, an `init` procedure on any constant but the tag attribute, an `unsafe`, `partial` or `opaque` declaration, and a declaration under a name the compiler takes in the place of another function, unless Lean wrote it for a structural recursion; it refuses a tag that is not an identifier or that names a `CNF` item, and an empty index; and it writes the requirement index and the declaration list a citation resolves against. `leanchecker --fresh` replays every declaration through the kernel. The wrapper refuses a module the build never imports, a Lean file outside the project libraries and roots, an executable root that is not one import and one `main`, a `CNF` identifier anywhere in the tree, and an `implemented_by`, `extern` or `csimp` attribute in the source, with no exception; the word `csimp` is refused in any letter case and inside a longer name, everywhere but in the module of the gate itself, which holds no emitter, because a `local` entry leaves no record in the compiled module. A program that runs during elaboration and puts that name together is seen by neither check. `lake exe render` and `lake exe values` write the marked regions and emitted values the last two gates read. *`sorry` is why the axiom check exists: `lake build` stays green over one, which is `DEF-16`'s green check with a `.lean` suffix.* |
| `tools/check_formal_controls.py` | Each plant must compile the changed rule and fail exactly its named exhibits. Running without arguments tests the full inventory; CI partitions it with `--shard`. `tools/check_shards.py` requires complete coverage of the plant shards and the other control groups |
| `tools/check_ids.py` | A duplicate identifier, a citation to an id nothing defines, a gap in a namespace's sequence, an id far above its neighbours, a reference to an ADR that does not exist, a withdrawn id cited as current or defined again, a `@[req]` tag naming an id nothing defines |
| `tools/check_fixtures.py` | A JSON example that does not parse, carries a `...` placeholder, repeats an object member, exceeds the integer bound, or carries a malformed identifier, compressed pubkey, or BIP174 PSBT structure. Parses every descriptor-bearing field: a BIP380 checksum that does not verify, a key that is not 66 lowercase hex or not a point on secp256k1, and Normal-branch keys out of canonical node order. Refuses a wire member the protocol retired, a guardian field `MAN-44` retired, and a revision other than the current one. Also structurally checks every Mermaid diagram |
| `tools/check_obligations.py` | A duty assigned to another requirement's subject — "`X` MUST write `y`" — where `X`'s own text names none of the machinery |
| `tools/check_coverage.py` | A fall in the number of requirements exercised by at least one conformance item, against a recorded baseline |
| `tools/check_citations.py` | A quoted attribution to a requirement that does not contain the quote — verb (`` `X` says "…" ``), possessive (`` `X`'s rule that "…" `` or `` `X`'s "…" ``) or colon (`` `X`: "…" ``) form, with straight or curly quotation marks, each quote held to the attribution it follows; additionally, a paired quotation followed only by whitespace and one parenthesized backticked requirement id (`` "…" (`X`) ``) is held to that id within the same chunk, without replacing a forward attribution's check; and a quotation that no attribution precedes, held to the last requirement id before it whatever words join them (`` `X`, whose rule is "…" `` or `` `X` does not "…" ``), except in a frozen record or after an ADR id — and any unquoted "`X` says …", in root Markdown, `docs/*.md`, `docs/adr/*.md`, or a Lean docstring under `tools/formal/`, where a docstring nesting a `/- -/` block comment is refused rather than read past, a colon or direct-possessive quotation with no closing mark in its chunk is refused — join shorter quotes with … (U+2026) within one, a word between an id and its speech verb is read, left unread or refused as the gate's module docstring states — drop a refused word and quote the requirement's own words or use a summary verb (to quote withdrawn wording, see `docs/requirement-conventions.md`), and a quotation whose nested straight quotes cut it into spans the gate reads outer to outer and finds whole in the body — write the inner quotes curly; and, in the same texts, a backticked `S25.*` name that resolves to no declaration in the declaration list (`ADR-0023` decision 1), nor to a module — a renamed declaration's dangling citation. A record written before Protocol v2 is frozen: an ADR through `ADR-0029`, or an evidence file in `docs/research/` other than the proof record and the Protocol v2 whitepaper. Its v1 Lean names resolve against `docs/archive/v1-cited-declarations.txt`, and its quotations may also match `docs/archive/v1-quoted-requirements.md`. No current document has either allowance. Every chunk is read under both pairings described in the gate's module docstring; a fault either finds is red. Requirement bodies come from root Markdown; ADRs are attribution sources, never alternative quotation evidence. Explicitly cited root documents retain their existing quotation exception |
| `tools/check_vectors.py` | A published byte vector whose framing or digest does not reproduce, or a key-derivation, descriptor-normalization, commitment or witness-weight fixture whose fields do not produce its expected bytes. The witness-weight check SERIALIZES the script and a maximum-length witness and measures them, so it catches a framing error rather than agreeing with one. Also recomputes the padded channel shapes, refuses a recovery lock outside `CHN-4`'s canonical form, and rebuilds `WIR-15`'s configuration from `WIR-14`'s input and the bundles of `WIR-47`, with its check code, the pairing codes and the setup bindings. Sources: `08-wire-contract.md` and `tools/protocol-vectors.json` |
| `tools/check_copies.py` | A figure inline in a requirement — `CHN-4`'s `older(4224679)`, `POL-20`'s `(2 − 1/t)`, `NCH-43`'s padded sizes — or restated anywhere else in the set, another requirement, a conformance item, an ADR, the README, that differs from the value its declaration emits (`ADR-0023` decision 5); and a restatement that stops matching, by a hit-count ratchet. Reads every operand out of the owning sentence with the regexes the arithmetic gate used and fails closed on unrecognised wording. *A theorem over Lean-side constants reads nothing of the document; this is what keeps the document bound to the rule the theorem proves.* It replaces `tools/check_arithmetic.py` (2026-09-09 to 2026-09-16), whose derivations are now theorems and whose two tables are now regions |
| `tools/check_regions.py` | A marked region — the lines between `<!-- formal: S25.Render.… -->` and `<!-- /formal -->` — that is not what its declaration emits (`ADR-0023`): `API-14`'s check table, compared line for line, which `--write` regenerates; and `SPN-5`'s gate table, whose decided columns are compared cell by cell as a `match` region. The regions inside `ADR-0014` and `ADR-0023` came from v1 declarations, so they are held to a recorded digest. Also refuses a region naming a declaration the index does not carry, one sitting in a requirement other than the one its declaration is tagged with or in an ADR other than its `home`, and an emitted region no document renders |

The workflow also breaks a document deliberately on every run and asserts each gate that can be
broken rejects it. The reference implementation's launch gate once ran red for dozens of
consecutive runs before anyone noticed (`DEF-16`, `OPS-67`); a green check that asserts nothing
is worse than no check.
