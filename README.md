# btc-policy — specification set

A language-neutral specification for a self-hosted Bitcoin **soft vault**: a user key plus a
`t`-of-`n` federation of policy-enforcing signer nodes, with a timelocked recovery path that needs
no node, a duress response that is silent within the scope of `SEC-10`, and a node-to-node channel
in which the nodes assemble the spends they sign. It runs on today's consensus rules — standard
P2WSH Miniscript, no covenants.

The set describes **Protocol v2**, numeric schema revision `5` (`ADR-0030`). Protocol v1, revision
`4`, is preserved at one commit; `docs/archive/v1-protocol-rev4.md` says where and how to check it.

This directory contains **specifications only**, with one carve-out: `tools/` holds the gates that
check the specifications, and `.github/workflows/` runs them. Nothing that implements the specified
system belongs here. The set was extracted on 2026-09-09 from a Rust reference implementation
(`btc-policy-rust`) and then extended past it; it is written to stay ahead of every implementation.
It does not record what any implementation has or has not built — that is tracked in each
implementation's own repository (`OVR-17`). Where an implementation and this set disagree, one
of them is wrong, and `16-open-findings.md` is where an unresolved design question lives.

## How to read this

| Document | Contents |
|---|---|
| `executive-summary.md` | **Start here if you are new.** One self-contained orientation: what the vault is, the decisions everything follows from, why silence is the design's centrepiece, what is hard, and what has and has not been validated |
| `00-overview.md` | Problem statement, design goals, system context, non-goals |
| `01-domain-model.md` | Entities, roles, keys, transaction classes, the state each node holds |
| `02-onchain-contract.md` | The descriptor template, the recovery timelock, sighash rules, the commitment, transaction classes |
| `03-policy-checks.md` | The pure per-node PSBT checks and the Hot budget, in evaluation order, with every refusal |
| `04-spend-lifecycle.md` | Ingress, the coordinator nonce log, candidates, the Hold, release and combine, refresh, the pending projection |
| `05-duress-and-lockdown.md` | The two-track duress state machine: arm, confirm, freeze, `T`, Lockdown, the best-effort sweep and the one Escape's fee evidence |
| `06-node-channel.md` | Identity, envelopes, freshness, quotas, message types, the Carrier and its clock authority |
| `07-node-api.md` | The node's HTTP surface: `/sign`, `/channel`, `/events`, `/healthz`, `/pending` |
| `08-wire-contract.md` | JSON bodies, canonical byte encodings, tagged hashes, and the frozen vectors the gate executes |
| `09-manifest-config-ceremony.md` | The manifest and its preimage, node configuration, key derivation, and the setup ceremony |
| `10-watchtower-and-chain.md` | Checked chain views, bounded cache reorgs, watchtower start, supervised scans and wallet history |
| `11-state-and-persistence.md` | What a node holds, where, and what survives what: RAM-only state and reboot-death |
| `12-security-requirements.md` | The threat model, the load-bearing invariants, and the residual risks, as requirements |
| `13-operations-and-rollout.md` | The runbook, the rollout ladder and its gates, deployment (transport, hosts, images), migration, key custody, the freeze, the review, the alpha, dependency policy |
| `14-known-defects.md` | Defects found in the reference implementation, as prohibitions |
| `15-conformance-checklist.md` | What a reimplementation must demonstrate before it holds funds |
| `16-open-findings.md` | **Read this before building.** The design questions that are still open, who decides each, and the three questions a builder must ask first |
| `17-operator-program.md` | The coordinator-side program: the sealed-artifact substrate, the user-signer seam, the composer, and every command with its delivery and watch semantics |
| `CONTEXT.md` | Glossary. Which word means what, and which words are banned |
| [`docs/decisions.md`](docs/decisions.md), `docs/adr/` | The decisions, and what was rejected to reach them |
| [`docs/requirement-conventions.md`](docs/requirement-conventions.md) | Identifier prefixes, retention and quotation rules, withdrawn identifiers |
| [`docs/gates.md`](docs/gates.md) | What each gate refuses, the quick tier and its cache |
| `docs/research/proof-boundaries.md` | What each system law states, what it takes as premises, and what no theorem covers |
| [`docs/research/whitepaper-v2.md`](docs/research/whitepaper-v2.md) | The Protocol v2 technical paper: the design, its proofs and its measured evidence in one informative account. Not normative |
| `docs/archive/` | Superseded texts, and where Protocol v1 is preserved. Not normative |

Read `00`, `01`, `05` and `06` first. `05` is the heart of the design — the two-track duress
machine and its treatment of silence is what distinguishes this from a policy co-signer, and it is
the part an implementation is most likely to get wrong by adding one innocent field.

## Gates

`tools/` checks the set: identifiers, citations, published figures, byte vectors, diagrams and the
Lean proofs in `tools/formal/`. Run the full gate unpiped in the pinned shell:

```sh
nix develop --command bash tools/check-all.sh
```

Once a full run has cached the proofs, `--quick` checks a change that touches neither
`tools/formal/` nor the pinned toolchain. CI runs the full gate, and it breaks a document on
purpose to prove that each gate can fail.
[`docs/gates.md`](docs/gates.md) says what each gate refuses and how the cache works.

## Decisions

The decisions live in `docs/adr/`, each with what was rejected.
[`docs/decisions.md`](docs/decisions.md) lists them all and says which text wins where an old
decision and a requirement differ: the numbered requirement.

**Read `ADR-0012` before `05-duress-and-lockdown.md`**, and read its "Accepted residuals" section
before treating any silence or theft claim as settled.

## How much to trust this

Every requirement here wears the same costume — a MUST and a stable identifier.
**The confidence behind them is not uniform, and the formatting hides that.**

- **The node protocol (`02`–`12`) was extracted from a running implementation** exercised on
  every push by unit, property and decoder-robustness suites, a live-regtest adversarial harness
  and a bitcoind-backed leg, and one honest spend on a public chain. That evidence is about
  Protocol v1. What `ADR-0030` changed rests on the formal layer and the published vectors.
- **The operator program (`17`) and the deployment half of `13` were written ahead of any
  implementation**, from decisions recorded in the reference project's tracker. On 2026-12-22
  `17`'s command surface, ceremony commands and exit codes were aligned with one tested
  implementation's operator kit; where `17` stays stricter than that kit, the rule is the
  implementation's to meet. The rest are decisions, not observations; an implementer will find
  gaps and should file them as findings.
- **Multi-host transport and the escape-operator session** are specified by `ADR-0031`, and
  their interoperation profiles by `ADR-0033` with published vectors (`WIR-42`). The formal layer
  takes the link and the session as inputs.
- **Hardware signers** (`ADR-0036`) rest on one test with simulators of two devices and on published
  vectors (`WIR-44`). No theorem covers them, and `OPS-76` asks for real devices before real money.
- **Any harness can be blind to a fault it does not construct** (`DEF-15`). Read a green
  scorecard as evidence about the properties its scenarios construct, not about the ones they
  do not.
- **The least-reviewed documents are identifiable.** `14` and `15` were written once, on
  2026-09-09, and have not yet been read against a second implementation; `17` was read against
  one on 2026-12-22. Weight accordingly.

**A green conformance checklist certifies only what its items check.** Some written requirements
have no item yet (`tools/check_coverage.py` reports them), and it says nothing about a
requirement that is missing, which is by construction whatever nobody has noticed yet. `F14`
records how the reference project's own documents drifted, and the gates exist because reading
did not catch it.

## Requirement conventions

Requirements use RFC 2119 keywords and carry a stable identifier, such as `SPN-38`, that is never
reused or renumbered. [`docs/requirement-conventions.md`](docs/requirement-conventions.md) lists
the prefixes, the rules for quoting withdrawn wording, and every withdrawn identifier.

## Language and runtime

Nothing in this specification assumes a particular language, HTTP framework, JSON library or
async model. The reference implementation is Rust with a Tokio/axum node and a synchronous
coordinator; none of that is required. Interoperability depends on the contracts indexed above,
including the wire encodings, HTTP schemas, descriptor template, descriptor canonicalization
and key derivation. Their owners are `02-onchain-contract.md`, `07-node-api.md`,
`08-wire-contract.md` and `09-manifest-config-ceremony.md`; the evidence belongs in
`15-conformance-checklist.md`.

Two runtime properties are load-bearing and hard to reproduce casually: every node's mutable state
is RAM-only and dies with the process (`11-state-and-persistence.md`), and the memory-hard KDF for
PINs and node keys is Argon2id with the parameters the manifest and config fix
(`09-manifest-config-ceremony.md`). An implementation that persists what this set says must not
persist, or that evaluates one Argon2 where this set says two, is not a weaker implementation; it
is a different system with the duress guarantee removed.

## Status

These documents describe a target system. Which parts of it a given implementation reaches is
recorded in that implementation's repository, not here (`OVR-17`); what remains undecided in
the design is `16-open-findings.md`. No external human has reviewed the design (`F18`).
