# Requirement conventions

Requirements use RFC 2119 keywords: **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT**, **MAY**.
Each is tagged with a stable identifier so it can be cited in code review, tests, and issue
trackers:

| Prefix | Domain |
|---|---|
| `OVR-n` | Overview and scope |
| `DOM-n` | Domain model |
| `CHN-n` | On-chain contract: descriptor, timelock, sighash, commitment, classes |
| `POL-n` | Policy checks and the Hot budget |
| `SPN-n` | Spend lifecycle: ingress, nonces, candidates, Hold, release, refresh |
| `DUR-n` | Duress, arming, Lockdown, the sweep |
| `NCH-n` | The node channel and the Carrier |
| `API-n` | The node HTTP API |
| `WIR-n` | Wire contract, encodings, vectors |
| `MAN-n` | Manifest, configuration, key derivation, ceremony |
| `WTC-n` | Watchtower and chain backend |
| `STO-n` | State and persistence |
| `SEC-n` | Security requirements and residuals |
| `OPS-n` | Operations, rollout, custody, dependencies |
| `DEF-n` | Defect prohibitions |
| `CNF-n` | Conformance checklist items |
| `OPR-n` | The operator program |

Findings in `16-open-findings.md` are `F1`… and are not requirements. Their numbers are
append-only too; a finding that closes is listed as withdrawn there, never renumbered.

## Identifiers are append-only. Text is not.

An identifier is never reused and never renumbered. This costs nothing and is what makes a citation
durable across seventeen documents, commit messages and future tests.

Withdrawn wording is retained only where a trap sits behind it — something that looked correct,
was nearly built, and broke. Withdrawn wording that merely records a fact that changed is deleted
outright. The reference project kept every correction inline with a dated tag, and its documents
became hard to read for exactly that reason. Decisions and retained arguments have their owners
in `docs/adr/` and the requirements; the history they replaced lives in non-normative
`docs/archive/`, whose README lists what it holds and names the two files a gate reads. Finding identifiers remain in the withdrawn
list in `16-open-findings.md`.

**Quoting withdrawn wording.** Where a trap justifies keeping withdrawn wording inline, quote it
as `` `X` once said "…" `` or `` `X`'s withdrawn wording "…" ``, in a sentence of its own,
without a qualifying single-id suffix; or move it to `docs/archive/`. Neither form creates
a forward attribution or a linked quotation. After another forward attribution in the same chunk, the quote is
that attribution's and is checked against its current text. A qualifying single-id suffix
creates an additional current-text claim even beside withdrawn wording: its paired quote
is checked against the suffix owner's current body, subject to the explicitly cited
root-document exception. Omit that suffix to leave historical wording outside the suffix
check. Neither form proves the wording ever existed. Without an earlier forward owner or
a qualifying suffix, the withdrawn quotation is not compared to a requirement body; other
reported faults can still fail the command. See `tools/check_citations.py` for pairing limits,
including misses and false reds from nested or stray quotation marks.

**Deleting the text is not reusing the number.** The gap in the sequence is the tombstone. A
deleted identifier goes in the index below so an old citation still resolves, and
`tools/check_ids.py` reads that index.

## A decision gets its identifier when it is accepted, not when it is written

When a decision is accepted, name the identifier that will carry it — the requirement it amends,
or the next free number in the right namespace. An accepted decision with no identifier has nothing
to search for, and the gates cannot help.

## Cite the code by identifier, never by line

The reference implementation is named by crate, module and function — `vault-node`,
`channel::confirm_carrier` — never by `file.rs:NNN`. Line numbers in the reference project's own
documents went stale within days of being written.

## Withdrawn identifiers

Deleted from the documents. Never reused. Listed so an older citation still resolves.

| Identifier | Was | Why it went |
|---|---|---|
| `SEC-52` | "One honest signet spend is the extent of real-chain evidence" | Implementation status, which this set no longer records (`OVR-17`); `SEC-51` defines the rule |
| `CHN-33` | "An escape-class spend's mandatory Escape MUST be a distinct transaction with an input set disjoint from the spend's" | The escape-class spend and its residual went with `ADR-0022` |
| `SPN-40` | "An escape-class spend completes at its ingress time under either PIN" | `ADR-0022` |
| `DUR-17` | "An escape-class spend completes immediately under either PIN, and under duress the node ADDITIONALLY schedules the residual sweep" | `ADR-0022` |
| `OPR-26` | "A signer MUST approve every otherwise-valid escape-class pair" | `ADR-0022`; the one Spend shape is `OPR-25` |
| `OPR-70` | "A post-wrench coordinator can swap the two escape-class positions" | `ADR-0022`; there is no pair to swap, and `SEC-21` lists the remaining powers |
| `OPR-71` | "The ordinary Spend consolidates the vault to exactly one change coin, so after that spend confirms `escape` is structurally unavailable" | `ADR-0022` |
| `CHN-16` | "A fee ladder MUST have at most 3 rungs above the base" | `ADR-0030` decision 1; a Spend carries one Escape (`CHN-14`) |
| `CHN-17` | "The honest composer's ladder … MUST derive rungs from the base at fee multipliers `4×`, `16×`, `64×`" | `ADR-0030` decision 1; the composer's fee rule is `OPR-38` |
| `CHN-35` | "A claw-back is one escape-class transaction over any non-empty set of vault coins" | `ADR-0030` decision 2 |
| `SPN-22` | "The ladder MUST be bounded before its rungs are decoded" | `ADR-0030` decision 1 |
| `SPN-50` | "A claw-back MUST arrive only as a ClawbackRequest, pin-less, and fires at ingress" | `ADR-0030` decision 2; the replay rules Refresh shared with it are `SPN-43` |
| `SPN-51` | "a claw-back is registered, relayed and answered exactly as a refresh is" | `ADR-0030` decision 2; the registration identity rule is `SPN-48` |
| `DUR-26` | "Rung selection MUST be …" | `ADR-0030` decision 1; fee evidence for the one Escape is `DUR-37` |
| `DUR-27` | "The latch MUST be monotone and bounded by the ladder length" | `ADR-0030` decision 1 |
| `DUR-30` | "The bump target MUST be a pure function of the confirmed chain" | `ADR-0030` decision 1; the relay-rate reading is `DUR-37` |
| `DUR-36` | "An armed node MUST sign a claw-back under the same applicable role and registry rules as an idle node" | `ADR-0030` decision 2; the freeze is `DUR-11` |
| `MAN-13` | "`escape_bump_max_fee_pct` is sealed and bounded at the ceremony" | `ADR-0030` decision 1; the ceremony's check is `MAN-41` |
| `API-24` | "A `ClawbackRequest` is the third `/sign` variant" | `ADR-0030` decision 2; the variants are `API-9` |
| `OPR-27` | "Ladder validation is authorization, not construction" | `ADR-0030` decision 1; the Escape's shape checks are `OPR-25` |
| `OPR-28` | "The ceiling check is an honest-path composition discipline, not enforcement against a hostile coordinator" | `ADR-0030` decision 1 |
| `OPR-40` | "the ladder composer derives them from the base Escape's own fee at 4×, 16× and 64×" | `ADR-0030` decision 1; the escape wallet's child is `OPR-86` |
| `OPR-41` | "A request composed by `spend` carries the ladder of `OPR-40`" | `ADR-0030` decision 1 |
| `OPR-67` | "`clawback` is the incident sweep with a known-outpoint contract" | `ADR-0030` decision 2; stopping a pending Hot spend is `OPS-74` |
| `OPR-68` | "The target set `T` MUST be non-empty and each entry unique" | `ADR-0030` decision 2 |
| `OPR-69` | "The claw-back is composed as a ClawbackRequest" | `ADR-0030` decision 2 |
| `OPS-15` | "It sweeps the named coins to the escape wallet and defeats a pending Hot spend if it spends those inputs first" | `ADR-0030` decision 2; the second-PIN freeze is `OPS-74` |
| `DEF-22` | "Stripping every rung made a signalling base fail at fire" | `ADR-0030` decision 1; there is no rung to strip |
| `CNF-50` | "The sweep selects the cheapest admissible rung at or above the bump target" | `ADR-0030` decision 1; the fee-evidence item is `CNF-159` |
| `CNF-52` | "The bump target is `⌊median(block at tip − tip mod 6) / 5⌋ × 5`" | `ADR-0030` decision 1 |
| `CNF-55` | "exercise the ordinary claw-back at ingress on an armed node and on an idle one" | `ADR-0030` decision 2 |
| `CNF-80` | "A zero ladder ceiling seals; a non-zero ceiling seals only inside `MAN-13`'s three bounds" | `ADR-0030` decision 1 |
| `CNF-146` | "The claw-back carries none of refresh's guards and all of a spend's" | `ADR-0030` decision 2; the Spend and Refresh retry checks it held are in `CNF-26` |
| `CNF-149` | "Start with one common user-signed base and three already signed distinct higher rungs" | `ADR-0030` decision 1 |
| `CNF-155` | "Register a hot spend and change-free Escape, then submit the Escape's identical complete PSBT as a claw-back" | `ADR-0030` decision 2 |
| `CNF-156` | "A pair acceptance never answers a singleton claw-back" | `ADR-0030` decision 2 |
| `STO-3` | "At startup a node MUST verify that the filesystem holding its configuration inode is tmpfs or ramfs" | `ADR-0040` decision 5; a guardian reads and writes no configuration file (`MAN-30`), and `SEC-44` names the premise that is left |
| `STO-4` | "A node MUST record two lifecycle markers as user extended attributes on the configuration inode" | `ADR-0040` decision 5; the latch and the one start are in the guardian's memory (`STO-5`, `MAN-36`) |
