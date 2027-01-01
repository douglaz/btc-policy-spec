# btc-policy

A self-hosted Bitcoin soft vault. The **Operator** holds a user key and runs a `t`-of-`n`
**federation** of policy-enforcing signer **nodes**; a **coordinator** composes and relays
spends; a second, distinct **duress PIN** silently sweeps the vault to an independent escape wallet and locks the federation down; **SILENCE** below states the scope of that silence (`SEC-10`).

This file is a glossary. It contains no design decisions — those live in `docs/adr/` — and no
requirements — those live in the numbered specification documents. Each entry names the
requirement that owns the rule the word stands for.

## Language

### People and machines

**Operator**:
The human who runs a vault: funds it, authorizes spends, watches alerts, drives Recovery
(`DOM-1`). Distinct from the user key they hold and from the coordinator, which is a program.
_Avoid_: user (when the human is meant), admin (a sealed host has no admin), owner

**Coordinator**:
The program that operates the user key, composes transactions, signs requests with the
coordinator auth key, relays them to every node, and pulls alerts. Trusted until the wrench,
untrusted after (`DOM-2`, `DOM-3`). Never assembles, finalizes, or broadcasts.
_Avoid_: server, orchestrator, wallet app, assembler

**Spend plan / spend submit**:
The two halves of a Spend in the operator program (`OPR-42`): `spend plan` composes the unsigned
pair and its request without opening a signing secret; `spend submit` takes the signed pair back,
authorizes, relays and watches.
_Avoid_: the spend command (for either half alone)

**Test signer**:
The operator program's `test-sign`, a software user key for signet and regtest only; refused on
`bitcoin` with no override (`OPR-30`).
_Avoid_: software signer (for any mainnet path)

**Vault node**:
A daemon holding exactly one federation key and one policy engine; validates every request
independently, signs at ingress, performs watchtower duty (`DOM-5`–`DOM-7`).
_Avoid_: signer (alone), server, peer

**Federation**:
The `n = 2t − 1` vault nodes collectively (`DOM-8`). Policy-isolated, not network-isolated.
_Avoid_: cluster, cosigners

**Quorum**:
Any `t` of the `n` nodes. Every quorum has run the policy checks by construction.
_Avoid_: majority, threshold (as a noun for the group)

**Node id**:
A node's zero-based position in canonical node order — lexicographic over the full key
expression (`CHN-7`). A total bijection from the descriptor, never a table or a label.
_Avoid_: node name, node index (alone), peer id

**Sealed host**:
A node host with no SSH, no administrative path, no reset, no reconfiguration, no upgrade in
place; a reboot kills the node (`ADR-0005`, `STO-1`).
_Avoid_: hardened host (weaker), locked-down (that is Lockdown)

### The vault and its keys

**Vault**:
One wallet with two spend paths defined by one descriptor (`CHN-1`); identified by
`wallet_id` (`CHN-6`).
_Avoid_: wallet (alone), safe, cold storage

**Confirmed root and change leaf**:
In `OPR-39`, a root is a mature confirmed vault outpoint spent by the resident parent; one parent
may spend several. The leaf is the parent's sole vault output, witnessed unspent at the scan's tip.
While the parent is unconfirmed it is the **pending parent** and the leaf is **pending change**, a
required input of the Spend and its paired Escape. Not a Pending spend, which is a node's.

**Resident**:
In `17-operator-program.md`, a transaction is resident while it is in the backend's mempool,
unconfirmed: a resident parent, a resident payment. A payment is not resident during its Hold,
before any node has broadcast it. Elsewhere a resident candidate is one held in a node's registry
(`SPN-41`). The resident a refresh replaces is a transaction in the node's own mempool (`WTC-24`,
`WTC-25`).

**Whole known value and floor**:
In `OPR-83`, the whole known value is every mature confirmed coin other than the resident
parent's roots, selected or left out, every verified immature coinbase and the pending change
once; the floor is the sealed coverage percentage of it. Leaving a coin out of a Spend never
removes it from the floor.

**Inventory bracket**:
One attempt to validate the scanned inventory from an opening tip through its closing checks
(`OPR-82`). A well-formed positive change leaf tagged to a different tip invalidates that attempt
(`OPR-39`). A retry takes fresh observations and keeps the inventory, brought forward to the new tip.

**Scanned inventory**:
Every confirmed unspent output paying the vault script, as the Operator program holds it: one complete
full scan plus the blocks walked since (`OPR-82`). It includes immature coinbases, which the stable
confirmed inventory of `OPR-33` leaves out.

**Authorization record**:
The private append-only file written before request delivery (`OPR-54`). A Spend entry includes its
ordered input outpoints for reconciliation. The record confers no signing authority.

**Normal path**:
The branch needing the user key plus a quorum of node signatures; every spend through it is
policy-checked.
_Avoid_: primary path, spend branch

**Recovery path**:
The branch needing 2-of-3 recovery keys after the relative timelock (`CHN-4`, `CHN-10`). The
timelock is each coin's own, counted from its confirmation; Lockdown does not restart it. The
fallback exit: loss, inheritance, a stuck vault, and the only exit after Lockdown for coins no
other permitted Normal-path spend can still move (`OPS-26`, `SEC-54`).
_Avoid_: emergency path, backup path

**User key**:
The Operator's own key, mandatory on every Normal-path spend; hardware in production, software
in every current driver (`SEC-43`).
_Avoid_: owner key, master key

**Recovery keyset**:
The 2-of-3 cold keys of the Recovery path; distributed socially, doubles as inheritance
(`DOM-12`).
_Avoid_: recovery wallet, cold keys (alone)

**Escape wallet**:
An offline multisig wallet in distributed custody, allowlisted at setup, whose
only job is receiving sweeps (`DOM-11`). Nobody can spend a coin of it within about fourteen days of its arrival. Keys independent of every other role — load-bearing, not
hygiene.
_Avoid_: cold wallet (alone), backup wallet, panic wallet

**Escape-wallet cosigner**:
One key participant in the escape descriptor, identified in the ceremony input (`MAN-26`) and
checked individually (`MAN-28`).
_Avoid_: federation node, node quorum

**Hot wallet**:
The Operator's day-to-day wallet; an allowlisted destination and the declared risk budget
(`DOM-14`).
_Avoid_: spending wallet, mobile wallet

**Coordinator auth key**:
The key that signs every request; its public half is pinned in the manifest (`SPN-7`,
`MAN-2`). Loss bricks the Normal path (`SEC-36`).
_Avoid_: coordinator key (ambiguous with the channel key), API key

**Channel key**:
A node's per-process key, derived from its signing key, that signs every channel envelope
(`NCH-4`); endorsed in the manifest by the signing key (`MAN-6`).
_Avoid_: transport key, session key

**Guardian**: The one process a node runs as, from its start on its host to its death: it makes the node's
signing key, gets its configuration and the two PINs from the coordinator at the setup, and holds the keys, the
PIN digests and the configuration in memory only (`MAN-15`, `ADR-0040`). A guardian that stops is a dead node.
_Avoid_: node daemon, keyholder

**Parent secret**:
The 32 bytes a guardian draws at its start and wipes once the signing key is derived from them
(`MAN-16`). Its public key, the parent public key, is in the guardian's public bundle.
_Avoid_: seed, master key, root key

**PIN digest**:
One of a guardian's two Argon2id PIN slots, held in its memory with no role label (`MAN-21`). No
file holds one.
_Avoid_: PIN hash (as a configuration value), PHC string

### Policy words — always qualify

**Spending policy**:
The on-chain rules in the descriptor, enforced by consensus; a fixed hand-written template
(`CHN-1`), never compiled at runtime.
_Avoid_: script (alone), contract, compiled

**Policy checks**:
The off-chain PSBT checks every node runs before signing (`03-policy-checks.md`).
_Avoid_: rules, validation (alone)

**Policy config**:
The per-node TOML file (`MAN-7`). Written once, immutable forever.
_Avoid_: settings, policy file, unqualified "policy"

**Manifest**:
The immutable per-vault record, hash-pinned, distributed to every node (`MAN-1`, `MAN-2`).
The root of channel and coordinator trust. Any change is a new vault.
_Avoid_: config (that is Policy config), registry, membership file

**Protocol v2**:
The protocol this set specifies, sealed into a manifest as numeric schema revision `5` (`MAN-3`). A
vault sealed at revision 4 stays on its own profile, with no upgrade in place (`ADR-0030`).
_Avoid_: upgraded vault, new version (of a sealed vault)

**Federation-uniform**:
A value whose divergence leaves NO request the coordinator could compose that reaches quorum
across it (`MAN-2`). A value that merely makes some nodes refuse a given request is node-local
admission, because a different request still passes — divergent `delivery_horizon_secs` is
answered by a longer expiry, divergent `policy_version` by nothing at all. Sealing is one
enforcement of uniformity, never a synonym for it, and a value may be sealed as shared policy
without being uniform by necessity.
_Avoid_: sealed (that is the mechanism), shared, global, consistent, agreed

**Allowlist**:
The sealed set of permitted destination wallets — descriptors with a bounded index, never
fixed addresses (`POL-10`). Contains at least the hot and escape wallets.
_Avoid_: whitelist, address list

**Hot budget**:
The sealed per-transaction cap and rolling admission ledger for hot-class spends.
`POL-20` states: "The Hot budget provides an **acceptance-time admission bound**, not a rolling
completion-loss bound."
_Avoid_: spend limit, rate limit (that is the PIN budget)

**Ceremony**:
The one-time setup that produces a vault and ends with its hosts sealed (`MAN-24`–`MAN-38`).
Every question is asked exactly once, of the Operator.
_Avoid_: provisioning, onboarding

**Setup interface**: The four requests a guardian answers from its start until it serves (`MAN-43`, `WIR-46`):
pair, endorse, prepare, start. The coordinator's `setup` command makes them. _Avoid_: ceremony socket, admin API

**Pairing code**:
The one line a guardian shows at its start and the Operator gives the coordinator (`MAN-49`). It names the guardian and
carries a one-time secret.
_Avoid_: invite, token (bare), setup PIN

**Check code**:
The short text every guardian and the coordinator show for the same configuration (`MAN-50`).
_Avoid_: checksum, fingerprint (that is a key's)

### Transactions

**Transaction class**:
Hot, escape or refresh, derived by each node from the spend's outputs (`CHN-30`). Mixed is
refused.
_Avoid_: destination type, output kind, spend purpose (the non-authoritative hint)

**Escape**:
The mandatory second transaction in every SpendRequest: a user-signed sweep of the vault to the
escape wallet, carried whether or not anything is wrong (`DOM-18`, `CHN-14`). There is exactly one
per Spend, at one signed fee.
_Avoid_: panic tx, sweep (alone), escape wallet (that is where it pays)

**Standalone Escape** / **CPFP Escape**:
The two delivery forms of the one Escape. The composer prices the Escape for one of them (`OPR-38`),
and at handoff the node's mempool and the fee at its exact size decide which one it takes (`DUR-37`).
A standalone Escape is one that the mempool accepts on its own, and the federation broadcasts it. A
CPFP Escape is refused there for its fee and pays less than the mempool asks, though never less than
the sealed floor, and leaves the federation only as an exported parent.
_Avoid_: base Escape, cheap Escape, fee variant

**Exported parent**:
The exact finalized CPFP Escape a node hands to an authenticated, authorized escape-operator
session, strictly past the concealment horizon (`ExportEscapeParent`, `DUR-38`). The node that
exports it does not broadcast it on that result (`DUR-37`).
_Avoid_: broadcast, leaked transaction

**Escape operator**:
The escape wallet's custodian in the role of receiving an exported parent and paying for its child.
See `MAN-42` for provisioning, `OPS-60` for custody and `OPR-86` for the child.
_Avoid_: coordinator, escape wallet (that is the destination, not the party)

**Transport identity**:
The binding between the TLS peer and its sealed channel key under the routable form of `MAN-4`.
`NCH-44` defines when a certificate is "bound to a channel key the manifest seals for a member".
_Avoid_: channel key (that is the sealed key itself), endorsement (that is `MAN-6`'s signature)

**CPFP child**:
The transaction the escape wallet builds on the exported parent's escape output to pay for both,
submitted with the parent as one package (`OPR-86`). CPFP is child-pays-for-parent. The federation
neither signs nor sees it.
_Avoid_: fee variant, replacement (that is a refresh's, `WTC-25`)

**Refresh**:
A pin-less Normal-path self-spend that resets the recovery timelock of the coins it spends;
subordinate to pending spends (`SPN-43`–`SPN-49`).
_Avoid_: rollover, renewal

**Rotate**:
Moving to a successor vault after a patch, a dead node, a compromised key or a forgotten PIN
(`OPS-30`). No non-terminal route moves a whole vault at once (`F71`).
_Avoid_: key rotation (alone), migration

**Commitment**:
The exact-transaction binding a node evaluates and signs against (`CHN-24`–`CHN-26`); its id
keys the replay log and every partial message.
_Avoid_: authorization, intent, summary

**Descriptor backup**:
The full vault descriptor and its network, backed up promiscuously (`OPS-23`). Without it even valid recovery
keys cannot locate the coins.
_Avoid_: wallet backup, seed backup

**Wallet policy file**:
`wallet-policy.json`: the vault as a BIP-388 descriptor template and extended public keys, sealed when
the ceremony took the hardware-signer option (`MAN-47`, `MAN-48`). A hardware signer registers it.
_Avoid_: policy file, Policy config (that is a node's), registration file

### The spend in flight

**Candidate**:
One signed-but-withheld commitment in a node's registry — spend, Escape or refresh — with its fire
window, partials and flags (`SPN-36`).
_Avoid_: job, pending transaction (that is Pending spend), entry

**Pending spend**:
A hot-class spend a node has accepted and signed and has not yet seen settle, listed on `/pending`
from the pending log until it expires or a settlement of it, its sibling or an input-conflicting
transaction is seen (`SPN-30`, `SPN-33`, `API-21`, `SPN-42`): during its Hold and after it, and
whether or not the registry still holds its candidate (`SPN-41`). Cancelled implicitly by any
confirmed conflicting spend.
_Avoid_: queued transaction, unconfirmed spend

**Hold**:
The node-driven waiting period between a hot spend's acceptance and its combine and broadcast
(`SPN-30`). Off-chain; delays combine, not signing. When it has matured is `SPN-38`'s: "its Hold
has matured on the HotClock (`POL-22`): `now_mono − reserved_at ≥ hold_secs`, equality passing".
Not the Carrier deadline; not the Recovery timelock.
_Avoid_: delay, timelock (for this), cooldown

**Fire window**:
`[fire_at, deadline]`, the interval in which a candidate may release, combine and broadcast
(`SPN-30`, `DUR-20`). A hot candidate also waits for its Hold on the HotClock, a condition beside
the window and not part of it (`SPN-38`).
_Avoid_: hold window, combine window (that is `combine_slack_secs`)

**Release gate**:
The sole egress for a partial signature (`DUR-8`); a SpendRequest pair is "opened only by the
holder decision of a Carrier naming it" (`SPN-37`), "only for a Carrier this node accepted, or
replayed as accepted" (`DUR-5`), and release requires that the node is not armed against that
candidate.
_Avoid_: signing gate, fire gate

**Partial**:
One node's `SIGHASH_ALL` signature on one input of one transaction, exchanged over the channel
(`NCH-23`).
_Avoid_: signature share, vote

**Held partial**:
A valid Partial present in one node's resident Candidate — its own withheld signature, held
from registration because `SPN-36` says a candidate is "born fully signed and fully withheld",
or a peer's Partial its store accepted (`NCH-24`, `NCH-25`). It is what a node finalizes from
(`SPN-39`, `DUR-28`).
Node-local and mortal: pruning the Candidate destroys it, while the Exposed authority the same
Partials created survives. It says what this node has, never where else the signature exists.
_Avoid_: local exposure, exposed authority, received partial (this node's own is in the set),
signature cache

**Exposed authority**:
What a released Partial leaves behind: the fact, keyed by `(sighash message, input, signer)`,
that a signature for one message exists outside its node (`ADR-0023` decision 9). It outlives
everything node-local — candidate pruning, settlement, the reservation's refund and its release
(`POL-18`, `POL-19`) — and two commitments over one transaction share it, because `CHN-24` binds an expiry
the sighash does not. The `exposed` bit a reservation carries (`POL-18`, `SPN-33`) is its
per-candidate projection, not the thing itself.
A node's refusal to assemble an ordinary Hot candidate does not retract Exposed authority
from its earlier release (`SEC-9`, `DUR-29`).
_Avoid_: exposure (bare — say exposed authority, or the node's exposed bit, and say which),
leaked signature, compromised partial

**Outbound effect queue**:
The bounded RAM queue holding each payload a node has yet to deliver to a peer, with a row per
recipient (`STO-16`). A row in it is not authority: the authority journal records that first
(`DUR-29`).
_Avoid_: outbox (alone), retry buffer

**Carrier**:
The exact coordinator-authenticated Spend request body a node processes and relays; its
identity is the body, not the signature (`NCH-30`). A peer's relay of it is evidence the peer
received and processed it, not that it froze or signed.
_Avoid_: carrier id, acknowledgement, partial

**Holder**:
A node counted as holding a Carrier: itself once staged, plus each peer whose relay it received
(`DUR-5`).
_Avoid_: confirmer, acker, voter

**Arm intent**:
The same-shaped per-Carrier record every SpendRequest writes at ingress under either PIN
(`DUR-4`); separate Carriers over one pair retain separate intents. What a holder decision reads
from it is `DUR-5`'s and `DUR-13`'s; what retirement keeps of it is `NCH-40`'s.
The arm hook binds it to the pair an exact retained lookup names (`SPN-23`), so a refusal at gate
13, 14 or 16 after a match stages it bound. Gate 20a uses `SPN-23`'s “stage and propagate the bound refused intent”. Gate 21 uses `SPN-21`'s
“stage and relay the gate 21 fail-closed refusal with the canonical pair”. For these five gates
`DUR-10` allows selection “only when its Escape entry already exists or has a separately reserved
selection slot”.
_Avoid_: arm, schedule, duress flag

**Provisional history reservation**:
`STO-7`'s “exclusive provisional reservation until valid user signatures have been verified on every
input of the principal transaction, which MUST have at least one input”. The principal is the spend
in a SpendRequest and the sole transaction in a RefreshRequest.

**Pair duress bit**:
The holder decision's bit (`DUR-5`): "the OR of this intent's duress bit and those of every
resident intent and retained nonce tombstone" naming the same spend commitment, under both
PINs. Read at the holder decision for arm, sweep authorization, selection and freeze; never a
write to the resident candidate. An unbound intent uses its own bit.
_Avoid_: sticky candidate bit, node duress bit, PIN of the pair

**Carrier deadline `D`**:
The monotonic instant, fixed once at nonce acceptance, at which a Carrier's residency ends
(`NCH-33`). Signed expiry `E` bounds attempts; `D` bounds residency.
_Avoid_: expiry (that is `E`), timeout, stopwatch

**HotClock**:
A node's monotonic clock — elapsed seconds since the channel was built — the only clock that
may retire Carrier state or age the Hot-budget window, and the clock a hot spend's Hold matures on
(`NCH-41`, `POL-22`, `SPN-38`).
_Avoid_: system clock, wall clock

**Effective time**:
`max(nonce-log high-water, wall)`, the rollback-guarded lower bound freshness uses
(`SPN-13`).
_Avoid_: now (unqualified), current time

**Time ratchet**:
The greatest effective time a node has read at a holder decision or a hot acceptance, under both
PINs; never lowered and never moved by a fire pass. The Lockdown driver and a hot window's close
read `max(time ratchet, effective time)`, the hot domain reads that close, and a holder decision's
start is seeded at it (`DUR-7`, `SPN-38`, `DUR-13`, `ADR-0026`, `ADR-0028`).
_Avoid_: latch (Lockdown's), high-water (the nonce log's and the channel's), mark (the pair duress
bit), clock (it records readings; `DOM-24` names the sources)

### Duress

**Duress PIN**:
The second enrolled PIN; submitting it records an intent (`DUR-4`). A holder decision acts on the
Pair duress bit (`DUR-5`), including through a later Carrier naming that pair, to freeze hot
completion, schedule Lockdown and authorize the best-effort sweep (`05-duress-and-lockdown.md`).
Externally identical to the normal PIN. Also called the second PIN.
_Avoid_: panic code, secondary PIN

**Second-PIN freeze**:
The Operator's way to stop an unauthorized pending hot spend: submit a SpendRequest with the duress
PIN during the Hold, so that the nodes which arm withhold every hot spend (`OPS-74`). It stops the
spend only if enough honest nodes freeze before their signatures are out, and it is terminal: the
vault locks down at `T`.
The operator program's `freeze` (`OPR-90`) submits its saved-pair form.
_Avoid_: freeze (alone; the rollout's **freeze** is another thing), cancel, veto, undo

**Pin-independent ingress**:
The rule that every admitted request does identical observable work under either PIN
(`SPN-3`, `DUR-1`).
_Avoid_: constant-time path, duress branch (there is none)

**Armed**:
The node state after a holder decision with `arm = true` (`DUR-5`, `DUR-10`), including a
normal-PIN Carrier inheriting a pair's mark: hot completion frozen, `T` set, any bound Escape
selected. Never exposed on any surface.
_Avoid_: triggered, alerted, panic mode

**`T`**:
The deadline at which an armed node enters Lockdown and the sweep fires (`DUR-13`). A ceiling
bounded by `duress_delay_secs`, pulled earlier by any hot spend in the hot domain.
_Avoid_: timer, countdown, trigger time

**Hot domain**:
The hot candidates that cap `T`: hot, not broadcast, and with a fire window not closed at
`max(time ratchet, effective time)`, one before its `fire_at` included and one settled or terminal
included (`DUR-13`, `DUR-14`, `SEC-37`, `ADR-0028`).
_Avoid_: pending hot spend (a pending spend is `/pending`'s, which outlives its window), live spend

**Lockdown**:
The terminal state in which a node refuses new signing (`FRAUD_SUSPECTED`) for its lifetime,
with no reset. Earlier signatures remain usable; Recovery is the only exit for coins no other
permitted Normal-path spend can still move (`DUR-7`, `SEC-54`).
_Avoid_: freeze (alone), pause, quarantine (the cover story's word, not ours)

**Sweep**:
The best-effort firing of the Escape at `T` (`DUR-19`–`DUR-33`). May fail; safety never depends on
it.
_Avoid_: escape (that is the transaction)

**Protected value**:
The coverage denominator for one automatic Escape on one pass. It combines the checked live view
with deduplicated inputs of the target and its countable compatible retained records, under
`DUR-22`'s grounding and subtraction rules.
_Avoid_: vault balance, armed balance, snapshot, the denominator (unscoped)

**Retained Escape accounting**:
The process-lifetime records of selected, checked Escape material and its transaction envelopes,
separate from the registry used to enumerate automatic release candidates (`DUR-10`, `DUR-22`).
The authorization journal also records the exact transaction, input, message and signer for
every local partial before egress (`DUR-29`).

**First-authorization cohort**:
The selected Escape records with complete checked material when this node first authorizes an
automatic Escape partial (`DUR-10`). A selected id can acquire material later. The cohort is
fixed at that authorization.

**Retirement mask**:
The permanent automatic-authorization ban on a retained transaction envelope with a committed
retirement certificate (`DUR-22`).

**SILENCE**:
The invariant that a duress ceremony is indistinguishable from a normal one across every observable
a node emits, against a coordinator that turns hostile at the wrench (`DUR-1`, `SEC-10`). It is
claimed in two tiers, below. It assumes no node ran a compromised release while the current PINs
were in use, that the adversary holds no copy of either PIN digest and that neither PIN is enrolled
in another vault (`SEC-10`), and that it holds no record of either PIN from any source (`DUR-1`).
_Avoid_: stealth, privacy, indistinguishability (unscoped)

**Tier 1 silence** / **Tier 2 silence**:
Tier 1 is the machine-proved part: before the concealment horizon the two PINs give equal semantic
observations — response code, detail and body, the read surfaces, alert kinds, message kinds,
destinations and lengths, and ordered effects (`S25.law1`, `DUR-1`). Tier 2 is the engineered and
measured part: timing, allocation, memory contents and lock counts, kept alike by wiping,
constant-work PIN evaluation and fixed padding, and measured under `F22`. Tier 2 is outside every
theorem.
_Avoid_: silence proved (without the tier), side-channel free

### Monitoring

**Watchtower**:
The duty every node performs against its own chain: alert on any Recovery-path spend and on any
vault spend it never validated and accepted (`WTC-17`, `WTC-18`).
_Avoid_: monitor (alone), watchtower service, co-sign check

**Alert**:
An event a node queues for the coordinator to pull from `/events`: a watchtower hit, or a
channel freshness diagnostic (`WTC-20`, `API-18`). A refusal is not an alert.
_Avoid_: notification, log line

**The `watch` command**:
The operator program's long-running poll that raises the alert classes `OPR-87` lists and runs an
isolated hook. Not the delivery watch, which is the watch `OPR-51` runs after a `/sign` submission.
_Avoid_: watch (bare), monitor

**Watchtower cursor**:
The `(height, hash)` anchors of the top of a node's scanned chain range and its next height, held in
RAM and reconciled against the active chain before every pass (`WTC-13`, `WTC-14`). The watchtower
start height is fixed at startup under `WTC-13`.
_Avoid_: cursor (bare), scan height, chain pointer

**Cache anchor**:
The `(height, hash)` a node's vault-unspent cache was computed at; a fire-time read is refused
unless it is the current tip (`WTC-5`).
_Avoid_: anchor (bare)

**Scan anchor**:
The block a cold full UTXO-set scan read at (`WTC-7`).
_Avoid_: anchor (bare), scan tip

**Settled depth**:
How far below the scan anchor a wallet import treats the chain as settled: a reorg no deeper
leaves that import's completion marker in force, and a deeper one can unseat it; a repair latches
only when no held marker's anchor is still active (`WTC-7`, `WTC-9`). A cost setting, not a
finality assumption.
_Avoid_: confirmation depth, finality depth, reorg limit

**Settled block**:
The block the settled depth below the scan anchor, or genesis on a shorter chain. The import is
re-proved against it, and a completion marker's anchor is it (`WTC-7`, `WTC-8`).
_Avoid_: anchor (bare), checkpoint

**Birthday**:
The lowest block height a wallet import covers: the settled block, or lower where an output the
scan found live or the walk found spent was created lower (`WTC-7`). A repair never raises it.
_Avoid_: start date, wallet creation time, rescan timestamp

**Completion marker**:
An inert descriptor a wallet import leaves behind, carrying the owner hash, its settled block and
its birthday. One of the conditions for wallet use is `WTC-8`'s "at least one marker whose
anchor is active". The marker follows the history proof. A checkpoint records the last proved
range before completion (`WTC-7`).
_Avoid_: checkpoint, note, wallet anchor

**Refusal**:
A node's structured decision not to sign, with a code and a check (`API-13`). A policy
outcome, never a transport error.
_Avoid_: rejection (that is the channel's word), error

### Rollout

**Core-proven**:
The milestone at rollout stage 1: full test matrix green, the Path suite driven on signet, and
the freeze (`OPS-37`). It means the protocol works — not that the system is deployable and not
that anyone outside has read it.
_Avoid_: v0 done, production-ready, launch-ready, audited

**Freeze**:
Stopping churn in a named artifact set so later stages build on something stable. Discipline,
not assurance (`OPS-45`).
_Avoid_: review, sign-off, audit, approval

**External review**:
The one independent human security review, at stage 9, gating the lift of the dust caps
(`OPS-45`, `SEC-40`). Automated panels do not count.
_Avoid_: review #1 / #2, panel, audit (unless a paid audit is meant)

**Production-ready**:
A later milestone: safe to hold meaningful savings. No earlier than stage 9.
_Avoid_: core-proven, v0 done

**Stage**:
One entry of the rollout ladder (`OPS-37`); complete when its Path suite has run against both its
vaults.
_Avoid_: phase, milestone, step

**Path suite**:
The behaviours a stage must exercise: honest hot spend, refresh, theft refusal, and — destructively
— duress arm through Lockdown, then Recovery (`OPS-38`).
_Avoid_: test suite, smoke test

**Survivor vault** / **Sacrificial vault**:
The stage vault that exercises only non-destructive paths and stays running, and the one driven
to its terminal end (`OPS-38`).
_Avoid_: main vault, test vault, throwaway vault

**Soft vault**:
This design's honest trust boundary: `t` compromised nodes plus the user key equals theft
(`SEC-32`).
_Avoid_: covenant vault, trustless vault

**Outcome** — **Nothing** / **Bounded** / **Denial** / **Theft** / **Loss**:
The five words `SEC-54`'s compromise-and-loss matrix allows for what an attacker or a key loss
achieves. Nothing: no valid request exists. Bounded: hot spends inside the allowlist and budget.
Denial: the coins reach the escape wallet or Recovery, under the Operator's keys, later than wanted.
Theft: coins reach a wallet the attacker controls. Loss: coins reach a wallet nobody can spend.
_Avoid_: compromise (unqualified), breach, exploit, "funds at risk"

**Custody drill**:
A restore of every key role performed from backups alone with the primaries set aside, plus
the failure-domain check and a reachability check of each recovery holder (`OPS-61`). The whole
defence for escape-key loss and recovery-key loss (`SEC-54`).
_Avoid_: backup test, key audit, recovery drill (that is `OPS-27`, opening the Recovery door)

### The formal layer

**Specification gate**:
A command in `tools/` that refuses an inconsistent or invalid specification artifact and is run
by `tools/check-all.sh`. Bare *gate* means this in `README.md`, `AGENTS.md`, `docs/gates.md` and `tools/`; in a
requirement it is qualified, because the set also uses *gate* for a runtime refusal — the
**release gate** (`DUR-8`), the ingress gates of `SPN-5` — and those are requirements, not checks.

**Formal model**:
The formal layer's explicit state, inputs and transition rules, about which a property is proved.
Bare *model* is `ADR-0012`'s Model A, Model B and Model R, or the threat model; the formal layer's
is *the formal model*, or a named compound — *the release-gate model*, *the ledger model*. Say
*model state* and *model invariant*; a bare *invariant* is one of `SEC-8`–`SEC-15`.
_Avoid_: model (bare), reference model (reads as the reference implementation), oracle (two
meanings already, neither the formal layer's: a surface that leaks a secret — `NCH-3`, the PIN
oracle — and, per `OPR-81`, an implementation-diverse tool that checks an artifact, `MAN-37`; a
Lean evaluator a signer imports is not an independent oracle for itself)

**Exhibit**:
A concrete input or trace the formal layer executes that exhibits a property or its failure — a hot
spend released once its Hold matures, a closed pair refused a quorum (`S25Exhibits`). A negative
exhibit, or counterexample, is a retained trap made executable; a positive exhibit is an admitted
input, and a formal model without one for each kind it admits is incomplete, because a rule that
refuses everything satisfies every prohibition. **Trace** stays the ordinary word for the sequence
kind; a trace is an exhibit once the formal layer executes it.
_Avoid_: witness (that is the segwit witness, `CHN-9`), test vector (that is `WIR`'s frozen bytes)

**Negative control**:
A deliberate break of one thing a specification gate guards, on a scratch copy, with the run failing
unless that gate goes red for that reason. One per gate that can be broken;
`.github/workflows/gates.yml` holds the list. In the formal layer a control is **planted**: it
breaks one rule of `S25Core` and names the exhibits that must then fail.
_Avoid_: control (bare — `OPR-78`'s ceremony controls are a requirement), mutation test (that is
what an implementation runs)

**Rendered region**:
The lines between `<!-- formal: S25.… -->` and `<!-- /formal -->` in a requirement — or in the ADR a
declaration names as its home, where a requirement keeps its worked figures — which are what the
named declaration emits. Compared line for line (*render*) or on the tokens the declaration
determines (*match*); drift is a red gate.
_Avoid_: generated section, snippet

**Emitted value**:
A scalar or formula string a tagged declaration emits so the copies gate can compare it to the
figure inline in the owning sentence and in every copy of it — `CHN-4`'s `4224679` in `CHN-1`,
`CHN-8` and `CHN-10`. The Lean constant cannot read the Markdown; the gate reads both.
_Avoid_: constant (says nothing about the comparison), magic number

**Observer projection**:
What a formal model says a party outside the node can see of one step — the response bytes, the
pulled surfaces and the peer effects — as a function of the state and the step, with everything else
omitted on purpose. SILENCE is a statement about two runs' projections, so what the projection omits
is what the statement does not cover, and the omission is named where the projection is defined
(`S25.PublicObs`).
_Avoid_: view, observable (bare — an observable is one field of a projection), trace (that is the
sequence), API surface

**Concealment horizon**:
The point up to which a SILENCE statement holds: on each step, the state ENTERING it is unarmed
or `max(time ratchet, effective time)` is strictly below that state's current `T` (`DUR-7`,
`DUR-13`, `DUR-14`). It is a guard on a step and not an instant, it may be zero (`DUR-14`: "a hot
spend in the hot domain at arm time whose `fire_at − epsilon_secs` has already passed collapses
the window to now"), and it is sticky by the quantification over the
prefix rather than by any property of that sum, which can still step back (`SPN-13`).
_Avoid_: window (that is `combine_slack_secs`' and the fire window's word), deadline (that is
`T`), cutoff

**Requirement index**:
The list `lake exe gate` emits, one line per tagged declaration, of which identifier each
formalizes. The only map between the formal layer and the documents. Always qualified: bare
*index* is `max_derivation_index` or a node's position.
_Avoid_: index (bare), manifest (that is the vault's), map

**Declaration list**:
The file `lake exe gate` writes beside the requirement index, which a backticked citation of a
Lean declaration resolves against (`ADR-0023` decisions 1 and 5).
_Avoid_: index, manifest, map

**Assumption**:
A named hypothesis a theorem takes as a parameter because its truth is not the theorem's to
establish — a chain backend's coherence, a cryptographic binding on the admitted domain, delivery
that is not partitionable per link, descriptor membership before it is derived. A theorem's
signature shows what it assumes; a formal model that omits something says so. In a Lean
signature the same thing is a *hypothesis*, `(hP : 0 < P)`.
_Avoid_: axiom (the formal layer declares none; the three logical axioms Lean supplies are not
assumptions and the gate's list does not enumerate these), residual (that is `SEC`'s word for an
accepted risk, which an assumption may name but is not)

**Property**:
A proposition about a definition or a trace, proved as a **theorem** under its stated assumptions
— by a hand proof, by `omega` or `grind` over every input, or by `decide` over a stated finite
bound, which is a theorem like any other. Neither is evidence about a running implementation;
that is a conformance item, and a proposition in an FFI type is not a runtime capability.
_Avoid_: guarantee, claim, requirement (a property is what a requirement's rule implies, never
the requirement), verified (against what?), complete (over which state space?)

## Flagged ambiguities

- **"witness"** — the segwit witness, always; the formal layer's concrete input is an
  **exhibit**.
- **"model"** — Model A/B/R and the threat model; the formal layer's is the **formal model**.
- **"policy"** alone — three meanings; always say spending policy, policy checks, or policy
  config. BIP-388's "wallet policy" is a fourth, and it is said only of the *Wallet policy file*.
- **"seed"** — of key material it is avoided: a guardian draws a *Parent secret* and no
  seed exists. Of `DUR-13`'s start it is the value `max(ratchet, now)` the start is seeded at.
  Say which.
- **"expiry"** — the signed request field `E`, never the Carrier deadline `D` and never a
  candidate's fire window deadline.
- **"host"** — key GENERATION is per device and always was; the RUNTIME is co-located at
  rollout stage 1 and on independent hosts from stage 2 (`OPS-51`). Say which.
- **"unconditional"** of Lockdown — about the decision, never the latency (`DUR-15`).
- **"silence"** — always scoped (`SEC-10`); it is not a claim against a compromised node.
- **"freeze"** — three things: the hot freeze of an armed node (`DUR-11`), the Operator's
  **second-PIN freeze** that causes it (`OPS-74`), and the rollout's **Freeze** of an artifact set
  (`OPS-45`). Say which.
- **"rejected"** — the channel's word for a permanent envelope-level refusal; a policy outcome is
  a **refusal**.
- **"confirmed"** — a chain fact about a transaction; a Carrier is **committed**, never
  confirmed.
- **"exposed"** — of AUTHORITY, the world-level record keyed by signer and sighash message; of a
  RESERVATION, the node-local bit `POL-18` reads off its own candidate. One transaction can have
  the first without the second (`POL-18`). Say which.
- **"sealed"** — of a HOST, the locked-down machine with no way back in (`ADR-0005`); of a
  VALUE, bound into the manifest preimage so a mismatch fails startup (`MAN-2`). Say which. A
  sealed value is one ENFORCEMENT of **federation-uniform**, never a synonym for it: asking
  "should this be sealed?" before "must every node agree on it?" is how `policy_version` stayed
  unsealed while the protocol required it to be uniform.

## Banned words

**cosigner** for a federation node (use only for an escape-wallet participant), **trustless**, **covenant** (out of scope), **audited**,
**production-ready** before stage 9, **cancel** (there is no cancel operation), **duress
response** (the retired toggle; duress is one mechanism), **unseal** (rejected),
**restart** of a node (there is none), **sign-log** (never built).
