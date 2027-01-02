# A Policy-Enforcing Soft Vault on Unmodified Bitcoin: the Protocol v2 Technical Paper

| | |
|---|---|
| Document | Technical whitepaper, informative |
| Protocol | Protocol v2, schema revision `5` (`ADR-0030`) |
| Date | 2026-12-22 |
| Normative sources | The numbered documents `00-overview.md` to `17-operator-program.md` and the decisions in `docs/adr/` |
| Implementation evidence | The Lean 4 implementation [`btc-policy-lean`](https://github.com/douglaz/btc-policy-lean): its documents and its verification record of the date above |
| Status | Experimental and pre-mainnet. No external security review has taken place (`F18`) |

> **Informative technical paper.** The numbered specifications and their ADRs govern Protocol v2.

`OVR-17` says "This set specifies the system and does not track which implementation has built which part of it".
The Lean implementation's public repository owns its conformance record. Sections 6.4 and 7
attribute the verification and measurement results to the builds and profiles used for each series.

## Abstract

Protocol v2 specifies a soft vault for Bitcoin. The Normal path requires the Operator's user key and
`t` of `n = 2t − 1` vault-node signatures. The Recovery path uses two of three recovery keys and a
per-coin relative timelock. The same Spend carries a user-signed Escape to a separate escape wallet.
A Hot spend waits through an off-chain Hold. The Duress PIN can arm a node at its Carrier holder
decision, suppress new Hot authority and schedule Lockdown independently of the Escape's delivery.

Each node runs as a guardian that holds its signing secrets and PIN digests in memory for the life of
the process. Routable vaults use manifest-pinned mutual TLS 1.3 on node links.

An executable Lean 4 formal model defines the node transition and the federation that composes it.
Section 6 states the six system laws with their premises, including the scope of Tier 1 SILENCE.
The dated Lean implementation verification record covers 822 named theorems, 63 planted formal
controls and 242 planted controls in its general control registry.
This specification checks 19 vector groups and exercises 62 formal negative controls. The regtest
evidence includes paired Normal and Duress measurements, eleven drills on five KVM guests, and a
24-hour soak with 25 successful checkpoints.

## 1. The problem and the design space

### 1.1 What breaks

| Approach | Key theft | Coercion of the holder | Insider collusion | Needs a consensus change |
|---|---|---|---|---|
| Single key, software or hardware | Total loss | Total loss: the holder can be made to sign | Not applicable | No |
| Hardware wallet alone | Raises the cost of extracting the key | No defence: the device signs what its holder approves | Not applicable | No |
| Plain `k`-of-`n` multisig held by one person | Resists fewer than `k` stolen keys | No defence: the coerced holder produces `k` signatures | Any `k` holders move everything | No |
| Custodial policy co-signer (2-of-3: user, user backup, service) | The service checks requests it signs | The holder can be made to use both user keys | Any two keyholders | No |
| Proposals such as BIP 119 or BIP 345 | Spending conditions enforced by consensus | Depends on the construction and custody | Depends on the construction and custody | Yes |
| This design, a soft vault | Normal path needs the user key **and** `t` policy-checked nodes | Duress PIN can arm the Escape and schedule terminal Lockdown (§5) | `t` nodes plus the user key is theft by construction (`SEC-32`) | No |

`SEC-32` says "`t` compromised nodes plus the user key is unrecoverable". The descriptor enforces the
signature threshold. With fewer than `t` compromised signing keys, a signing quorum includes a node that follows
the protocol. The other branch is timelocked Recovery. Nodes monitor its use under `WTC-17`'s requirement
to "scan its own chain every 10 seconds, first pass immediate".

### 1.3 Design commitments

- **No consensus change.** Standard P2WSH, a hand-written Miniscript template (`CHN-1`), BIP68
  relative locks, BIP143 signatures and Bitcoin Core relay policy, including package relay for the
  child that pays for a low-fee Escape (`OPR-86`).
- **The coordinator is trusted until the wrench and untrusted after** (`ADR-0010`, `ADR-0012`). It
  composes, relays and pulls alerts. It holds no federation key, never assembles a signed
  transaction and never broadcasts one.
- **Nodes are sealed and mortal.** A node has no administrative path, no reset and no upgrade in
  place (`ADR-0005`). A reboot kills it (`ADR-0007`). A dead node is replaced by rotating to a new
  vault, never by restoring the old one.
- **Executable specification.** Formalized clauses have Lean definitions, with selected figures and tables rendered or checked in Markdown
  (`ADR-0023`, `ADR-0030`).

## 2. System overview

A routable five-node example. The federation box represents every guardian. Each has its own
backend and sends Carriers and partials directly to the other guardians.

```mermaid
flowchart LR
    OP["Operator"] --> CO["Coordinator"]
    UK["User key"] --- CO
    CO -->|"POST /sign over TLS 1.3"| FN["Five guardians<br/>Direct node links over mutual TLS 1.3"]
    FN --> BC["Bitcoin Core backends"]
    FN -.->|"Eligible CPFP Escape parent in export interval"| EW["Escape-wallet custodian"]
    EW -->|"Parent and child package"| BC
    RK["Recovery keyset"] -.->|"Recovery after the per-coin timelock"| BC
    BC --> CH["Bitcoin"]
```

| Role | Holds or supplies | Boundary |
|---|---|---|
| Operator | User key, both PINs, read credentials | Authorizes requests and drives Recovery |
| Coordinator | Coordinator auth key | Trusted until the wrench (`DOM-2`, `DOM-3`) |
| Vault node | One federation signing key, its channel key and two PIN digests | `MAN-15` says "A node holds no signing key at rest" |
| Escape wallet | Independent spending authority | See the custody case in `SEC-54`, row 10 |
| Recovery keyset | Three keys, two required to sign | Authority per matured coin, under `CHN-4` and `CHN-10` |
| Bitcoin Core backend | Node's chain view | Policy-check input. The model takes the view as supplied |

## 3. The on-chain contract and the spend lifecycle

### 3.1 The descriptor

`CHN-1` owns the template for the spending policy:

```text
wsh(or_i(and_v(v:pk(USER),multi(t,NODE_0,…,NODE_{n−1})),and_v(v:older(RECOVERY_TIMELOCK),multi(2,REC_A,REC_B,REC_C))))
```

- **Normal path:** the user key and `t` of `n` node keys, with `n = 2t − 1` and `2 ≤ t ≤ 8`
  (`CHN-2`). The shape is chosen so that any two quorums intersect and `t` honest nodes remain
  after any `t − 1` withhold.
- **Recovery path:** two of three recovery keys after `RECOVERY_TIMELOCK`, a BIP68 time-based
  relative lock of the canonical form `0x00400000 | units`, `1 ≤ units ≤ 65535` (`CHN-4`). On a
  default vault it renders as `older(4224679)`, 30375 units of 512 seconds, which is 180 days.
  `S25.Figures.canonicalLockIff` proves that the parser's range test admits exactly the values of
  that form, which excludes a zero-length lock and a block-height lock. That one shared parser
  applies the test at every point a lock is read is a runtime requirement (`CHN-4`).
- **`or_i`** places an explicit branch selector in the witness, which the watchtower reads to
  tell a Recovery spend from a Normal one (`WTC-19`).

The lock is each coin's own and counts from that coin's confirmation; Lockdown does not restart
it. A confirmed Refresh gives the resulting coins their own timelocks (§3.2).

### 3.2 Transaction classes and operations

Each node derives a spend's class from the spend's own outputs, never from a label the
coordinator supplies (`CHN-30`). Vault change is excluded from the decision; the remaining
outputs make the transaction escape-class, hot-class or, when there are none, refresh-class.
`S25.Policy.classify` is the executable rule. Five operations use these classes:

| Operation | What it is | PIN | Held? | Owners |
|---|---|---|---|---|
| **Hot spend** | A Spend paying hot-allowlist destinations, carried with its mandatory Escape | Normal | Yes, `hold_secs` on the node's monotonic HotClock | `POL-11`, `POL-16`, `SPN-30`, `SPN-38` |
| **Escape** | The second transaction of every Spend: the same coins swept to the escape wallet, one per Spend at one signed fee | Rides with the Spend | Selected Duress Escape becomes eligible from `T`, subject to §5.1 and the delivery form | `CHN-14`, `DUR-10`, `DUR-37`, `DUR-38` |
| **Refresh** | A Normal-path self-spend with no destination outputs that resets the recovery timelock of the coins it spends | None | No; subordinate to pending spends | `SPN-43`–`SPN-49` |
| **Second-PIN freeze** | The Operator uses the Duress PIN during an unauthorized Hot spend's Hold; see the conditions in §5.3 | Duress | Terminal for nodes that arm | `OPS-74`, `OPR-90` |
| **Recovery** | Two recovery keys after the lock; no user or node signature | None | The timelock itself | `CHN-10`, `OPS-26` |

**The Hot budget.** `POL-11` defines "`hot_charge = hot_outflow + fee`". The per-transaction
cap applies to that charge. The separate fee cap in `POL-12` is "10%", a bug guard
(`ADR-0006`). Each node's rolling ledger uses `POL-16`'s "accepted hot spends whose reservation is
live". The federation-wide admission bound and its premises are in §6.2. The ledger lives in memory.

**The Escape's fee.** Each Spend carries one Escape at one signed fee (`ADR-0030`, decision 1).
`DUR-37` requires the "sealed floor met at the checked **upper** bound on finalized vsize" before
authorizing a partial, and no other fee test, whether or not the node has an escape operator: a peer
that has one can deliver with this node's partial. At handoff the node checks the exact witnessed
transaction at its exact size, with the sealed floor still met. A standalone broadcast requires current
mempool acceptance. A CPFP export requires the mempool's refusal for the fee and a signed fee below the
standalone requirement. Law 4 carries the eligibility and final handoff checks from a reachable node
state for an emitted Escape handoff.

`DUR-38` places export "at or before `T + combine_slack_secs` and strictly past
`T + delivery_horizon_secs`". With `MAN-7`'s defaults this is `(T + 60, T + 180]`.
Section 6.2 states the export theorem's premise and the full binding. The escape-wallet custodian
can then build a fee-paying child. `OPR-86` owns the package checks and submission through
`submitpackage`. The custodian sets the child fee ceiling with `--max-child-fee` (`OPR-91`). Relay and confirmation remain outside the theorem.

**Dust.** `CHN-19` says "at or above the dust threshold for its own script type as Bitcoin Core's
default dust policy computes it"; equality passes. The thresholds are 294 sat for P2WPKH,
330 for P2WSH and P2TR, 540 for P2SH and 546 for P2PKH under that policy. The model computes them
by Bitcoin Core's rule (`S25.dustThreshold`); that the two agree is a reading of its source, not a
theorem.

### 3.3 Refusal order

`SPN-26` starts with "the user signature on every input", then the prevout comparison and policy
evaluation. Shape, classification and the Hot reservation follow, in that order. The size check
uses the **maximum finalized vsize** (`CHN-34`), capped at 100 000 vB (`WTC-29`). Within policy
evaluation, `POL-6` owns the order that gives a destination refusal precedence over fee and Hot
caps. Escape validation is separate (`SPN-27`). A Refresh arrives "only as a RefreshRequest,
pin-less" (`SPN-43`) and stages no Carrier intent.

### 3.4 The life of a Spend

This schematic follows an accepted Spend through staging and the local holder decision.
Sections 5.1–5.4 cover refused requests, the concealment horizon and the release conditions.

```mermaid
sequenceDiagram
    participant C as Coordinator
    participant A as Origin guardian
    participant P as Other guardians
    C->>A: POST /sign with user-signed Spend and Escape
    Note over A: Authenticate, evaluate both PIN digests, validate and withhold node shares
    A-->>C: Accepted
    A->>P: Relay padded Carrier
    P->>P: Validate independently and relay to the other guardians
    P->>A: Authenticated relays count toward the holder decision
    Note over A,P: Each guardian decides when its own holder count reaches t
    alt Ordinary accepted pair
        Note over A,P: Open the pair<br/>Hot authority still waits for Hold and eligibility
    else Pair marked Duress
        Note over A,P: Arm locally, suppress new Hot authority and set T
        Note over A,P: A due tick latches Lockdown<br/>An eligible Escape can be handed off
    end
```

The release gate is `DUR-8`'s "sole authority to export a new partial". Any eligible guardian
with the required partials may combine and hand off under `DUR-29` and `SPN-39`. The
coordinator reads `/pending` from every node (`API-21`, `OPS-2`).

### 3.5 What a node reads from the chain

Each node keeps a vault-unspent cache. `WTC-6` orders its sources, from the "node-owned
**watch-only descriptor wallet**" through a delta walk with "a bounded disconnect when the
anchor is inactive" to a "cold **full UTXO-set scan**". Long operations use `WTC-4`'s "no total deadline" supervision and the initial chain
readiness is visible in `API-19`. A cache whose anchor is not the current tip is refused at fire time
(`WTC-5`). Every path serves "an immature coinbase output paying the vault script" (`WTC-6`),
because the Escape's coverage check counts it. The repair latch can restrict those paths (`WTC-9`).
A wallet import uses a settled block ten blocks below its scan anchor for accounting
(`WTC-7`, `ADR-0024`).

## 4. Ceremony, key custody and multi-host transport

### 4.1 A guardian is one process

`MAN-15` says "A node holds no signing key at rest." Each node runs as a guardian: one
operating-system process from its setup to its death (`ADR-0032`), which the coordinator reaches over
the guardian's own listener until it serves (`ADR-0040`).

- **The key comes from one draw in memory.** The guardian draws a 256-bit secp256k1 scalar from the
  operating system's random generator into locked memory, redrawing until it is valid. Its signing
  key is that scalar's `/0/0` child under a public constant chain code, its channel key is derived
  from the signing key, and the drawn scalar is wiped (`ADR-0032`, decision 2, amended by `ADR-0036`).
  No seed, preimage or file copy exists.
- **The PINs are typed once, at the coordinator.** It sends them to every guardian at the setup (`MAN-20`). The guardian
  refuses two equal PINs, and hashes each into a PIN slot. Each has "a fresh 16-byte salt"
  (`MAN-21`) and Argon2id version `0x13` with three passes, 65 536 KiB and four lanes, a 32-byte
  output that is wiped once a verifier is derived from it, no stored role label, an order drawn
  from the random generator, and locked memory that is never written anywhere.
- **Both PIN slots are evaluated.** A Spend that reaches PIN evaluation, including one with an
  empty PIN, runs both digests "unconditionally, in their stored order" (`SPN-16`). The node
  selects the verdict in constant time, with a double match failing closed to Duress. PIN-less Refreshes use their own handler (`SPN-43`).
- **Secrets are wiped.** The PIN, its transient copies, Argon2id working memory, signing and
  channel secrets and request bodies are covered by `STO-11`'s "zeroized on drop" rule and its
  ban on secret logging and disk writes. Secret-bearing buffers are allocated "at their final
  size before the secret is copied in" (`STO-11`).
- **One start, then death.** A guardian first prepares: it checks the sealed values, the local settings, its own
  keys and its backend, and hashes the PINs. A refused preparation leaves it alive. The coordinator starts the
  guardians only when all of them are ready, and each completes at most one start (`MAN-36`). A guardian writes
  no file, so nothing on its host can start a second one with the same keys (`STO-5`).

There is therefore no paper preimage, no PIN digest in any file, and nothing to destroy after the
ceremony beyond what a person wrote down beside the program (`OPS-35`).

### 4.2 The ceremony runs through the coordinator

"No step writes a file by hand, copies one between machines or fills one in" (`MAN-24`).

| Step | Where | What |
|---|---|---|
| 1 | Each key device | Escape, user and recovery keys, each made on the device that holds it |
| 2 | Each node host | The guardian is started with its endpoint and its Bitcoin Core, and shows a pairing code |
| 3 | Coordinator | `key new`, the coordinator auth key |
| 4 | Coordinator | `setup`, which takes the pairing codes and the vault's public values and does the rest |
| 5 | Each node host | The guardian's screen shows the values it got and a check code, compared before any deposit |

The pairing code carries the guardian's TLS key and a one-time secret, so each end knows the other before a
secret is sent (`MAN-49`). `setup` sends one configuration, the same text for every guardian, collects their
endorsements, asks for the two PINs, prepares every guardian, writes the sealed set and starts them together
(`MAN-36`). The credential of a guardian's Bitcoin Core is given on that guardian's host and never reaches the
coordinator (`MAN-25`).

The sealed set is public (`MAN-33`), so moving or backing it up moves no secret, and the backup set
is the sealed set (`OPS-24`). A ceremony that takes the hardware-signer option seals one more public
file, the vault as a BIP-388 wallet policy, which devices register (`ADR-0036`). For what
such a device's screen leaves out see `SEC-55`. `setup` builds the set in a staging directory of its own new folder and
publishes it with one rename (`MAN-32`).

A serving guardian has no setup interface left (`MAN-43`). A coordinator that is infected during the setup
learns both PINs, which is why the setup belongs on a freshly installed machine (`SEC-42`). A guardian refuses
to endorse or prepare a vault for `network = "bitcoin"` unless it was started with an explicit pilot setting,
which is an argument on its own host and in no message (`MAN-14`).

### 4.3 Transport: manifest-pinned mutual TLS 1.3

Each manifest pins endpoints "in exactly one of two forms" (`MAN-4`). Plaintext **loopback**
is for testing on one machine. **Routable** uses static `host:port` endpoints pinned in the
manifest and endorsed by each node. Under the routable form:

- **Profile** (`WIR-38`): TLS 1.3 only; `TLS_AES_256_GCM_SHA384` and
  `TLS_CHACHA20_POLY1305_SHA256`; X25519; Ed25519 certificates on both sides; no resumption, no
  compression, no renegotiation; one request per connection on a node listener.
- **Binding instead of a certificate authority** (`WIR-39`, `NCH-44`). Each process makes a fresh
  Ed25519 TLS key at start and a fixed-layout 324-byte self-signed certificate whose single
  extension carries a 64-byte low-`s` secp256k1 signature, by a key the manifest seals, over a
  tagged hash of the manifest hash and the TLS public key. A member's channel key and the
  coordinator auth key sign under distinct tags, so a binding proof is never valid as an envelope
  or endorsement signature. `NCH-44` says "the manifest is the only trust anchor": no chain, trust
  store, name or validity date is consulted.
- **Who reaches what is decided by the handshake** (`ADR-0033`, decision 6). Only a member's bound
  certificate reaches `/channel`; only the coordinator's reaches `/sign` on that listener. A request to a route its
  caller may not use is dropped with no HTTP response at all. Inside an admitted connection the
  envelope's own signature is still checked, so the transport adds a second check of the same
  sealed key and replaces none.
- **Authenticated reads** (`API-27`, `WIR-40`). On a routable listener `/pending`, `/events` and
  `/healthz` answer only the coordinator's bound certificate or a per-node 32-byte read credential
  carried as exactly one `Authorization: Bearer` header and compared over every byte. A read that passes method, path and header checks but lacks read authorization gets the fixed
  `401` with an empty body before the handler runs. The credential authorizes reading and nothing else.
- **The escape-operator session** (`DUR-38`, `WIR-41`). The node dials the pinned endpoint, pins
  the escape operator's Ed25519 key, presents its own channel-bound certificate, and runs a mutual
  HMAC-SHA-512 challenge and response over seven line-feed-joined values: a version line, a
  direction label, the `wallet_id`, the recipient, the parent's txid and one fresh 32-byte value
  from each side. The node sends the parent only after verifying the operator's proof, and only on
  that connection.
- **Visible partitions** (`OPS-75`, `ADR-0031`, decision 3). `/healthz` carries a `peers` report
  per peer, derived from transport outcomes alone and identical under both PINs, and the Operator
  alerts on any row whose `failing_since` is set. A per-link partition remains an accepted
  residual (§5.5).

## 5. The two-track duress machine

### 5.1 Two tracks

`DUR-2` calls these "two independent tracks". The safety track uses the Carrier holder decision.
`DUR-5`'s "pair duress bit" combines the intent's verdict with the retained verdicts for the same
spend commitment. A refused staged Carrier can arm a node. In `S25.refusedDuressDecisionArms`,
`i.localDuress = true` and `i.localAccepted = false` suffice to set the arm and preserve the
candidate list. Opening a candidate also requires local acceptance or an accepted replay.

From a reachable state, `S25.law2` preserves the arm, poison and Lockdown latches, and an armed
pre-state emits no new Hot authority. A poisoned pre-state emits no effects. `DUR-7` describes
the "dedicated deadline driver" that attempts Lockdown on every one-second tick with no backend
I/O. By definition of the tick, `S25.tickLocks` latches Lockdown when the node is armed and
`max(ratchet, effective time) ≥ T`. It works from any node state. The node refuses new Spend
and Refresh signing in Lockdown, and already-authorized signatures remain usable under their
release rules.

The sweep track uses the selected Escape. From `T`, any release still requires the candidate to
pass its eligibility checks, and any handoff requires the quorum, coverage and exact-transaction
checks in §6.2. Standalone broadcast and CPFP export have different handoff conditions (§3.2).
The safety track does not depend on a successful sweep.

### 5.2 From ingress to the deadline

| Stage | What matters | Owner |
|---|---|---|
| Ingress | An eligible Spend evaluates both PIN digests before signing and stages its intent according to the gate outcome | `SPN-5`, `SPN-16`, `DUR-4` |
| Relay | Padding depends on the request's class and public shape | `NCH-21`, `NCH-43` |
| Holder decision | For a locally accepted pair the release gate opens. A decision with the pair duress bit set arms the node and freezes new Hot authority | `DUR-5`, `DUR-10`, `DUR-11` |
| Fire and handoff | Hot authority depends on the Hold and eligibility. The selected Escape has its own eligibility rules and delivery form | `SPN-38`, `DUR-8`, `DUR-28`, `DUR-37`, `DUR-38` |

Relay payloads pad to "`S + 912` for a Spend and `S + 528` for a Refresh" (`NCH-21`),
where `S` is the canonical request's length with PIN, nonce and coordinator signature emptied.
For padded payload length `P`, the emitted envelope is "`511 + 4 × ⌈P / 3⌉` bytes and a Partial
envelope 1 263 bytes" (`NCH-43`). These are arithmetic figures
(`S25.Figures.padsDerived`, `S25.Figures.wireFigures`). For a bound `B ≥ 511`,
`S25.Figures.payloadFits` proves the size test equivalent to the envelope fitting `B`.
Wire behavior is measured separately (§7.1).

`DUR-13` starts the deadline computation at "the seed `max(ratchet, now)`" and lowers that start
using the matching Duress records. The computed deadline uses the configured duration and the
earliest Hot candidate still in play, then clamps a past deadline to effective time. A holder
decision on an armed node writes a deadline bounded by `max(T, now)`. The write's arithmetic
supplies that bound. `S25.ratchetMonotone` applies from any state under any reported clocks.
`S25.dueStaysDue` and `S25.dueTickLocks` start from an armed state whose ratchet has reached
its deadline. The deadline stays due across further steps, and a deadline tick latches Lockdown.

### 5.3 What the release gate establishes

With `n = 2t − 1`, a set of `t` holders can contain a single honest node, so counting receipts
proves nothing about who froze. What holds is the coupling in `DUR-8`: no partial leaves before
its candidate's authorized fire event, and an armed node releases no new Hot partial. For a step
from a reachable armed state, `S25.law2` excludes any effect authorizing a Hot member. Whether a coerced transaction can still reach a quorum
depends on its whole release history.

- `S25.law3` proves that a transaction paying outside the vault and the escape wallet never collects
  `t` distinct counted signers on any input, and is never handed off with its exact input facts,
  when no Normal opening covers any of its signing messages at the same input index. A step that
  arms the node is no Normal opening. The theorem takes a positive threshold, one input fact for
  each of its one or more inputs, and one shared signing-message function for which no other
  transaction has a message of this one at the same input. In this federation model, fewer than `t`
  keys are extracted. It models all node steps and records extracted keys separately.
- `S25.duressFreezeBlocksQuorum` proves, over a composed run `pre ++ post`, that every list of
  distinct counted signers for one input and signing message stays below threshold, given: a
  blocking list of members with distinct signing keys whose node states are armed at the end of
  `pre`; those keys unextracted in `pre ++ post` and their authority for that input and message
  unexposed in `pre`; the blocking list's size plus the threshold exceeding the membership; one
  signing-message function in every local configuration, for which no other transaction has a message
  of this one at the same input; an index that is an input of the transaction; and a destination outside the vault and the escape wallet.
  `S25.holderQuorumBlocks` derives the size premise for a valid policy and a blocking list of
  length `t`. `S25.duressFreezeBlocksHandoff` excludes the handoff of that transaction under two
  further premises: all federation members have distinct signing keys, and at every prefix of
  `pre ++ post` each resident partial's signer is counted for its message and input index, which
  is the model's supplied unforgeability premise.
- A partial an honest node released before it armed is never revoked. No theorem derives the
  blocking cohort from an Operator's submission, or guarantees that the Carrier reaches the
  cohort before the target can release (`OPS-74`).

### 5.4 The scope of SILENCE

`SEC-10` requires the "scope of SILENCE" to be stated with the claim.

**Tier 1, proved.** `S25.law1` takes two federations whose nodes are pairwise related by
`S25.ordinaryPinTwin`: the same policy, member, limits and cryptographic functions, with the
Normal and Duress verdicts of every PIN swapped and an invalid PIN invalid in both. Run on the
same action list, with the same clock, chain, transport and fault inputs, they give equal
observations while neither run's `crossedCutoff` is set. `S25.law1Adaptive` extends this to an
observer that picks each next action from what it has seen, for any number of steps. A run sets
`crossedCutoff` at the first step whose acting node, entering or leaving it, is armed with its
`max(ratchet, effective time) ≥ T`, and keeps that flag set. The semantic observations include the
response code, check, detail and body fields, `/pending`, the `/healthz` fields, `/events` alert kinds, message kinds, destinations and
lengths, and the order of effects.

**Tier 2, engineered and measured.** Bytes on the wire, time, memory, allocation and lock counts
are outside every theorem. The implementation's duty for them is `DUR-1`'s in full; the evidence
is wiping (`STO-11`), constant-work PIN evaluation (`SEC-23`), fixed padding (`NCH-21`) and the
paired measurement of `F22` (§7.1). `SEC-47` says "End-to-end timing has no hard gate".

**Premises of both tiers.** Neither tier applies unless the following hold, and no theorem
establishes any of them:

- the **release-history premise**: no node has run a compromised release while the current PINs
  were in use;
- the **digest premise**: the adversary holds no copy of either PIN digest, and neither PIN is
  enrolled in another vault in either role;
- the adversary holds no record of either PIN from any source (`DUR-1`);
- the adversary takes control of the previously honest coordinator at the wrench, controls the
  physical scene and runs no node. A copied signing key alone does not constitute a running node.

**Outside the claim, by construction.**

| Not covered | Why |
|---|---|
| After the cutoff | Lockdown replies and eligible Escape handoffs can become visible. On-chain settlement is public |
| A compromised node or guardian host | A node sees the PIN in plaintext; a copy read out of a running guardian's memory can come with both PIN digests (`SEC-10`, `SEC-28`) |
| A coordinator compromised before the wrench | It reads and substitutes the Normal PIN, so the Escape never arms (`SEC-42`). Theft is conditional on the attacker holding the Hot wallet keys (§8.1) |
| Traffic analysis beyond the padding | Under TLS an observer still sees who dials whom, when, and the size of each connection. Padding fixes each Carrier's size from its class and public shape so that no PIN changes it; it does not hide that a Spend happened, or a Spend from a Refresh, and two requests of different shapes differ in size |
| Power, electromagnetic and acoustic channels | Not measured |
| Peer-delivery report fields | `peers` on `/healthz` is "derived from transport outcomes alone" (`OPS-75`). The formal model omits it |
| The level of the used history | `history_used` on `/healthz` must be the same under either PIN (`API-20`). That is engineered, not proved: the formal model omits it |

### 5.5 Liveness is not claimed

Lockdown is unconditional in its decision, not in its latency. `F13` records that the delay
before Lockdown at `T` has no finite bound. An adversary who controls delivery per link between
hosts can arm a proper subset of honest nodes while the rest can continue signing. `DUR-35`
says "On real links the acceptance stands". `ADR-0031` rejected an agreement round because it
would still depend on delivery. The peer report makes the failing link visible (`OPS-75`). The formal model proves safety and conditional eligibility without guaranteeing Carrier delivery,
quorum formation, deadline-driver service, relay or confirmation.

## 6. Formal verification and executable specification

### 6.1 One executable layer

The rules live in `tools/formal/` as one Lean 4 layer (`ADR-0023`, `ADR-0030`, decision 7):

| Library | Holds |
|---|---|
| `S25Core` | One executable step function per node, `S25.Node.step`, and the federation that runs it, `S25.Federation.run`, from `S25.Federation.initial` over a list of actions |
| `S25Proofs` | Six system laws over every action list or every reachable node state |
| `S25Exhibits` | Named cases run through the same functions, each a theorem that the case holds |
| `S25Gate` | The axiom gate and the emitters for the tables and figures the documents carry |

A formalized clause's home is its tagged declaration. A figure written inline in a requirement is
held to the value its declaration emits, and a table between `formal` markers is regenerated from
its declaration, so the gate can detect drift in those checked copies. The action list, the
clock samples, the chain views and the delivery order are inputs; a law quantifies over them, so
it assumes nothing about who chose them beyond its stated premises.

### 6.2 System laws and premises

The [proof record](proof-boundaries.md) gives the complete statements. Federation runs start
from the initial world. Node laws apply to each step from reachable state.

| Law | What it proves and what it takes |
|---|---|
| SILENCE | `S25.law1` equates the semantic observations of pairwise `S25.ordinaryPinTwin` federations on a shared action list when both `crossedCutoff` flags are false. `S25.law1Adaptive` gives the same result for an observer selecting actions from earlier observations. See §5.4 for the PIN relation, cutoff and threat premises |
| Hot freeze and Lockdown | `S25.law2`, from a reachable pre-state, preserves its arm, Lockdown and poison latches. An armed pre-state emits no Hot authority, and a poisoned pre-state emits no effects |
| Threshold safety | `S25.law3`, over a federation run, excludes a quorum on any input and a handoff for the transaction and its input facts under §5.3's premises |
| Escape destination | `S25.law4` takes a reachable pre-state and an emitted Escape handoff. The resident has the same checked member and passes eligibility after retirement at the step's effective time. The exact transaction passes the check for its handoff kind, classifies as Escape, passes coverage on the step's chain view and retained history, and carries exactly `t` verifying witnesses per input from distinct signers in descriptor order |
| Hot admission bound | `S25.law5` takes distinct member nodes, distinct commitment ids, `0 < q` and charges at the stated amount at `q` or more of those nodes inside their trailing windows. Then `q` times the total charge is at most the number of nodes times `hot_max_per_window`. `S25.law5HotCharge` takes checked members charged their outflow plus fee, and `S25.federationSpendBound` expresses the result in local window budgets. For `n = 2t − 1`, `c < t`, `2t − 1 − c` honest nodes and `q = t − c`, use `S25.hotCoefficient`. With `t > 0` and `c = 0` this gives `(2 − 1/t)` window budgets under the same distinctness and charge premises (`S25.hotCoefficientC0`). `POL-20` calls it an "**acceptance-time admission bound**, not a rolling completion-loss bound" |
| Witness before authority | `S25.law6` takes a reachable pre-state and an emitted authorization or handoff. The authorized transaction is in that node's accepted history with a verifying user signature on every input. A handoff carries those same signatures |

**Hold.** `S25.holdNeverShortened` takes a reachable initial state, a resident before the run,
and a Hot resident of the same generation after it whose eligibility check returns true.
Monotonic time since the original reservation is at least the full Hold.

**Escape after Lockdown.** `S25.lockdownEscapePaysSealed` takes a reachable, locked-down pre-state
and an emitted handoff. The transaction has Escape class under the sealed policy, passes coverage
after retirement on that step's chain view and has a full quorum. The peer-step preservation
theorem `S25.peerCannotCloseEscapeWindow` takes an armed node with an opened Escape resident and
a duress-selected slot. The action is a channel action, and the coordinator high-water mark,
wall time and any registration wall sample are bounded by a time no later than both `T` plus
slack and the slot's window close. The step preserves the arm and an opened resident of the same
generation and checked member with a duress-selected slot.

**CPFP export.** Given an emitted `ExportEscapeParent` from any state,
`S25.exportedInWindow` gives the interval in §3.2 at that step's effective-time sample and a
present, authenticated, authorized session bound to the vault, the provisioned recipient, the
exact parent's transaction id and the provisioned link. This is a claim about an emitted effect,
with the session supplied as input.

**Recovery.** `S25.Figures.canonicalLockIff` characterizes the admissible raw lock values, and
`S25.recoverySequenceMatchesLock` takes
`recoveryTransaction lock coins outputs = some tx` and gives version 2 and the same canonical lock
in every input sequence. Recovery belongs to the chain, outside the federation laws.

### 6.3 Verification gates

- **No axioms beyond Lean's three.** `lake exe gate` refuses, for every constant of every project
  module, a dependency on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, so a
  `sorry` or a `native_decide` anywhere is red. `leanchecker --fresh` then replays every
  declaration through the kernel.
- **Planted faults.** `tools/check_formal_controls.py` holds 62 plants. Each breaks one rule of
  `S25Core` in a scratch copy and names the exhibits that must then fail, and no other exhibit may
  fail unless the plant lists it. That is evidence an exhibit can fail; it says nothing about a
  rule with no plant.
- **Executable vectors.** `tools/check_vectors.py` runs 19 vector checks: the fenced vector blocks
  of `08-wire-contract.md` and the fixture groups of `tools/protocol-vectors.json`. It recomputes
  each published digest from its preimage, serializes the witness-weight fixtures and recomputes
  the padded channel shapes.
- **Gate controls.** The workflow breaks a document deliberately on every run and asserts that
  each breakable gate rejects it (`tools/check_gate_controls.py`).

### 6.4 From the formal layer to a running node

The Lean implementation compiles a **port** of `S25Core` into its node, with this repository's
requirement tags removed and several specification constants written as literals. The node holds
one core state per process and steps it through thin adapters for HTTP, the channel, the clocks and
Bitcoin Core, and that implementation proves, in a module of its own, that the adapters agree
with the port's steps and projections. The verification snapshot for the build published to its
public default branch on 2026-12-22 records a full gate whose 38 stages all pass. It checks 822
named theorems and 8,743 transitive declarations, 3,895 of them theorems, across the port, its
proofs, its exhibits, that agreement module, its Bitcoin wire codec and its federation trace replay, for any
axiom beyond Lean's three standard ones, `sorry` or `admit`. It replays `Main`, `Node.Main`,
`Operator.Main`, `Node.S25Agreement`, `S25Exhibits`, `BtcCodec` and `Tests.FedTraceReplay` with
`leanchecker --fresh`. It exercises 63 planted formal controls and 242 planted controls in the
general control registry. The gate also checks the codec's
[46 golden vectors](https://github.com/douglaz/btc-policy-lean/blob/main/packages/btc-codec-lean/vectors/golden-vectors.json).
Five live suites passed in sequence on a build with the same runtime,
verifier, codec and regtest sources: a single-backend journey, a five-backend federation, a
multi-host federation over TLS 1.3, a drill of the operator guide and the `F22` measurement.

**Proofs over the implementation's own code.** The implementation also proves properties of its
code that this repository's formal layer does not state. Each item names the premises its theorem
takes; the implementation's [formal-core notes](https://github.com/douglaz/btc-policy-lean/blob/main/docs/formal-core.md)
own the full statements.

- **Bitcoin wire codec and BIP-143 binding.** `BtcCodec` proves canonical `CompactSize` framing for
  unsigned 64-bit values and serialization round trips for well-formed transactions. The legacy
  round trip requires at least one input and an empty witness list. The SegWit round trip requires
  one witness stack per input, with at least one nonempty stack. The codec builds the byte-level
  BIP-143 `SIGHASH_ALL` preimage, checked against the published BIP-143 examples. With the selected
  input at the supplied index, the verifier's cached digest (`Verifier.Sighash`) agrees with the
  codec's digest for the same scriptCode and amount. The node's numeric signing message also agrees
  with the codec-based definition, including the fallback value for an invalid index.
  `bip143_preimage_binds_outflow_and_script` takes two valid signing requests, each with
  well-formed unsigned wire fields, txids that fit in 32 bytes, an in-range input whose outpoint
  matches its input fact, and an amount and scriptCode length that fit in 64 bits. It assumes
  four pairwise collision exclusions for the prevouts, sequences, outputs and final preimage.
  From equal signing messages it derives equal unsigned transactions, including the output
  amounts and destination scripts, and equal selected outpoints, amounts and scriptCode bytes.
  The same outputs yield the same Hot outflow under a fixed spending policy. A checked example
  gives two distinct valid requests satisfying all four exclusions. `SIGHASH_ALL` omits `scriptSig`,
  so the binding is over unsigned transactions. The proof assumes separation for the compared
  byte strings and leaves SHA-256d collision resistance unproved. [S25Proofs.Bip143](https://github.com/douglaz/btc-policy-lean/blob/main/S25Proofs/Bip143.lean)
- **Hot velocity under reorganization.** `reorg_never_amplifies_hot_velocity` takes a
  step that settles, watches the chain, prunes, receives a partial, checks a release or ticks the
  deadline, and one wall sample at or above that step's raw wall time. Measured at that sample,
  the step never increases the remaining Hot window budget. Exposed charges stay active through
  the inclusive monotonic window boundary, and an expired unexposed reservation is already
  inactive at that sample. Admission of a new request is outside this theorem and has its own
  accounting. [S25Proofs.Velocity](https://github.com/douglaz/btc-policy-lean/blob/main/S25Proofs/Velocity.lean)
- **Federation quorum and SILENCE.** `federation_no_quorum_theft_under_reorg` takes
  a federation run, a valid signing request with an output outside the vault and the escape
  wallet, every configured node using the BIP-143 signing-message function, and fewer than `t`
  extracted keys at the end of the run. Every signing request from an emitted authority row at
  the target input index must be valid and satisfy the four pairwise exclusions with the target.
  A list of at least `t` distinct signers, each counted by key extraction or exposed authority for
  the target signing message and input, includes a member outside the extracted keys whose
  authority for that transaction and selected outpoint, amount and scriptCode traces to a
  Normal opening and to the scheduled node attempt that
  emitted it. Its fee-inclusive charge fits the per-transaction cap, and its ledger fits the
  window cap at every prefix of the run, including under differing chain views and undelivered
  frames. `federation_silence_pre_horizon` takes coupled federation states with pairwise ordinary
  PIN-twin configurations and one common action. If both resulting `crossedCutoff` flags are
  false, the newly emitted public observations are equal and the states remain coupled.
  `federation_trace_silence` gives equal modeled observations from the initial states of pairwise
  ordinary PIN-twin configurations on a common schedule whose final flags are both false.
  [S25Proofs.Federation](https://github.com/douglaz/btc-policy-lean/blob/main/S25Proofs/Federation.lean)
- **Federation replay.** The executable five-node replay `Tests.FedTraceReplay` exercises ordered
  and delayed deliveries, a partition, Hot authorization and settlement, rollback, refusal and
  Escape. It uses deterministic signature and backend fixtures.

The agreement theorem covers the adapter's projections of the port's steps. None of these proofs
covers liveness, routable transport over a federation run (`bps-q2jk`), the cryptographic
primitives (SHA-256d collision resistance, secp256k1, Ed25519, Argon2id and TLS), decoding outside
`BtcCodec`, or native execution through C, OpenSSL, libsecp256k1 and the operating-system kernel.
Mechanical equivalence between this repository's `S25Core` in `tools/formal/` and the
implementation's port is also unproved. See the implementation's
[local-gate guide](https://github.com/douglaz/btc-policy-lean/blob/main/docs/local-gate.md).

### 6.5 Proved and unproved boundaries

Every row but the last two describes this repository's formal layer in `tools/formal/`. The last
two describe the Lean implementation's proofs over its own code (§6.4), which that repository owns.

| Proved, with the premises below | Outside that proof |
|---|---|
| Semantic SILENCE on pairwise PIN twins with the shared inputs and cutoff guard in §5.4 | Wire bytes, latency, memory, allocation and lock counts. The empirical series measure a subset (§7.1) |
| Threshold safety over every federation run, whatever link each step takes, with the signing-message and opening premises in §5.3 | Progress under any schedule, including Carrier delivery, quorum formation, deadline-driver service, relay and confirmation |
| The blocking-cohort result over `pre ++ post` with the premises in §5.3 | Whether an Operator's freeze submission produces that armed cohort in time |
| The latches from a reachable state and the due tick from an armed state whose ratchet has reached its deadline (§5.1–5.2) | The wall-clock rollback family before the ratchet or a tick reaches the deadline |
| Escape eligibility, coverage and witnesses from a reachable pre-state at an emitted handoff, and session binding at an emitted export (§6.2) | Whether the escape operator is reachable during the interval or can relay a package |
| Fee-inclusive Hot admission for the distinct, charged cohort and trailing windows of §6.2 | Completion or loss per rolling window |
| Prior user-signature verification for effects from a reachable node state (§6.2) | Cryptography. The configuration supplies checks, hashes and PIN verdicts. The concrete byte-level BIP143 P2WSH preimage and its binding are outside this layer; §6.4 gives the implementation's theorem over its codec and that theorem's premises |
| The canonical Recovery lock and transaction sequence for a successful composition (§6.2) | Bitcoin consensus, script execution, relay policy and mempools. The model takes a chain view |
| Padded sizes as arithmetic with the payload-fit bound in §5.2 | A running implementation's actual padding |
| `S25.linkRefusedInert` for a step whose action has a refused link. `S25.channelAdmissionBound` for a relay or partial naming a sender whose step emits an effect or changes state beyond the returned permit. These treat transport authentication as input and feed none of the six laws | TLS handshake, certificate binding, wire confidentiality, the sending side, and an exhibit of a federation run on routable endpoints. The laws over `S25.Federation.run` take the link of each step as input and cover every value |
| Transition rules over decoded requests | JSON, PSBT and descriptor decoding |
| Lean implementation's codec round trips, BIP-143 binding, Hot-velocity non-amplification, federation quorum and pre-cutoff silence over its own code, with the premises in §6.4 | Liveness, routable transport over a federation run (`bps-q2jk`), collision resistance of SHA-256d, the security of secp256k1, Ed25519, Argon2id and TLS, and decoding outside `BtcCodec` |
| Lean implementation's adapter agreement with its port (§6.4) | Native execution and FFI, including the Lean and C toolchains, libsecp256k1, OpenSSL, the C shim, glibc, kernel and process isolation. Equivalence of the port and the specification's formal layer also remains unproved |

## 7. Empirical evaluation

The Lean implementation's [F22 report](https://github.com/douglaz/btc-policy-lean/blob/main/docs/f22-empirical-report.md)
records the paired series. The five-guest drill and soak figures come from the separate pilot
operator's reports dated 2026-12-19 and 2026-12-20. All measurements here used regtest.

### 7.1 Paired Normal and Duress measurement (`F22`)

`F22` asks whether anything outside a node can tell the Normal PIN from the Duress PIN before
`T` on the surfaces Tier 1 leaves out: exact byte lengths and latency.

**Method.** The mixed-cost series use 30 test-cost pairs and two additional pairs at production
Argon2id cost (3 passes, 65 536 KiB and 4 lanes for the PIN digests and Carrier stretch). One
series uses 31 production-cost pairs. Even pairs run Normal first and odd pairs Duress first. Each arm gets a
fresh sealed 3-of-5 vault, five fresh nodes and its own funded coin, then makes one accepted Spend,
five Refreshes refused as subordinated, one over-budget Spend refused `HOT_BUDGET_EXCEEDED`
(staged under Duress), and three rounds of the three read routes, all before `T`. Requests are
regenerated until every signature is 70 DER bytes, and both PINs have equal length. The harness compares byte lengths on the measured surfaces. On the series-level timing samples, three tests compare each surface's per-arm medians:
two-sided Mann-Whitney U, two-sample Kolmogorov-Smirnov, and a paired sign-flip permutation test
with 10 000 relabelings. A surface fails if any p-value is below 0.001, a threshold fixed before
the measured runs.

**Results.**

| Series | Transport | Pairs | Byte divergence | Smallest p-value |
|---|---|---|---|---|
| Build series | Plaintext loopback | 30 test-cost + 2 production-cost | 0 bytes on 8 surfaces and every Carrier | 0.3708 (permutation, `channel-spend`); a repeat at a later build passed at 0.0347 |
| Production-cost series | Plaintext loopback | 31 production-cost | 0 bytes | 0.1088 (Kolmogorov-Smirnov, `sign-accepted`) |
| TLS 1.3 series | Five network namespaces | 30 + 2 | 0 bytes, Carrier sizes taken per TLS connection | 0.0297 (permutation, `channel-refresh`) |
| Relay revision series | Five network namespaces, TLS 1.3 | 30 + 2 | 0 bytes; exactly 140 Carrier connections in each of 64 arms | 0.055 (Kolmogorov-Smirnov, `channel-refresh`) |

Over TLS 1.3 a Spend Carrier connection measured 4 885 bytes out and 904 back and a Refresh
Carrier 3 265 and 904; the two request sizes differ by 1 620 bytes, matching the difference
predicted by padding for those two measured request shapes. In the five-VM drill of
§7.2, four further Normal and Duress pairs on separate guests had equal serialized lengths and
equal guardian-to-guardian bytes per link, with Mann-Whitney p 1.000, Kolmogorov-Smirnov p 0.534
and permutation p 0.631. The capture scan found zero occurrences of the enrolled PIN strings.

**Controls.** Three Duress-only defects were planted in a scratch build and every one failed the
measurement: one extra byte in an armed node's `/sign` reply (31 divergences, one per pair); a
15 ms sleep after a Duress verdict on each node (all three tests for both accepted and refused
Spend replies gave `p ≤ 10⁻⁴`); and a
single 15 ms sleep on the origin's reply only, caught by the two rank tests (Mann-Whitney
`5.9 × 10⁻⁶`, Kolmogorov-Smirnov `1.1 × 10⁻⁸`) while the mean-based permutation test alone
(`p = 0.025`) would have missed it.

**What the measurement found.** Setting up and running the series surfaced three defects, none
of which depended on the PIN: a certificate whose DER binding signature varied in length between
processes, now a fixed 64-byte field; a listener's `close_notify` that a caller could cut off,
which made Carrier replies differ by 24 bytes in some pairs and is now flushed with the response;
and a relay pass that ran inside the request, which made the number of Carrier exchanges depend
on scheduling and now runs on per-peer workers. The first two were fixed before the TLS 1.3
series, the third before the relay revision series.

**Limits.** In the build series the paired shift detectable at 80 % power was about 22 to 35 ms
on the three `/sign` surfaces and under 1 ms on the read routes, so smaller differences on
`/sign` remain unresolved.
All series ran on one physical host shared with other work; scheduler noise dominates `/sign`
latency. The planted controls ran on the loopback form only. A later change replaced the two
labelled PIN digests with the two unlabelled slots of `MAN-21`; the measurement passed again at
the build current on the date above, but the tables summarized here predate that change.

### 7.2 Multi-host drills on five KVM guests

Five KVM guests on one physical host, one guardian and one Bitcoin Core per guest, with the
coordinator, the escape wallet and the recovery keys on the same host, all on regtest. The coordinator's backend was in addition to the five guardian
backends. Drill 7 reused drill 1's
vault. The other drills sealed fresh vaults, including one per arm of the paired wire drill.
Eleven drills completed, with 39 recorded steps including setup and the closing scan:

| Drill | What was exercised | Outcome |
|---|---|---|
| 1 | Ceremony, startup over TLS 1.3, a Hot spend withheld during its 30 s Hold and then mined, a PIN-less Refresh, a node killed in Hold with four survivors releasing on schedule | ok |
| 2 | A Duress spend answered as Normal; all five guardians locked down; the standalone Escape mined and the Hot never left | ok, Lockdown alerts raised |
| 3 | An Escape below the standalone relay requirement was exported over TLS 1.3 about 10 s after `T`, within the configured `(10, 60]` s interval after `T`. The parent and fee-paying child confirmed | ok |
| 4 | 200 ms ± 50 ms delay and 2 % loss on one link, then on all five: Hot released after its Hold; a Duress spend locked all five down | ok |
| 5 | Two nodes partitioned from the rest while a Hot spend was in Hold and a Duress spend arrived: no Hot broadcast across the 120 s window; the connected guardians locked down; the Escape went out | ok |
| 6 | One node's Bitcoin Core killed before `T`: that node latched Lockdown without it; the other four completed the Escape | ok |
| 7 | Loss of one guardian, loss of two, then quorum loss. Recovery was refused before its 2 048 s test lock, then confirmed with no guardian alive | ok, alerts raised |
| 8 | A commitment the coordinator's journal did not hold appeared on `/pending`; the watch alerted at once, inside its Hold; the second-PIN freeze locked all five down; the Escape was mined | ok, alert raised |
| 9 | A killed guardian's configuration refused to a new guardian on the same inode; a guest reboot left an empty RAM disk and a dead node | refused and demonstrated as designed |
| 10 | One guardian's clock stepped 900 s ahead: freshness refusals alerted, the Hot did not leave early, a Duress spend still locked down four of the five guardians | ok, alert raised |
| 11 | Paired Normal and Duress wire measurement across the five guests (§7.1) | ok |

A closing scan searched 678 desk files for 620 known scalars, PINs and credentials and found zero matches.

### 7.3 A 24-hour soak

A vault exercising the non-destructive paths ran on the same five guests
from its seal for 24 hours and 4 minutes. It recorded 25 hourly checkpoints with none failed, five
Hot spends each withheld through its Hold and then mined, three Refreshes mined, no alert at any
checkpoint, every guardian serving and every backend at one tip, and a clean retirement plan for
274 950 000 sat at the stop. The report ends with that plan. An earlier attempt passed nine checkpoints over eight hours before
the physical host rebooted. The completed run used a fresh vault.

### 7.4 What the empirical work does not show

- **One physical machine.** The namespace runs share one kernel and bridge; the drills share one
  hypervisor. There was no WAN latency, separate hardware, address translation or name server.
- **Regtest only.** No signet run is reported here and no mainnet value has been held.
- **Build drift.** The five-VM drills and the soak ran on 2026-12-19 and 2026-12-20 against an
  earlier build. The later build was exercised by the five live regtest suites, not by a
  repeat of the VM runs.
- **Scope of the scans.** The wire and file scans search for byte strings the harness knows; a
  clean scan is not a proof that a ciphertext or a file reveals nothing.

## 8. Threat model, trust boundaries and status

### 8.1 Adversaries

The outcomes below are selected from `SEC-54`. That matrix gives the exact attacker credentials,
the Operator's remaining authority and the per-coin conditions on Recovery.

| Adversary | Outcome and conditions | Source |
|---|---|---|
| Holds the user key without a PIN or digest copy | Nothing for a SpendRequest. The row assumes no coordinator credential | `SEC-54` row 1 |
| Holds the user key and Normal PIN | Bounded under the charged-cohort conditions in §6.2. The second-PIN freeze requires a blocking cohort in time (§5.3) | Row 2, `OPS-74` |
| Controls the scene and takes the coordinator at the wrench | Denial under the Tier 1 scope in §5.4 with the escape-wallet authority out of reach. A reachable armed node emits no new Hot authority, and a handoff from reachable state has the destination and coverage properties of §6.2 | Row 9 |
| Also holds the escape-wallet spending authority | Theft if the sweep pays that wallet and confirms | Row 10 |
| Compromised the coordinator before the wrench | Bounded theft under the same admission conditions, if the attacker can spend what reaches the Hot wallet. `SEC-42` includes a wrench that "begins mid-spend while the normal PIN is in RAM" | Row 8, `SEC-42` |
| Holds fewer than `t` node keys, with or without the user key and Normal PIN | At most the Bounded outcome above. Threshold safety takes the premises in §5.3. See §5.4 for the distinction between running a node and holding a copy of a signing key | Row 11 |
| Holds a quorum of node keys without the user key | Nothing for a fresh Normal-path spend | Row 12 |
| Holds a quorum of node keys and the user key | Outside the design's threshold defence | Row 13, `SEC-32` |
| Holds two recovery keys | Can spend each matured coin still in the vault. Bitcoin enforces the per-coin timelock, outside the federation proof | Row 14, `CHN-10` |
| Observes or controls the network | On routable links, TLS protects content under the supplied authentication and confidentiality assumptions. Endpoints, timing and lengths remain visible, and delivery can be partitioned (§5.5) | `NCH-44`, `DUR-35` |
| Controls relay or ordering | Denial, with Recovery when available per coin and subject to relay and confirmation | Row 15 |
| Controls one node's chain view | The node may refuse, alert falsely or decline an Escape. Law 6's prior user-witness property takes a reachable state and an emitted authorization or handoff | `OVR-9`, `WTC-5`, `S25.law6` |

### 8.2 Known open items

From the specification set, at the date above:

- **Design findings**, a selection; `16-open-findings.md` lists them all, with the owner decisions
  still pending: a freshness high-water that can leave a peer refusing new messages (`F3`), no finite bound on the
  delay before Lockdown (`F13`), no external human review (`F18`), the coercion procedure's
  unreviewed human side (`F21`), no hard timing gate (`F22`), an immature coinbase that can hold
  off a Spend for 99 blocks (`F69`), and the owner decision on a non-terminal route that moves a
  whole vault (`F71`).
- **Tracked specification work**: the `descriptor-backup.json` member name, which the text and the
  implementation's operator kit spell differently (`bps-ybzt`); carrying transport identity over
  a federation run (`bps-q2jk`); checking the CPFP parent against Bitcoin Core's package rules
  (`bps-djpq`); and a fixed criterion for choosing the standalone or the CPFP Escape (`bps-ta43`).

From the implementation's verification snapshot of the same date, §6.4 and §6.5 list what its
proofs leave open, including mechanical equivalence between its port and this repository's
`S25Core`. The [implementation's public documentation](https://github.com/douglaz/btc-policy-lean)
owns its conformance status and runtime limitations.

### 8.3 Status: experimental, pre-mainnet

> **Do not hold real funds with any implementation of this protocol.** No external human has
> reviewed the design (`F18`). All empirical evidence is from regtest on one physical host.
> Mainnet use is refused unless each guardian endorsement and start carries an explicit pilot
> setting (`MAN-14`); the Lean implementation's guardian exits on `network = "bitcoin"` without
> `--pilot-mainnet`, and its built-in test signer refuses mainnet with no override. Every mainnet
> rung of the rollout ladder is capped at dust and watched by an independent observer (`OPS-41`),
> stages 2 to 5 are laboratories under a test-only waiver (`OPS-40`), and no rollout to mainnet
> has been authorized.

## 9. References

**Normative documents** (authoritative; this paper defers to them):
[`00-overview.md`](../../00-overview.md),
[`01-domain-model.md`](../../01-domain-model.md),
[`02-onchain-contract.md`](../../02-onchain-contract.md),
[`03-policy-checks.md`](../../03-policy-checks.md),
[`04-spend-lifecycle.md`](../../04-spend-lifecycle.md),
[`05-duress-and-lockdown.md`](../../05-duress-and-lockdown.md),
[`06-node-channel.md`](../../06-node-channel.md),
[`07-node-api.md`](../../07-node-api.md),
[`08-wire-contract.md`](../../08-wire-contract.md),
[`09-manifest-config-ceremony.md`](../../09-manifest-config-ceremony.md),
[`10-watchtower-and-chain.md`](../../10-watchtower-and-chain.md),
[`11-state-and-persistence.md`](../../11-state-and-persistence.md),
[`12-security-requirements.md`](../../12-security-requirements.md),
[`13-operations-and-rollout.md`](../../13-operations-and-rollout.md),
[`14-known-defects.md`](../../14-known-defects.md),
[`15-conformance-checklist.md`](../../15-conformance-checklist.md),
[`16-open-findings.md`](../../16-open-findings.md),
[`17-operator-program.md`](../../17-operator-program.md).

**Orientation:** [`README.md`](../../README.md), [`executive-summary.md`](../../executive-summary.md),
[`CONTEXT.md`](../../CONTEXT.md) for vocabulary.

**Decisions:** every ADR from `ADR-0001` to `ADR-0033` is in [`docs/adr/`](../adr/), indexed in
[`docs/decisions.md`](../decisions.md). The ones this paper leans on most:
[`ADR-0012`](../adr/0012-model-b-spend-and-duress-architecture.md) (Model B and the two-track machine),
[`ADR-0014`](../adr/0014-hot-spend-bound.md) (the Hot budget),
[`ADR-0021`](../adr/0021-the-compromise-and-loss-matrix-and-what-the-set-does-not-defend.md) (the compromise-and-loss matrix),
[`ADR-0023`](../adr/0023-a-formalized-clause-lives-in-lean-and-the-markdown-renders-it.md) (the formal layer),
[`ADR-0030`](../adr/0030-protocol-v2-simplification.md) (Protocol v2),
[`ADR-0031`](../adr/0031-multi-host-mtls-and-cpfp-defaults.md) (multi-host transport),
[`ADR-0032`](../adr/0032-ram-only-single-session-ceremony.md) (the guardian), and
[`ADR-0033`](../adr/0033-routable-profiles-and-public-sealed-ceremony.md) (routable profiles and the public ceremony).

**Proof record:** [`docs/research/proof-boundaries.md`](proof-boundaries.md).

**Gates:** [`tools/`](../../tools/), run by `tools/check-all.sh`; the published vectors are
[`tools/protocol-vectors.json`](../../tools/protocol-vectors.json).

**Implementations:** the Lean 4 implementation whose evidence §6.4 and §7 summarize,
[`douglaz/btc-policy-lean`](https://github.com/douglaz/btc-policy-lean), with its own status,
trust-boundary and empirical reports; and the Rust reference implementation the set was first
extracted from, `btc-policy-rust`, whose evidence concerns Protocol v1.
