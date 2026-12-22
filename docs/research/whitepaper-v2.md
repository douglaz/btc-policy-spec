# A Policy-Enforcing Soft Vault on Unmodified Bitcoin: the Protocol v2 Technical Paper

| | |
|---|---|
| Document | Technical whitepaper, informative |
| Protocol | Protocol v2, schema revision `5` (`ADR-0030`) |
| Date | 2026-12-22 |
| Normative sources | The numbered documents `00-overview.md` to `17-operator-program.md` and the decisions in `docs/adr/` |
| Implementation evidence | The Lean 4 implementation [`btc-policy-lean`](https://github.com/douglaz/btc-policy-lean): its documents and its verification record of the date above |
| Status | Experimental and pre-mainnet. No external security review has taken place (`F18`) |

> **This paper is not part of the specification.** It explains and summarizes. It defines no
> requirement, adds no identifier, and states no rule that the numbered documents do not already
> own. Every rule it mentions is cited to its owner, and where this paper and an owner differ, the
> owner is right and this paper is wrong. Implementation figures are a dated snapshot.

`OVR-17` says "This set specifies the system and does not track which implementation has built which part of it".
The implementation's own repository, not this paper, is therefore the record of what that
implementation builds and what it lacks. The figures in §6.4 and §7 are a snapshot of that
implementation's documents and of its verification record on the date above. The verification
counts of §6.4 come from that record, for a build not yet published when this paper was written,
and should be checked against the implementation repository's current documents.

## Abstract

Self-custody of bitcoin has two failure modes that key protection alone does not address: theft
of the signing key, and coercion of the person who holds it. Plain multisignature schemes move
the problem without removing it, since whoever can gather the threshold of keys bypasses any
policy, and consensus-level vault constructions require soft forks that have not activated.

Protocol v2 specifies a **soft vault** that runs on Bitcoin as it is today. Coins sit in a fixed
P2WSH Miniscript descriptor with two branches: a Normal path that needs the Operator's user key
plus `t` of `n = 2t − 1` signatures from policy-enforcing vault nodes, and a Recovery path that
needs two of three recovery keys after a per-coin relative timelock (180 days by default).
Every Normal-path spend is checked independently by each node against a sealed allowlist and a
fee cap; a Hot spend is also charged, fee included, against a sealed Hot budget and then held
off-chain for a Hold during which it can be stopped. Each Spend carries a second, user-signed
transaction, the **Escape**, that sweeps the same coins to an independent escape wallet. A second
PIN, the Duress PIN, makes the nodes arm that Escape, freeze Hot completion and enter a terminal
Lockdown at a deadline `T`. Within the scope `SEC-10` sets, a Duress run stays indistinguishable
from a Normal one until then: in the formal model the semantic observations are proved equal
before the cutoff (Tier 1), while bytes and timing are engineered and measured (Tier 2). Both
tiers hold only against an adversary that runs no node, holds no copy of either PIN digest and no
record of either PIN, and only if no node ran a compromised release while the current PINs were
in use (§5.4).

Each node is a single **guardian** process that draws its 256-bit key and holds its two Argon2id
PIN slots in locked memory only; nothing it needs to sign is ever written down, so a stopped
guardian is a dead node. Between hosts, nodes talk over mutual TLS 1.3 whose certificates are
bound to keys sealed in the vault manifest, with no certificate authority.

The rules are written once as an executable Lean 4 step function. Six system laws are proved
about it, each over every run of the formal model's federation or every reachable node state:
equality of observations under the two PINs before the cutoff (Tier 1 silence), the freeze and
Lockdown latches, threshold safety, the Escape destination, the Hot admission bound and witness
before authority. On the evidence side, one implementation runs a port of that step function
inside its node; its gate replays 751 theorems through the Lean kernel with no axioms beyond
Lean's three standard ones and catches 238 planted faults. This repository's own gate catches 62
planted faults in the specification's formal layer and runs 19 vector checks that recompute every
published digest from its preimage. Measured on regtest, Normal and Duress runs gave equal byte
lengths on every measured surface in each series of 31 or 32 interleaved pairs, and no latency
test fell below the pre-registered threshold `p < 0.001`; eleven multi-host drills on five KVM
guests passed, and a 24-hour soak recorded 25 healthy checkpoints out of 25. None of this is
mainnet evidence, and the paper states each result's premises and limits beside it.

## 1. The problem and the design space

### 1.1 What breaks

| Approach | Key theft | Coercion of the holder | Insider collusion | Needs a consensus change |
|---|---|---|---|---|
| Single key, software or hardware | Total loss | Total loss: the holder can be made to sign | Not applicable | No |
| Hardware wallet alone | Raises the cost of extracting the key | No defence: the device signs what its holder approves | Not applicable | No |
| Plain `k`-of-`n` multisig held by one person | Resists fewer than `k` stolen keys | No defence: the coerced holder produces `k` signatures | Any `k` holders move everything | No |
| Custodial policy co-signer (2-of-3: user, user backup, service) | The service checks policy | The user's two keys bypass the service; a coerced user can be made to use them | One service compromise, or the service's own staff | No |
| Consensus-enforced vaults (the covenant family, for example BIP 119 or BIP 345) | Enforced by script | Depends on the construction; most offer an unvault delay and a recovery path | Not applicable | **Yes**, a soft fork that has not activated |
| This design, a soft vault | Normal path needs the user key **and** `t` policy-checked nodes | Duress PIN arms a silent sweep and a terminal Lockdown, within the scope of `SEC-10` | `t` nodes plus the user key is theft by construction (`SEC-32`) | No |

The last row's third cell is the price of running on today's consensus rules. `SEC-32` says "`t`
compromised nodes plus the user key is unrecoverable", and the glossary's *soft vault* names that
boundary rather than hiding it. Everything else in the design is an attempt to make the remaining
cells as small, as stated and as checkable as possible.

### 1.2 Where policy lives

A policy co-signer enforces rules from one place and can be bypassed by the keys outside it.
Here, the descriptor itself puts every Normal-path spend behind the federation: there is no
signature path that skips the policy checks, and the only other path is the timelocked Recovery
branch, whose keys are held offline and whose use every node watches for (`WTC-17`). Coercion is
handled by making the coerced action and the normal action look alike, not by refusing.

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
- **One formal layer.** The rules are executable Lean definitions; the Markdown renders them
  (`ADR-0023`, `ADR-0030`).

## 2. System overview

```mermaid
flowchart LR
    OP[Operator] --> CO[Coordinator<br/>composes, relays, pulls alerts]
    UK[User key<br/>hardware in production] --- CO
    CO -->|POST /sign over TLS 1.3| N0[Guardian 0]
    CO --> N1[Guardian 1]
    CO --> N2[Guardian 2]
    CO --> N3[Guardian 3]
    CO --> N4[Guardian 4]
    N0 <-->|mutual TLS 1.3<br/>padded Carriers and partials| N1
    N1 <--> N2
    N2 <--> N3
    N3 <--> N4
    N4 <--> N0
    N0 --> BC0[(Bitcoin Core)]
    N4 --> BC4[(Bitcoin Core)]
    N0 -.->|CPFP Escape parent,<br/>after the concealment horizon| EW[Escape wallet custodian<br/>escape-wallet serve]
    RK[Recovery keyset<br/>2 of 3, offline] -.->|after the relative timelock| CH[(Bitcoin)]
    BC0 --> CH
    BC4 --> CH
```

| Role | Holds | Trust |
|---|---|---|
| Operator | The user key, both PINs, the read credential | The person the vault protects |
| Coordinator | The coordinator auth key; operates the user key; composes and relays | Trusted until the wrench, untrusted after (`DOM-2`, `DOM-3`) |
| Vault node (guardian) | One federation signing key and its channel key, two PIN slots, all in memory (`MAN-15`) | Fewer than `t` may be compromised |
| Escape wallet | Keys generated independently of every other role (`DOM-11`) | Its custody is the whole defence of the duress path (`SEC-54`, row 10) |
| Recovery keyset | Two of three recovery keys, held offline | Can take every matured coin (`SEC-54`, row 14) |
| Bitcoin Core backend | Chain view for each node (`10-watchtower-and-chain.md`) | Inputs to policy; a hostile backend is a denial vector, not a signing authority |

## 3. The on-chain contract and the spend lifecycle

### 3.1 The descriptor

`CHN-1` fixes the spending policy as one template, written with no whitespace and never compiled
at runtime:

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
  applies the test at every point a lock is read is `CHN-4`'s requirement, not a theorem.
- **`or_i`** places an explicit branch selector in the witness, which the watchtower reads to
  tell a Recovery spend from a Normal one (`WTC-19`).

The lock is each coin's own and counts from that coin's confirmation; Lockdown does not restart
it. A Refresh is how a live vault keeps its coins young (§3.3).

### 3.2 Transaction classes and operations

Each node derives a spend's class from the spend's own outputs, never from a label the
coordinator supplies (`CHN-30`). Vault change is excluded from the decision; the remaining
outputs make the transaction escape-class, hot-class or, when there are none, refresh-class.
`S25.Policy.classify` is the executable rule. Five operations use these classes:

| Operation | What it is | PIN | Held? | Owners |
|---|---|---|---|---|
| **Hot spend** | A Spend paying hot-allowlist destinations, carried with its mandatory Escape | Normal | Yes, `hold_secs` on the node's monotonic HotClock | `POL-11`, `POL-16`, `SPN-30`, `SPN-38` |
| **Escape** | The second transaction of every Spend: the same coins swept to the escape wallet, one per Spend at one signed fee | Rides with the Spend | Fires only for an armed node, at `T` | `CHN-14`, `DUR-10`, `DUR-37`, `DUR-38` |
| **Refresh** | A Normal-path self-spend with no destination outputs that resets the recovery timelock of the coins it spends | None | No; subordinate to pending spends | `SPN-43`–`SPN-49` |
| **Second-PIN freeze** | A Spend submitted under the Duress PIN to stop an unauthorized pending Hot spend; terminal | Duress | Arms, then Lockdown at `T` | `OPS-74`, `OPR-90` |
| **Recovery** | Two recovery keys after the lock; no user or node signature | None | The timelock itself | `CHN-10`, `OPS-26` |

**The Hot budget.** `POL-11` defines the charge as `hot_charge = hot_outflow + fee` and refuses a
member whose charge exceeds `hot_max_per_tx`; the fee counts because `POL-12` lets a spend pay up
to a tenth of its inputs to miners, a destination no allowlist sees. `POL-16` meters every
accepted Hot spend against `hot_max_per_window` over a rolling window on each node's HotClock. The
resulting federation-wide statement is an **admission** bound, not a loss bound: `POL-20` says
"The Hot budget provides an **acceptance-time admission bound**, not a rolling completion-loss
bound." For the production shape with no compromised node its coefficient is `(2 − 1/t)` windows'
worth of charge (`S25.hotCoefficientC0`), and `S25.law5` carries the general form over every run
of the formal model under the cohort and ledger premises stated there. The bound counts local
charges, a node that dies loses its ledger, and it says nothing about what completes or is lost in
a given window.

**The Escape's fee.** Protocol v2 removed v1's fee ladder (`ADR-0030`, decision 1): a Spend carries
exactly one Escape at one fee. `DUR-37` makes the composer choose a delivery form. A *standalone*
Escape pays enough to enter a node's mempool on its own and the federation broadcasts it. A *CPFP*
Escape pays less than that but at least the sealed floor, and leaves the federation only through
`ExportEscapeParent` (`DUR-38`): the exact finalized parent is handed to an authenticated,
authorized escape-operator session strictly after `T + delivery_horizon_secs` and no later than
`T + combine_slack_secs`, which is `(T + 60, T + 180]` at the defaults (`ADR-0031`, decision 4).
The escape wallet's custodian runs `escape-wallet serve` (`OPR-91`), checks the parent, builds one
child that pays for both, refuses the package when lifting it to the configured package feerate
would need a child fee above `--max-child-fee`, and submits parent and child in one
`submitpackage` call (`OPR-86`). Nothing here guarantees that the pair relays or confirms.

**Dust.** `CHN-19` holds every output of a composed transaction at or above Bitcoin Core's default
dust threshold for that output's own script type, equality passing, and forbids absorbing value
into the fee to make a shape fit. At Bitcoin Core's defaults that is 294 sat for P2WPKH, 330 for
P2WSH and P2TR, 540 for P2SH and 546 for P2PKH.

### 3.3 Refusal order

The order in which a node refuses matters, because a refusal is an observation and a theft
attempt should be named as one. `SPN-26` orders verification of a Spend: the user signature on
every input first, then the prevout comparison, then policy evaluation, and only then the
transaction's shape (version, `nLockTime`, `CHN-19`'s dust floor and the `CHN-34` size ceiling of
100 000 vB), classification and the velocity reservation. Inside policy evaluation `POL-6` fixes
the order consistency, input ownership, destinations, fee cap, per-transaction Hot cap, so that
`DEST_NOT_ALLOWED` outranks `FEE_EXCEEDS_CAP`, which outranks `HOT_BUDGET_EXCEEDED`. An output that
derives from nothing is refused by the destination check before any class is computed
(`ADR-0033`, decision 9). A Refresh has its own handler (`SPN-43`) and never stages a Carrier.

### 3.4 The life of a Spend

```mermaid
sequenceDiagram
    participant C as Coordinator
    participant A as Guardian A (origin)
    participant P as Guardians B..E
    participant B as Bitcoin
    C->>A: POST /sign: Spend + Escape, PIN, nonce, coordinator signature
    Note over A: decode, authenticate, nonce, freshness<br/>evaluate BOTH PIN slots (constant work)<br/>verify, policy, shape, class, Hot reservation<br/>sign both partials, withhold them<br/>record a same-shaped arm intent
    A-->>C: Accepted (same bytes under either PIN)
    A->>P: relay the padded Carrier
    P->>P: each guardian rules independently and relays to every peer
    Note over A,P: a guardian holding t distinct holders runs ONE holder decision<br/>Normal: open the pair's release gate<br/>Duress: arm, freeze Hot release, select the Escape, compute T
    Note over A,P: Normal: the Hold matures on each HotClock, partials released
    P->>A: partial signatures
    A->>B: the first guardian with t partials combines and broadcasts
    Note over A,P: Duress: no Hot partial leaves an armed guardian.<br/>At T: Lockdown latches and the Escape is released,<br/>broadcast if standalone, exported if CPFP
```

Every Spend is signed at ingress and withheld. The **release gate** (`DUR-8`) is the only way a
partial leaves a node, and a Hot partial is released only when the node is not armed, under the
same lock that sets the freeze. The coordinator's view of the Hold is `/pending` on every node
(`API-21`), which is how the Operator notices a spend they did not authorize.

### 3.5 What a node reads from the chain

Each node keeps its own view of the vault's unspent outputs, served in a fixed order of
preference (`WTC-6`): a node-owned **watch-only descriptor wallet** read with one unspent listing
and a since-block reconciliation, accepted only if the tip did not move during the read; else a
bounded delta walk of at most 32 blocks from a cached anchor that is still active; else a cold
full UTXO-set scan of the vault script (in Bitcoin Core, `scantxoutset`), published to the cache
before the slower wallet build. A cache whose anchor is not the current tip is refused at fire time
(`WTC-5`). `WTC-6` also covers an immature coinbase that pays the vault script on every path,
because the Escape's coverage check counts it. A wallet import treats the chain as settled ten blocks below its scan
anchor, which is a cost setting and not a finality assumption (`ADR-0024`).

## 4. Ceremony, key custody and multi-host transport

### 4.1 A guardian is one process

`MAN-15` says "A node holds no signing key at rest." Each node runs as a guardian: one
operating-system process from its ceremony to its death, started once in ceremony mode on a folder
of its host's RAM disk (`ADR-0032`).

- **The key is drawn, not derived.** The guardian draws a 256-bit secp256k1 scalar from the
  operating system's random generator into locked memory, redrawing until it is valid, and
  derives its channel key from it in memory (`ADR-0032`, decision 2). No seed, preimage or file
  copy exists.
- **The PINs are read once.** The guardian reads the Normal and the Duress PIN at its ceremony,
  refuses two equal PINs, and hashes each into a PIN slot. `MAN-21` fixes the slot: a fresh
  16-byte salt, Argon2id version `0x13` with three passes, 65 536 KiB and four lanes, a 32-byte
  output that is wiped once a verifier is derived from it, no stored role label, an order drawn
  from the random generator, and locked memory that is never written anywhere.
- **Every request evaluates both slots.** `SPN-16` makes the node evaluate both slots in their
  stored order on every request and select the verdict in constant time, a double match failing
  closed to Duress. A short-circuit would cost the Duress PIN one extra Argon2id run, which is
  measurable (`SEC-23`).
- **Secrets are wiped.** `STO-11` requires the PIN, every buffer that held it, the Argon2id working
  memory, the signing and channel secrets and every request body to be zeroized on drop and kept
  out of every log, trace, dump and disk write, with secret-bearing buffers allocated at their
  final size so no reallocation leaves a copy.
- **One start, then death.** A start checks the sealed manifest, the local settings, the
  guardian's own keys, the backend and a bound listener before it claims its configuration's
  generation once, on the file's inode on the RAM disk. A refused start leaves the guardian alive;
  a claimed one can never be claimed again, and no copy of the configuration can start a second
  guardian with the same keys (`ADR-0032`, decision 5).

There is therefore no paper preimage, no PIN digest in any file, and nothing to destroy after the
ceremony beyond filled-in node configurations copied off a guardian host (`OPS-35`).

### 4.2 The ceremony seals public files only

`MAN-24` runs the ceremony in seven steps and two rounds: public keys first, then endorsements of
the manifest they make.

| Step | Where | Command |
|---|---|---|
| 1 | Each node host | The guardian's ceremony, `--ceremony DIR` |
| 2 | Each key device | Escape, user and recovery keys, each made on the device that holds it |
| 3 | Coordinator | `key new`, the coordinator auth key; only its public key enters the ceremony |
| 4 | Coordinator | `ceremony assemble`, which opens no key |
| 5 | Each node host | The guardian's endorsement, `--endorse DIR FILE` |
| 6 | Coordinator | `ceremony seal`, which opens no key |
| 7 | Each node host | The node template filled in on that host, then the guardian's start, `--start DIR FILE` |

The sealed set is public (`ADR-0033`, decision 7). It includes one node configuration **template**
per guardian, in which every node-local secret, such as the backend credential, the read
credential or the escape-operator credential, holds an explicit placeholder of the form
`REPLACE-ON-THE-GUARDIAN:…` that is filled in only on that guardian's host, in an owner-only file
on its RAM disk. Moving or backing up the sealed set therefore moves no secret, and the backup set
is the sealed set (`OPS-24`). In the implementation, `ceremony seal` builds each invocation's
output in a private staging directory and publishes it atomically without replacing an existing
one; how a retry proves a stale staging directory orphaned is open as `F49`.

The ceremony socket is owner-only on an owner-only RAM-disk folder, refuses peers of another user
id, and is removed when the guardian starts serving, so a serving guardian has no ceremony
interface left (`MAN-43`). A guardian refuses to endorse or start a vault sealed for
`network = "bitcoin"` unless that invocation carries an explicit pilot setting, which is typed
each time and is never read from a file (`MAN-14`).

### 4.3 Transport: manifest-pinned mutual TLS 1.3

`MAN-4` allows two endpoint forms per vault, never mixed: plaintext **loopback**, for one machine
and local testing only, with no transport claim; and **routable**, static `host:port` endpoints
pinned in the manifest and endorsed by each node. Under the routable form:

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
  certificate reaches `/channel`; only the coordinator's reaches `/sign`. A request to a route its
  caller may not use is dropped with no HTTP response at all. Inside an admitted connection the
  envelope's own signature is still checked, so the transport adds a second check of the same
  sealed key and replaces none.
- **Authenticated reads** (`API-27`, `WIR-40`). On a routable listener `/pending`, `/events` and
  `/healthz` answer only the coordinator's bound certificate or a per-node 32-byte read credential
  carried as exactly one `Authorization: Bearer` header and compared over every byte. Everyone
  else gets the same fixed `401` with an empty body, under either PIN, armed, locked down or
  poisoned. The credential authorizes reading and nothing else.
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

`ADR-0012` splits the duress response into two tracks that share nothing but the trigger.

- **The safety track** is keyed on the Duress PIN and on `t` holders of the Carrier. A node that
  arms freezes Hot completion and enters **Lockdown** at `T`. `DUR-7` requires that once armed the
  node enter Lockdown at `T` unconditionally, with no branch, chain view, sweep failure or further
  authorization able to skip it; a one-second deadline driver with no backend I/O compares
  `armed ∧ max(ratchet, effective) ≥ T` and latches. Lockdown refuses all new signing for the
  process lifetime, answering `FRAUD_SUSPECTED`, and revokes no earlier signature.
- **The sweep track** is best effort. From `T` the selected Escape may release if a quorum of
  compatible partials forms and a finalizer passes its fee, coverage and witness checks. It can
  fail; safety never depends on it.

### 5.2 A Normal and a Duress request, step by step

| Step | Normal PIN | Duress PIN | Owner |
|---|---|---|---|
| Ingress | Both PIN slots evaluated, verdict selected in constant time | Identical | `SPN-16`, `SEC-23` |
| Validation and signing | Both transactions validated, both partials signed and withheld, a same-shaped schedule record written | Identical; the PIN flips one internal bit | `DUR-4`, `SPN-3` |
| Response | `Accepted`, or a refusal | The same bytes | `DUR-1` |
| Relay | Carrier padded to a length fixed by its class and its public shape, never by the PIN, and sent to every peer | Identical | `NCH-21`, `NCH-43` |
| Holder decision at `t` holders | Commit; open the pair's release gate | Commit; arm, freeze every Hot candidate, select the Escape, compute `T` | `DUR-5`, `DUR-10`, `DUR-13` |
| Before `T` | The Hot spend matures and is broadcast | No Hot partial leaves an armed node; every surface still reads as Normal | `DUR-8`, `DUR-11` |
| At `T` | Nothing happens | Lockdown latches; the Escape is released, broadcast or exported | `DUR-7`, `DUR-37`, `DUR-38` |

Three details carry most of the weight.

- **Padding.** `NCH-21` pads a relayed request to `S + 912` bytes for a Spend and `S + 528` for a
  Refresh, where `S` is the canonical request's length with the PIN, nonce and coordinator
  signature emptied, so PIN length never shows. `NCH-43` then fixes the outer envelope at
  `511 + 4 × ⌈P / 3⌉` bytes and a partial's envelope at 1 263 bytes, whatever the PIN, nonce and
  signature lengths. `S25.Figures.padsDerived` and `S25.Figures.payloadFits` fix the arithmetic;
  they do not show that an implementation sends those sizes.
- **`T` only moves earlier.** `DUR-13` seeds `T` at the holder decision, caps it by
  `duress_delay_secs`, and pulls it earlier for any Hot spend still in play, so a frozen spend
  never becomes visibly late under one PIN and on time under the other. A later decision on an
  armed node can only lower `T` or set it to the present; `DUR-13` records that this bound is
  arithmetic on the write and that no theorem carries it. Around it, `S25.ratchetMonotone`
  proves that no step lowers the time ratchet or a high-water mark, and `S25.dueStaysDue` and
  `S25.dueTickLocks` that a Lockdown once due stays due and the next deadline tick latches it,
  for an armed node whose ratchet has reached its deadline.
- **Arming is off the response path.** The holder decision runs on peer receipt, once `t`
  holders are counted, with identical store work whether or not it arms (`DUR-5`). A refused
  request that `SPN-5` marks as staging, such as an exhausted Hot budget, still arms; a Refresh
  never stages.

### 5.3 The release gate, not the holder count, is the safety argument

With `n = 2t − 1`, a set of `t` holders can contain a single honest node, so counting receipts
proves nothing about who froze. What holds is the coupling in `DUR-8`: no partial leaves before
its candidate's authorized fire event, every check that can block arming also blocks signing, and
an armed node releases no new Hot partial. Whether a coerced transaction can still reach a quorum
depends on its whole release history.

- `S25.law3` proves that a transaction paying outside the vault and the escape wallet never
  collects `t` distinct counted signers on every input, and is never handed off, when no honest
  node opened it by a Normal-PIN holder decision, given a positive threshold, at least one input,
  one shared signing-message function that is injective on transactions, and fewer than `t`
  extracted keys in the run.
- `S25.duressFreezeBlocksQuorum` proves, over a composed run `pre ++ post`, that every list of
  distinct counted signers for one input and signing message stays below threshold, given: a
  blocking list of members with distinct signing keys whose node states are armed at the end of
  `pre`; those keys unextracted in `pre ++ post` and their authority for that input and message
  unexposed in `pre`; the blocking list's size plus the threshold exceeding the membership; one
  signing-message function in every local configuration, with equal messages at the same input
  index implying equal transactions; and a destination outside the vault and the escape wallet.
  `S25.holderQuorumBlocks` derives the size premise for a valid policy and a blocking list of
  length `t`. `S25.duressFreezeBlocksHandoff` excludes the handoff of that transaction under two
  further premises: all federation members have distinct signing keys, and at every prefix of
  `pre ++ post` each resident partial's signer is counted for its message and input index, which
  is the model's unforgeability premise.
- A partial an honest node released before it armed is never revoked. No theorem derives the
  blocking cohort from an Operator's submission, or guarantees that the Carrier reaches the
  cohort before the target can release (`OPS-74`).

### 5.4 The scope of SILENCE

`SEC-10` says "The scope of SILENCE MUST be stated wherever it is claimed". This section states it
in the theorem's words.

**Tier 1, proved.** `S25.law1` takes two federations whose nodes are pairwise related by
`S25.ordinaryPinTwin`: the same policy, member, limits and cryptographic functions, with the
Normal and Duress verdicts of every PIN swapped and an invalid PIN invalid in both. Run on the
same action list, with the same clock, chain, transport and fault inputs, they give equal
observations while neither run's `crossedCutoff` is set. `S25.law1Adaptive` extends this to an
observer that picks each next action from what it has seen, for any number of steps. A run sets
`crossedCutoff` at the first step whose acting node, entering or leaving it, is armed with its
time at or past `T`, and nothing is claimed after it. The observations are semantic: response code, detail and body
fields, `/pending`, the `/healthz` fields, `/events` alert kinds, message kinds, destinations and
lengths, and the order of effects.

**Tier 2, engineered and measured.** Bytes on the wire, time, memory, allocation and lock counts
are outside every theorem. The implementation's duty for them is `DUR-1`'s in full; the evidence
is wiping (`STO-11`), constant-work PIN evaluation (`SEC-23`), fixed padding (`NCH-21`) and the
paired measurement of `F22` (§7.1). `SEC-47` records that end-to-end timing has no hard gate.

**Premises of both tiers.** Neither tier applies unless the following hold, and no theorem
establishes any of them:

- the **release-history premise**: no node has run a compromised release while the current PINs
  were in use;
- the **digest premise**: the adversary holds no copy of either PIN digest, and neither PIN is
  enrolled in another vault in either role;
- the adversary holds no record of either PIN from any source (`DUR-1`);
- the adversary holds the coordinator and the physical scene but runs no node.

**Outside the claim, by construction.**

| Not covered | Why |
|---|---|
| After the cutoff | At `T` an armed node latches Lockdown, answers `FRAUD_SUSPECTED` and releases the Escape. Post-horizon on-chain settlement is visible by design |
| A compromised node or guardian host | A node sees the PIN in plaintext; a copy read out of a running guardian's memory can come with both PIN digests (`SEC-10`, `SEC-28`) |
| A coordinator compromised before the wrench | It reads and substitutes the Normal PIN, so the Escape never arms (`SEC-42`). This is conditional theft up to the Hot budget, not a silence failure the design can close |
| Traffic analysis beyond the padding | Under TLS an observer still sees who dials whom, when, and the size of each connection. Padding fixes each Carrier's size from its class and public shape so that no PIN changes it; it does not hide that a Spend happened, or a Spend from a Refresh, and two requests of different shapes differ in size |
| Power, electromagnetic and acoustic channels | Not measured |
| Peer-delivery report fields | `peers` on `/healthz` is outside the model's observation; `OPS-75` requires it to be PIN-independent and it is checked empirically, not proved |

### 5.5 Liveness is not claimed

Lockdown is unconditional in its decision, not in its latency. `F13` records that the delay
before Lockdown at `T` has no finite bound. An adversary who controls delivery per link between
hosts can arm a proper subset of honest nodes while the rest keep signing; `DUR-35` accepts this
on real links, `ADR-0031` rejected an agreement round because its liveness would belong to the
same party that partitions delivery, and `OPS-75` makes a failing link visible to the Operator
instead. Every theorem in §6 is a safety statement. None says that a Carrier arrives, that a
quorum forms, or that a transaction relays or confirms.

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
its declaration, so the prose cannot drift from the rule the theorem proves. The action list, the
clock samples, the chain views and the delivery order are inputs; a law quantifies over them, so
it assumes nothing about who chose them beyond its stated premises.

### 6.2 The six laws

`docs/research/proof-boundaries.md` is the record. In summary:

| Law | Theorem | What it proves, under its premises | Status |
|---|---|---|---|
| 1. Silence | `S25.law1`, `S25.law1Adaptive` | Equal semantic observations under swapped PINs before the cutoff (§5.4) | Carried over every federation run |
| 2. Freeze and Lockdown | `S25.law2` | Lockdown, poison and the arm never reset; an armed node authorizes no Hot transaction; a poisoned node emits no effect | Carried from a reachable state |
| 3. Threshold safety | `S25.law3` | No quorum and no handoff for a spend no honest node opened under the Normal PIN (§5.3) | Carried over every federation run |
| 4. Escape destination | `S25.law4` | Every Escape handoff is escape-class, eligible, covered and carries exactly `t` verifying witnesses per input from distinct signers | Carried at each handoff of a reachable run |
| 5. Hot admission bound | `S25.law5`, `S25.law5HotCharge`, `S25.federationSpendBound` | For distinct member nodes and distinct commitments each charged at `q` or more of them inside their trailing windows, `q` times the total charge is at most the number of those nodes times `hot_max_per_window` | Carried over every federation run |
| 6. Witness before authority | `S25.law6` | A node authorizes or hands off only a transaction it accepted earlier with a verifying user signature on every input, and keeps those signatures | Carried |

Supporting theorems feed these laws: the freeze theorems of §5.3, the deadline theorems of §5.2,
`S25.peerCannotCloseEscapeWindow`, that over one peer step an armed node keeps its
duress-selected Escape while the step's clocks are inside the window, and
`S25.lockdownEscapePaysSealed`, that a handoff from a locked-down node is an escape-class, covered,
quorate Escape, `S25.holdNeverShortened` for the Hold, and `S25.exportedInWindow` and `S25.exportLive` for
the CPFP export interval and session binding. `S25.recoverySequenceMatchesLock` proves that a
Recovery transaction the model composes is version 2 and carries the canonical lock in every
input's sequence; it feeds no law, because Recovery is outside the federation.

### 6.3 What makes the green mean something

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

The Lean implementation compiles a **port** of `S25Core` into its node: the same step function,
with this repository's requirement tags removed and several of the named figures that this
repository emits for its copies gate written as literals. The node holds one core
state per process and steps it through thin adapters for HTTP, the channel, the clocks and
Bitcoin Core, and that implementation proves, in a module of its own, that the adapters agree
with the port's steps and projections. As its verification record of the date above states, its
gate inspects 751 theorems across the port, its proofs, its exhibits and that agreement module for
any axiom beyond Lean's three standard ones, `sorry` or `admit`; replays them with
`leanchecker --fresh`; catches 63 planted faults in the port and 238 planted faults across all of
its control groups; and runs five live suites in sequence: a single-backend journey, a
five-backend federation, a multi-host federation over TLS 1.3, a drill of the operator guide and
the `F22` measurement.

Two gaps follow, and this paper does not paper over them. **First**, no tool in either repository
mechanically checks that the port stays equivalent to this repository's layer; the agreement
theorem ties the node to the port, not to the specification. **Second**, the agreement stops at
the adapters: decoding, cryptography, TLS, the operating system and the native libraries are
trusted, as §6.5 lists.

### 6.5 Proved and unproved

| Proved today, in the formal model, under the stated premises | Not proved |
|---|---|
| Tier 1 silence over every federation run and every adaptive observer, until the cutoff (`S25.law1`, `S25.law1Adaptive`) | Tier 2 silence: bytes on the wire, timing, memory, allocation and lock counts. Measured only (§7.1) |
| Threshold safety over every federation run, any delivery order, any chain views, fewer than `t` extracted keys (`S25.law3`) | Progress and liveness: that a Carrier arrives, a quorum forms, a deadline tick is served, or a transaction relays or confirms (`F13`) |
| The duress freeze over composed runs `pre ++ post` (`S25.duressFreezeBlocksQuorum`, `S25.duressFreezeBlocksHandoff`) | That an Operator's freeze submission produces the blocking cohort in time (`OPS-74`, `DUR-8`) |
| Lockdown, poison and arm latches are monotone; an armed node emits no Hot authority (`S25.law2`, `S25.dueTickLocks`; `S25.tickLocks` holds by definition of the tick) | A wall clock rolled back before the ratchet or a tick reached the deadline (`ADR-0026`'s clock-fault family) |
| Every Escape handoff is escape-class, eligible, covered and quorate (`S25.law4`); the CPFP export lies in its interval and names a bound session (`S25.exportedInWindow`) | That the escape operator is reachable inside the interval, or what it does with the parent (`DUR-38`) |
| The fee-inclusive Hot admission bound and its `(2 − 1/t)` coefficient (`S25.law5`, `S25.hotCoefficientC0`) | Any bound on funds completing or lost in a rolling window (`POL-20` forbids presenting the admission bound as one) |
| Witness before authority (`S25.law6`) | Cryptography: signature unforgeability, hashes and PIN verdicts are supplied functions (`ADR-0025`) |
| The recovery lock's canonical form and the composed Recovery transaction's sequence (`S25.Figures.canonicalLockIff`, `S25.recoverySequenceMatchesLock`) | That a Recovery spend is valid after its lock and invalid before it, which is script execution |
| The padded sizes as arithmetic (`S25.Figures.padsDerived`, `S25.Figures.payloadFits`) | That an implementation sends those sizes |
| The receiving side of transport admission over a link taken as given (`S25.channelAdmissionBound`, `S25.linkRefusedInert`); these feed no law | The TLS handshake, certificate binding, the sending side, wire confidentiality, and transport identity over a federation run: `S25.Federation.run` delivers every message on loopback (open as `bps-q2jk`) |
| | Bitcoin consensus, script execution, relay policy and mempools; the byte-level BIP143 P2WSH sighash, which the model abstracts as one signing-message function assumed injective on transactions |
| | JSON, PSBT and descriptor decoding; the model starts from decoded requests |
| | The native trust boundary of an implementation: the Lean compiler and runtime, libsecp256k1, OpenSSL, the C shim, glibc and the kernel, and process isolation on the host |
| | Equivalence between this repository's layer and an implementation's port (§6.4) |

The table is a summary. The premises beside each claim are in
`docs/research/proof-boundaries.md`, in the owning requirement, and in the theorem's own
signature, and those take precedence.

## 7. Empirical evaluation

All results in this section come from the Lean implementation's records and were produced on
regtest. They are evidence about the profiles and builds measured, not about the protocol in
general, and not about mainnet.

### 7.1 Paired Normal and Duress measurement (`F22`)

`F22` asks whether anything outside a node can tell the Normal PIN from the Duress PIN before
`T` on the surfaces Tier 1 leaves out: exact byte lengths and latency.

**Method.** Each run takes 30 interleaved pairs at test Argon2id cost plus two pairs at production
cost (the PIN digests and the Carrier stretch at 3 passes, 65 536 KiB and 4 lanes). Even pairs run Normal first and odd pairs Duress first. Each arm gets a
fresh sealed 3-of-5 vault, five fresh nodes and its own funded coin, then makes one accepted Spend,
five Refreshes refused as subordinated, one over-budget Spend refused `HOT_BUDGET_EXCEEDED`
(staged under Duress), and three rounds of the three read routes, all before `T`. Requests are
regenerated until every signature is 70 DER bytes, and both PINs have equal length. The byte
assertion is exact over every exchange. Three tests compare each surface's per-arm medians:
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
Carrier 3 265 and 904; the two request sizes differ by 1 620 bytes, the same difference as between
the padded plaintext envelopes, so the padding law holds through TLS. In the five-VM drill of
§7.2, four further Normal and Duress pairs on separate guests had equal serialized lengths and
equal guardian-to-guardian bytes per link, with Mann-Whitney p 1.000, Kolmogorov-Smirnov p 0.534
and permutation p 0.631, and no PIN in any capture.

**Controls.** Three Duress-only defects were planted in a scratch build and every one failed the
measurement: one extra byte in an armed node's `/sign` reply (31 divergences, one per pair); a
15 ms sleep after every Duress verdict on every node (every p-value at most `10⁻⁴`); and a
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
coordinator, the escape wallet and the recovery keys on the same host, all on regtest. Every
drill but drill 7, which reused drill 1's vault, sealed fresh vaults with five guardians that each
drew their keys and PIN slots in memory on their own guest. Eleven drills, 39 recorded steps, no failed step:

| Drill | What was exercised | Outcome |
|---|---|---|
| 1 | Ceremony, startup over TLS 1.3, a Hot spend silent through its Hold then mined, a PIN-less Refresh, a node killed in Hold with four survivors releasing on schedule | ok |
| 2 | A Duress spend answered as Normal; all five guardians locked down; the standalone Escape mined and the Hot never left | ok, Lockdown alerts raised |
| 3 | A below-floor Escape exported over TLS 1.3 to `escape-wallet serve` about 10 s after `T`, inside its export window, its child paying for both | ok |
| 4 | 200 ms ± 50 ms delay and 2 % loss on one link, then on all five: Hot released after its Hold; a Duress spend locked all five down | ok |
| 5 | Two nodes partitioned from the rest while a Hot spend was in Hold and a Duress spend arrived: no Hot broadcast across the 120 s window; the connected guardians locked down; the Escape went out | ok |
| 6 | One node's Bitcoin Core killed before `T`: that node latched Lockdown without it; the other four completed the Escape | ok |
| 7 | One, two and three guardians lost in turn; the watch alerts escalate; Recovery refused before its 2 048 s test lock, then confirmed with no guardian alive | ok, alerts raised |
| 8 | A commitment the coordinator's journal did not hold appeared on `/pending`; the watch alerted at once, inside its Hold; the second-PIN freeze locked all five down; the Escape was mined | ok, alert raised |
| 9 | A killed guardian's configuration refused to a new guardian on the same inode; a guest reboot left an empty RAM disk and a dead node | refused and demonstrated as designed |
| 10 | One guardian's clock stepped 900 s ahead: freshness refusals alerted, the Hot did not leave early, a Duress spend still locked down four of the five guardians | ok, alert raised |
| 11 | Paired Normal and Duress wire measurement across the five guests (§7.1) | ok |

A closing scan found none of the run's 620 scalars, PINs and credentials in any of the 678 files
the desk held.

### 7.3 A 24-hour Survivor soak

A Survivor vault, the one that exercises only non-destructive paths, ran on the same five guests
from its seal for 24 hours and 4 minutes. It recorded 25 hourly checkpoints with none failed, five
Hot spends each silent through its Hold and then mined, three Refreshes mined, no alert at any
checkpoint, every guardian serving and every backend at one tip, and a clean retirement plan for
274 950 000 sat at the stop. A first attempt had passed nine checkpoints over eight hours when the
physical host rebooted; its guardians died with their guests' RAM disks, as `ADR-0007` intends, and
the 24-hour run above is a fresh vault sealed after that.

### 7.4 What the empirical work does not show

- **One physical machine.** The namespace runs share one kernel and bridge; the drills share one
  hypervisor. There was no WAN latency, separate hardware, address translation or name server.
- **Regtest only.** No signet run is reported here and no mainnet value has been held.
- **Build drift.** The five-VM drills and the soak ran on 2026-12-19 and 2026-12-20 against an
  earlier build. The later build was exercised by the five namespace-based live suites, not by a
  repeat of the VM runs.
- **Scope of the scans.** The wire and file scans search for byte strings the harness knows; a
  clean scan is not a proof that a ciphertext or a file reveals nothing.
- **Any harness is blind to what it does not construct** (`DEF-15`).

## 8. Threat model, trust boundaries and status

### 8.1 Adversaries

`SEC-54` assigns one of five outcomes to every combination of what an attacker holds and what the
Operator still holds: Nothing, Bounded (Hot spends inside the allowlist and budget), Denial (coins
reach the escape wallet or Recovery, later than wanted), Theft and Loss. A selection:

| Adversary | Holds | Outcome | Rests on |
|---|---|---|---|
| Thief of the user key | `U` | Nothing: no valid request without a PIN | `SEC-54` row 1, under `SEC-10`'s digest premise |
| Thief of the user key and Normal PIN | `U` `P` | Bounded; the Operator's stop is the terminal second-PIN freeze during the Hold, under `OPS-74`'s quorum condition and limits; that the blocking cohort forms is an argument, not a theorem | Row 2; `S25.law5`; `OPS-74`; `DUR-8` |
| Coercer at the wrench, coordinator honest until then | The user, `U` `P` `D` `C` | Denial: equal observations before the cutoff, no new Hot authority from an armed node, an Escape that pays the Operator's escape wallet if it confirms | Row 9; `S25.law1`, `S25.law2`, `S25.law4`, under §5.4's premises |
| Coercer who also reaches the escape wallet's keys | The above plus `E` | **Theft** when the sweep fires; duress buys nothing | Row 10; escape custody (`OPS-60`) is the whole defence |
| Compromised operator desk or coordinator before the wrench | `C`, reads `P`, holds `U` while it is software | Bounded theft: duress is nullified by PIN substitution | Row 8; `SEC-42` |
| Fewer than `t` colluding or compromised nodes | `n<t` node keys | Nothing beyond Bounded; no quorum for a spend no honest node opened; silence not claimed against them | Row 11; `S25.law3` |
| A quorum of nodes without the user key | `N` | Nothing | Row 12 |
| A quorum of nodes and the user key | `N` `U` | Out of scope: the threshold is the boundary | Row 13; `SEC-32` |
| Two recovery keys | `R` | Theft of every coin whose timelock has matured | Row 14 |
| Network observer between hosts | Traffic, no keys | Sees endpoints, timing and connection sizes; can drop, delay and partition delivery (§5.5). Given TLS 1.3's confidentiality and peer authentication, which no theorem establishes over the wire, it cannot read or forge channel traffic | `NCH-44`, `DUR-35` |
| Miners, mempool, fee market | Relay and ordering | Denial: delay, then Recovery | Row 15 |
| Hostile or lagging Bitcoin backend | One node's chain view | That node may refuse, alert falsely or decline an Escape. It cannot create a spend: a node authorizes only a transaction it accepted with a verifying user signature on every input | `OVR-9`, `WTC-5`, `S25.law6` |

Two cells deserve emphasis. A coordinator compromised before the wrench, including a wrench that
begins mid-spend while the Normal PIN is in RAM, defeats duress, and `SEC-42` records that nothing
addresses the mid-spend case. And the escape wallet is the duress path's single point of custody:
if the coercer can reach it, the sweep is a theft.

### 8.2 Known open items

From the specification set, at the date above:

- **Design findings**, a selection; `16-open-findings.md` lists them all, with the owner decisions
  still pending: a freshness high-water that can blackhole a peer (`F3`), no finite bound on the
  delay before Lockdown (`F13`), no external human review (`F18`), the coercion procedure's
  unreviewed human side (`F21`), no hard timing gate (`F22`), an immature coinbase that can hold
  off a Spend for 99 blocks (`F69`), and the owner decision on a non-terminal route that moves a
  whole vault (`F71`).
- **Tracked specification work**: the `descriptor-backup.json` member name, which the text and the
  implementation's operator kit spell differently (`bps-ybzt`); carrying transport identity over
  a federation run (`bps-q2jk`); checking the CPFP parent against Bitcoin Core's package rules
  (`bps-djpq`); and a fixed criterion for choosing the standalone or the CPFP Escape (`bps-ta43`).

The implementation records its own partial conformance in its own tracker, as `OVR-17` requires.
At the date above that record included the `WTC-6` bounded delta walk and the full `WTC-9` repair
latch (its walletless release path still uses a cold scan), a filesystem-specific namespace
override with no live fixture, unimplemented alert classes of `OPR-87`, and a signed group that a
late write failure can leave partially rewritten.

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

**Decisions:** every ADR from `ADR-0001` to `ADR-0033` is in [`docs/adr/`](../adr/), indexed in the
README. The ones this paper leans on most:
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
