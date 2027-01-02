# 13 — Operations and rollout

What an Operator does with a sealed vault, what the runbook tells them in an incident, the
ten-stage ladder from five daemons on one machine to a public alpha, what an upgrade or a
rotation costs, who holds which key, and the dependency policy. Requirements here are on the
Operator and on the operator program; node behaviour is cited, never restated.

## The one thing to know first

**OPS-1** Once a vault is sealed, nothing an Operator can do reconfigures it. There is no
reset, no upgrade in place and no key rotation. Recovery is the only exit after Lockdown for
coins no other permitted Normal-path spend can still move (`SEC-54`).
Every remedy below is one of: wait, refresh, freeze the vault and let its Escape sweep (`OPS-74`),
recover, or rotate to a successor vault.

## Routine

**OPS-2** The Operator MUST poll every node — not a quorum, never through the coordinator alone —
on `/healthz` for liveness, the Lockdown latch, chain readiness and the used history, on `/pending` to diff
accepted candidates against what they authorized (an id they did not authorize is `OPS-19`), and
on `/events` for watchtower alerts, keeping the returned cursor per node. A node that stops
answering is presumed dead and counted against the federation budget (`OPS-5`). A node that is not
chain-ready (`OPR-52`) is alive, but `API-19` says "Automatic Escape is unavailable from its current cache":
check its Bitcoin Core and the progress it reports. The operator program's `status` command is that
poll (`OPR-52`). These polling and cursor duties end for a predecessor at `OPR-66`'s retirement
boundary: "MUST stop polling the predecessor's nodes"; live-vault duties continue.

**OPS-3** A `RECOVERY_PATH_SPEND` alert means that a node reports recovery keys in use. One node can
invent it, so look first, on the Operator's own chain view, at whether a vault coin was spent by the
Recovery branch. If one was and the Operator did not do it, the keys are stolen: refresh every
remaining coin immediately (`OPR-65`), which restarts its timelock, then rotate (`OPS-30`). The real
defence was refresh discipline; a refreshed coin was never exposed.

**OPS-4** An `UNRECOGNIZED_SPEND` alert means that a node reports a vault coin moved by a spend that
it did not accept. It is that node's word, so confirm it on the Operator's own chain view. With `n −
t` honest nodes legitimately not signing each spend this still fires only for a spend some node
REFUSED or never saw (`WTC-18`); treat it as an incident, not noise.

**OPS-5** At one dead node, plan a rotation; at two, rotate urgently: three alive on 3-of-5 is a
bare quorum with zero margin, and one more loss strands the Normal path. Node death is
permanent for that vault (`STO-1`).

**OPS-6** Refresh every coin before its recovery timelock matures, at a cadence expressed as a
fraction of the vault's own timelock — the operator program nags at 2/3 and 5/6 of it, day 120
and day 150 on the 180-day default (`OPR-63`) — and before a mandatory safety margin on any
funded vault. Maturity is per coin from its confirmation, so it moves with deposits and
refreshes; the operator program reports the earliest maturity across the unspent set
(`OPR-62`), never one vault-level date, and "earliest maturity for coins confirmed now" is the
ceremony's projection for a new deposit (`OPR-78`), not a reading of existing coins. The
operator program computes and enforces it (`OPR-62`); a reviewer named its absence the
likeliest cause of real loss.

## Reading a refusal

**OPS-7** A refusal is a policy outcome with a code and a check (`API-13`, `API-14`). The ones an
Operator will meet: `DEST_NOT_ALLOWED` — the destination is not on the sealed allowlist, and it
never will be; `HOT_BUDGET_EXCEEDED` / `HOT_VELOCITY_EXCEEDED` — the spend exceeds the sealed
cap or the rolling window; `BAD_PIN` — with check `pin_attempt_budget`, the node is locked out
after too many wrong PINs and will answer the same to a correct one until the lockout expires;
`COMMITMENT_EXPIRED` — the request's expiry is outside the node's window, usually a clock
problem; `REFRESH_SUBORDINATED` — a spend is pending; retry after it settles;
`FRAUD_SUSPECTED` — the node is locked down (`OPS-10`). For sizing the Hot budget, `POL-20`
states: "This formula MUST NOT be presented as a bound on funds completing or lost in an
arbitrary rolling window". The cap is not a promised maximum loss over that window.

## The coordinator's lifecycle

**OPS-8** The coordinator host MUST be a dedicated, single-purpose, minimal machine with no
other tenants — not the daily-driver laptop — and the binary on it MUST be reproducibly built
and verified from outside the host (`SEC-42`, `OPS-47`). Its controls are `OPS-54`. It is not a
node host: the two are different machines with different threat models, and the operator
program MUST NOT be installed on a node image (`OPS-50`). The user key MUST be hardware-backed
in production (`SEC-43`).

**OPS-9** Losing the coordinator auth secret with no backup bricks the Normal path (`SEC-36`).
`OPS-24` governs its backup and storage. Losing the coordinator's DATA is not the same event: a coordinator is rebuilt
from the descriptor backup and the auth secret, with no funds at risk.

## Lockdown

**OPS-10** A locked-down federation answers `FRAUD_SUSPECTED` to every spend and refresh and
reports `locked_down: true` on `/healthz`. It cannot be unlocked. Coins no already-signed payment,
in-flight Escape, user-signed refresh, or other permitted Normal-path spend can
still move exit only through Recovery after the timelock (`OPS-26`, `SEC-54`). Verify Lockdown by reading `/healthz` on every
node — NEVER by submitting a spend or a refresh, because on a node that is not locked down a
refresh can release and reset the recovery timelock the procedure depends on.

## Incidents

### The user was coerced

**OPS-11** **Cut power to the coordinator host first**, then reason. The deciding state — whether
the duress Carrier reached `t` nodes — is not chain-visible, and the coordinator in the
attacker's hands is the one machine that can still mint validly signed requests (`DUR-15`). The
power switch is the one action the Operator has after a wrench; it is narrower than it sounds,
because it stops new requests and does not undo any that were delivered.

**OPS-12** Nothing below is safe to run while the Operator may still be captive. The "once safe"
gate is a coercion gate, not an urgency wording, and MUST NOT be replaced by one: the procedure
generates the successor vault's keys and PINs, and a captive Operator running it hands them
over.

**OPS-13** Once safe, read `/healthz` on every node. If all `n` nodes report `locked_down: true`,
new hot partials alone cannot reach a signing quorum: no theorem carries this, and it rests on the
premise that fewer than `t` of the vault's node identities are compromised (`SEC-2`'s A5 is
"`c < t` compromised nodes"), counting each identity once whether it reports `locked_down: true`
falsely, its signing key has been extracted, or a reply can be made in its name; under that
premise, at least `t` latched nodes then hold keys that are not extracted, since `CHN-2` requires
"exactly `n = 2t − 1`". `DUR-7` says "Lockdown blocks NEW signing", so at most `t − 1` keys can
still sign anything new. A node's `locked_down: true` may be a latch forced on a poisoned node,
which "MUST release nothing" (`DUR-9`), rather than one the safety track entered (`DUR-2`), so this
result does not show that the safety track ran. Check on chain which vault coins the Escape spent,
which another transaction spent, and which remain unspent in the vault. `DUR-8` says "a partial an
honest node released before it armed is not revoked". Such a partial can still count toward the
signing quorum for a coerced hot spend. Recovery is the only exit for coins no other permitted
Normal-path spend can still move (`SEC-54`). If fewer than `n` report it, whether the others answer
`locked_down: false` or do not answer, the Carrier may not have reached `t`, a node that does not
report it may not have armed, and a coerced hot spend can still finalize once it is due (`SPN-38`).
`hold_secs` has no positive lower bound, so this branch IS time-critical. Send the second-PIN freeze
again (`OPS-74`) from a clean coordinator (`OPS-14`), so that its Carrier reaches the nodes that have
not armed.

**OPS-14** Do not send anything through the possibly hostile relay, including a migration spend.
A request the attacker's coordinator relays is one it can censor, delay or downgrade
(`SEC-21`). Stand up a fresh coordinator from the descriptor backup and the auth secret on a
clean host first.

**OPS-16** After a successful sweep the coins sit in the escape wallet. That is an
incident destination, not a resting place: fund a successor vault from it at leisure
(`OPS-36`), and do not serialise the successor behind straggler maturity — stragglers left in
the locked vault reach Recovery on their own clock (`OPS-26`) if no other permitted Normal-path
spend can still move them (`SEC-54`), while the swept funds move now.

**OPS-17** A mis-entered duress PIN is a real duress event and finishes the vault (`ADR-0005`).
Enrol the two PINs deliberately distinct.

**OPS-18** *This procedure was rewritten seven consecutive times by automated review, each round
introducing a new defect. It has not been read by a human security reviewer and MUST be, before
it is relied on (`F21`, `SEC-40`).*

### An unauthorized spend is pending

**OPS-19** A commitment id on `/pending` that the Operator did not authorize means the user key
and the normal PIN are in someone else's hands (A3), or the coordinator auth key too (A7). Before
it is due (`SPN-38`), freeze it (`OPS-74`); the Hold exists to give this window. The freeze ends the
vault, so first check the id against the authorization record (`OPR-54`). Without the freeze the
spend completes under its own gates, and the thief keeps every later spend the Hot budget admits
(`POL-20`). Track earlier spends and defenses under their applicable release and confirmation
conditions. Rotate after a successful sweep. For funds that cannot be swept, `OPS-26` requires
maturity coin by coin, and a successor needs funds actually recovered or swept under `OPS-30`.

**OPS-74** **The second-PIN freeze.** To stop a pending Hot spend they did not authorize, the
Operator submits a SpendRequest under the Duress PIN before that spend is due. The freeze is
terminal: a node it arms enters Lockdown at `T` unconditionally (`DUR-7`), and nothing cancels it.
No request stops a pending spend and leaves the vault open.

The request takes either of two forms:

1. **The exact saved pair.** The Spend and Escape the Operator already holds signed, with the same
   `expiry`, not yet passed, a fresh coordinator nonce and fresh coordinator authentication. A node
   that accepted the pair answers from its replay log and stages the new request under its own
   verdict on the PIN (`SPN-23`). The operator program keeps no signed pair once a command's
   delivery returns (`OPR-51`) unless `spend submit` was given `--save`; `freeze` (`OPR-90`)
   resubmits that saved pair.
2. **A fresh pair.** Composed and checked now, and signed with the current user key. Its inputs may
   overlap the pending spend's. The operator program's `spend plan` and `spend submit` (`OPR-42`),
   given the Duress PIN, are this form.

**Quorum condition.** A node freezes all new Hot authority at the holder decision that arms it: the
node has staged the request itself and counts `t` distinct holders, itself included, while the
Carrier is still actionable (`NCH-34`). An accepted request stages. So does a refusal that `SPN-5`
marks as staging, an exhausted Hot budget included. A refusal at any other gate freezes nothing
by itself. After gate 12, one whose intent names the pair leaves a duress mark, which can still arm this
node when another request with the same spend commitment reaches its holder decision (`DUR-5`).
`S25.law2` carries the freeze at one node: for every step from a reachable node state, an armed node
emits no effect that authorizes a Hot transaction.

**Limits.** The freeze revokes no signature a node has already released (`DUR-8`). It stops the
target only if at least `n − t + 1` distinct honest nodes withhold authority for the target's
signing messages through its Hold, none of them having given usable authority earlier, and the
Carrier reaches them on time. The proof record states the separate premises of
`S25.duressFreezeBlocksQuorum` and `S25.duressFreezeBlocksHandoff` for an already armed blocking
cohort. No theorem derives that cohort from the operator's submission or guarantees delivery
before the target can release.

**What is left.** At `T` the Escape can sweep the coins its Spend names. That needs compatible,
funded inputs, timely local acceptance and selection, a quorum on every input, and the current
fire-time checks at a finalizer (`DUR-10`, `DUR-22`, `DUR-37`); a CPFP Escape also needs the escape
wallet's child (`OPR-86`). A refused request opens no Escape (`DUR-5`). If an Escape cannot
complete, each vault output still unspent exits by cold Recovery once its own timelock matures,
given two recovery keys and current chain evidence (`OPS-26`).

Before `T` no response shows whether the freeze took hold (`DUR-1`), and the watch of `spend submit`
or `freeze` ends inconclusive, because the new Hot spend is frozen too. After `T`, read `locked_down` on every node
(`OPS-13`), then rotate in the sweep-first order (`OPS-30`).

### The coordinator auth key is lost

**OPS-20** Restore it from the backup. If there is no backup, fresh coordinator authentication
is unavailable; earlier authenticated requests or signed transactions may still complete.
Coins no other permitted Normal-path spend can still move exit through Recovery after the
timelock (`SEC-36`, `SEC-54`); stop refreshing so the coins mature.

### A node does not start at the setup

**OPS-21** Read the error, at the guardian and at the coordinator. A guardian that ends before it shows its
pairing code could not bind its endpoint or use its Bitcoin Core: correct the host value (`MAN-25`) and start it
again. A guardian that refuses the pairing knows another coordinator key, or the code was mistyped or already
used (`MAN-49`). For a refused endorsement or preparation the coordinator names the guardian and the check that
failed: a manifest hash mismatch (`MAN-11`), another chain or signet (`WTC-3`), a value out of range (`MAN-9`).
Correct the input or the environment and run `setup` again with the same coordinator auth key. `MAN-36` says a
refused preparation “MUST leave the guardian alive”, and the guardian takes the last configuration it endorsed.

If some guardian was started and no run of `setup` reached its end, stop every guardian and begin again (`MAN-24`). If a
guardian of a vault in use dies, follow `OPS-5`.

### Fewer than `t` nodes can sign

**OPS-22** Fresh quorum signing is unavailable when fewer than `t` nodes can pass the applicable
fresh signing gates. A node can remain online while refusing `HISTORY_CAPACITY` at `SEC-21`'s
“reservation after the exact replay lookup”. A refusal means the request's footprint did not
fit at that gate. Another request can hold space under `STO-7`'s “exclusive provisional
reservation”. That space can become available, since `STO-7` says “Return all provisional capacity
on every earlier refusal”. If committed history alone leaves too little room for the request,
waiting cannot recover that space. `STO-7` says “There is no same-wallet history reset.”
If the loss is temporary, wait. If it is permanent, stop refreshing and plan for Recovery under
`OPS-26` for coins no permitted Normal-path spend can still move.
An earlier authorized row can still run under its own release gates, and an armed node still
drives Lockdown under its existing conditions.

Do not wait for a full history. `status` shows for each node whether 50, 80 or 95 percent is used, and
`watch` raises an alarm from 80 (`OPR-52`, `OPR-87`). Each level is that node's word. Honest nodes normally
reach a level at about the same time, but a difference proves nothing: a node that was offline, or refused
early, has used less. A signing quorum may soon be lost when a node
reports 80 or 95 and fewer than `t` nodes answer, are not locked down and report 0 or 50. Rotate to a
successor vault then (`OPS-30`), and do not wait for 95: the rotation needs requests too, and no level
promises that they fit. Until then the history alone is no reason to rotate, but a node that reports a low
level can still refuse to sign, or lie.

## Backups

**OPS-23** The descriptor backup MUST be promiscuous — paper, every node, the coordinator,
beside each recovery key. It MUST record the full vault descriptor and, next to it, its
`network`: `bitcoin`, `signet` or `regtest` (`MAN-14`). Without it even valid recovery keys
cannot locate the coins. It is public data. Its machine-readable form MUST be
`descriptor-backup.json`, one JSON object containing `vault_descriptor` (the full canonical
descriptor, `CHN-6`) and `network` (`MAN-14`).

For a vault with a wallet policy file, `wallet-policy.json` (`MAN-48`) MUST be kept beside each recovery
key together with the descriptor backup. The descriptor backup still locates the coins, and it is all a
software signer needs. A device that signs through BIP-388 needs every key of the vault in extended form,
so losing every copy of the file blocks device signing in Recovery. It cannot be made again, because nothing else of the
setup keeps the guardians' parent public keys. Without it a holder can move the coins only with the `/0/0` key computed
from their seed words in software, which exposes that account. The file is public, but it names the master
fingerprint and account of every person's device, so it needs no wider spread than this.

**OPS-24** The backup set is `MAN-33`'s sealed set, all of it public, checked against its `backup-index.json`. A
copy of it MUST be moved off the coordinator to storage the Operator controls, and the Operator MUST check that
copy offline before funding (`backup verify`, `OPR-92`). A guardian's host values are not part of it: the
credential of its Bitcoin Core stays on its own host (`MAN-25`). The coordinator auth secret of `key new`
(`MAN-27`, `OPR-88`) MUST be backed up and stored separately from the sealed set.

Nothing hash-bound names `wallet-policy.json`, so a copy that lost the file and its index entry together
passes as the set of a vault without one. For a vault sealed with the option of `MAN-47`, the Operator
MUST see `backup verify` report the file as present.

**OPS-25** A backup that has never been restored from is a hypothesis. The recovery drill
(`OPS-27`) restores from cold artifacts alone; the node-lifecycle drill (`OPS-63`), under the
default lifecycle, confirms that a dead node cannot rejoin and restores capacity by rotation; the
custody drill (`OPS-61`) restores key material from backups alone. They are different drills with
different failure modes and MUST NOT be merged into one harness.

## Recovery

**OPS-26** The Recovery path spends with 2 of the 3 recovery keys after each coin's relative
timelock matures (`CHN-4`, `CHN-10`): no user key, no node quorum, no coordinator, no PIN. It
needs only the descriptor backup (`OPS-23`) and the recovery keys, and for a recovery key on a device that
signs through BIP-388 also the wallet policy file (`OPS-23`). It is the only exit from Lockdown, from
permanent loss of the user key or federation, and for inheritance only for coins no already-signed
payment, in-flight Escape, user-signed refresh, or other permitted Normal-path spend
can still move (`SEC-54`). User-key loss blocks fresh user signatures, not earlier user-signed
refreshes that an unlocked quorum can still complete (`CHN-12`, `API-11`). A Recovery spend is
visible on-chain as such (`SEC-41`) and every surviving node alerts on it.
If exhaustion under `SEC-21` leaves too few eligible nodes for a fresh Escape, the same per-coin
Recovery conditions apply. Measure maturity from each coin's confirmation history, including
any refresh that completes. Earlier authorized Normal-path spends can still affect which coins
remain available to recover.

**OPS-27** A Recovery rehearsal MUST be driven from cold artifacts alone — descriptor,
manifest, recovery keys, no live federation — and MUST demonstrate that a spend before maturity
is refused by the network as non-final, that one recovery key does not satisfy the branch, and
that two do after the median-time-past crosses the lock. On regtest the drill runs against
mocked time; on a public chain a vault sealed with the production timelock takes 180 days to
rehearse, which is why a Sacrificial vault seals a short one (`OPR-78`). Any lock `CHN-4` admits is
allowed: the choice is the Operator's (`OPR-78`). A Survivor or production vault
SHOULD keep the default; on mainnet a below-default timelock requires the typed confirmation
`OPR-78` specifies, because unit confusion is the actual failure mode. That control is for
mistakes, not tampering (`MAN-37`).

## Upgrade and rotation

**OPS-28** There are three categories of change and one cost:

| category | covers | cost |
|---|---|---|
| software upgrade | new node or coordinator binaries | a new vault; there is no upgrade in place on a sealed host |
| sealed-parameter change | anything in `MAN-2`'s preimage — `wallet_id` and `protocol_version` are its first fields — plus what `wallet_id` binds transitively: the descriptor, `t`, `n` and the recovery timelock | a new vault; re-run the ceremony and move the coins |
| key rotation | any federation, user, escape, recovery, or coordinator auth key | a new vault |

The mechanical test for the second category: does the value feed the manifest preimage? Then
it is sealed. One relation escapes that test — the extended-key flavour of the hot and escape
descriptors against the sealed network — and is refused independently at `setup` and at every
guardian (`POL-8`).

**OPS-29** A revision of the manifest schema is a new `protocol_version` (`MAN-3`), a new
manifest, and a new vault. A sealed host keeps computing its own revision's bytes with the
binary it was sealed with; there is no migration.

**OPS-30** **Rotation** is: run a fresh ceremony, move the predecessor's coins out and fund the
successor. The coins leave by these routes only: Hot spends within the sealed budget to an
allowlisted destination (`POL-10`, `POL-16`); the Escape of a Duress-PIN spend, which pays the
escape wallet and is terminal for the predecessor (`OPS-74`); and cold Recovery of each coin once it
matures (`OPS-26`). No non-terminal route moves a whole vault to the escape wallet or to a successor;
the owner deferred adding one (`ADR-0031` decision 6) and the question stays recorded as `F71`. In
this requirement a sweep is the Escape of the second route, and it funds
the successor from the escape wallet. A forgotten PIN closes the route that needs it. A
rotation is the routine response to a patch, a dead node, a compromised key, a forgotten PIN
(`SEC-54` rows L4 and L5), a recovery key known lost or a recovery holder unreachable at the drill (`SEC-54` row L7: two of three is the
bare quorum `OPS-5` describes for two dead nodes), a history that is nearly full (`OPS-22`), or any sealed value the Operator wants
changed. The operator program's `rotate` command drives it (`OPR-66`) through the migration
tooling of `OPS-59`. The order depends on the trigger: a rotation triggered by **duress or a
compromise signal** sweeps FIRST and builds the successor after, because the swept funds must
not wait on anything (`OPS-16`); a rotation triggered by a **patch, a dead node, a planned key
change, a forgotten PIN, a lost recovery key or a nearly full history** verifies the successor FIRST (`OPS-59` step 1)
and sweeps only once a valid successor exists, because a sweep into the escape wallet
with no successor to fund is an incident, not a rotation; a lost key accompanied by a
compromise signal sweeps first. Disclosure of a compromised node release is a **compromise
signal**, so it takes the sweep-first order. An ordinary patch without a compromise signal
keeps the successor-first order.

`STO-7` says “There is no same-wallet history reset.” If history exhaustion prevents the fresh
sweep required by this rotation, move predecessor funds to a fresh successor once an existing
permitted sweep or a mature Recovery spend makes them spendable. `OPS-26` requires “2 of the 3 recovery keys
after each coin's relative timelock matures”. The Normal-path rotation still needs its sweep
and funding steps in the trigger's order.

For every rotation, the Operator MUST enroll successor PINs such that neither new PIN verifies
against either predecessor digest, including when the PIN roles are swapped, and neither is enrolled
in any other vault, in either role. Enrollment tooling does not check this duty; it adds no ceremony
refusal, digest comparison or predecessor-digest persistence, and the rotation does not require the
old PINs. A PIN enrolled in another vault leaves `SEC-10`'s "digest premise" unmet.

**OPS-31** A vault sealed under an older manifest revision is NOT operable by a newer
coordinator on the live path: the operator program authorizes only against the current
revision (`OPR-11`), and a sealed host cannot be taught a newer one. Recovery from its cold
artifacts MUST keep working regardless of revision (`OPR-12`, `OPR-77`): a cold path that
rejects an older manifest removes the exit for coins no other permitted Normal-path spend
can still move (`SEC-54`).

**OPS-32** Nothing provisioned under the rollout waiver (`OPS-40`) crosses stage 6 — not the
topology, not the secrets, and not the coordinator host: node keys, PINs, escape-wallet keys, recovery keys, the coordinator auth key and the coordinator host itself
were all inside one provider's console reach. Fresh key material and a fresh coordinator host
at stage 6, no exceptions, checked by the migration tooling's key-freshness assertion
(`OPS-59`).

## Key custody

**OPS-33** An Operator MUST have a written custody plan naming who holds each key of `DOM-10`,
and MUST run — against the real assignment, recording the result — a failure-domain check
that no single event — one house fire, one hostile relative, one subpoena, one raid — reaches
**2 of the 3 recovery keys**, or the coordinator auth key together with any escape spending
key set, or the user together with any escape spending key set. The spending key sets are
those identified by the Operator under `OPS-60`: "The Operator MUST identify the key sets
that can spend under the supplied descriptor". Reach includes usable backups of those keys;
`SEC-54`: "copies of one key count once".
The coercer's reach is subject to `OPS-60`: "The custody MUST be such that a coercer holding the user
cannot move the coins of the escape wallet before its lock ends."
`SEC-54` row 10 records the consequence.
Two recovery keys alone spend after maturity (`OPS-26`); a check that also requires the user
key passes on an assignment that is already fatal. The Operator MUST drill restoring each
backup (`OPS-61`). The recovery keyset doubles as inheritance, so its holders are chosen for
that too.

**OPS-34** The two vaults of a rollout stage MUST NOT share recovery keys, because the Sacrificial
vault's ceremony deliberately exposes and uses them. They MUST NOT share either PIN, in either role,
with each other or with any other vault, because a PIN enrolled in two vaults can be tested in
either while the other holds coins (`SEC-10`); enrollment tooling does not check this.

**OPS-73** An Operator's vaults MUST NOT share either PIN, in either role, with one another,
regardless of enrollment order, rotation, rollout stage or retirement. This is a standing duty for
every pair of their vaults, including vaults from separate ceremonies outside rotation and rollout.
A PIN enrolled in another vault leaves `SEC-10`'s "digest premise" unmet. Enrollment tooling does
not check this duty; it adds no ceremony refusal, digest comparison or predecessor-digest
persistence.

**OPS-35** A guardian's keys and PIN digests never leave its memory (`MAN-15`, `MAN-21`): there is no paper
preimage and no artifact holding a digest. The setup writes only public files (`MAN-29`, `MAN-33`) and, for a
vault with `read_auth`, one owner-only file of read credentials (`MAN-46`). An aborted or repeated one, its
residue included (`OPR-80`), leaves nothing else to destroy, and those credentials open nothing at a guardian
that was stopped. The Operator MUST keep the ceremony's audit records (`OPR-78`'s confirmation, `MAN-40`'s flag)
in a file that holds no digest and no secret.

What is left to destroy is what a person made beside the program: a PIN written on paper or in a file, a file
that fed the PINs or a Bitcoin Core credential to a program, and every snapshot, backup or synchronised copy of
one. The Operator MUST destroy each before the vault is first funded (`OPS-36`). A copy is destroyed only when
the medium that held it was volatile storage, with swap and hibernation off, that has since been cleared, or has
been cryptographically erased or physically destroyed; deleting or rewriting a file on a disk that stays in
service does not destroy it. Under the default lifecycle (`OPS-62` (a)) nothing needs such a copy: a guardian
completes at most one start (`MAN-36`), a sealed vault is never reconfigured (`OPS-1`), and a rotation needs
neither the old PINs nor their digests (`OPS-30`). No digest is written because a copy would be an offline test:
each digest checks a PIN against its enrolled role in one Argon2 evaluation, and whoever holds the coordinator
at the wrench (`DOM-2`) sees every PIN the user enters (`DOM-4`).

## Funding

**OPS-36** Funding a vault is sending to an address derived from the sealed descriptor by the
operator program's `receive` command (`OPR-56`). Before the first deposit the Operator MUST
re-derive the address with the implementation-diverse oracle of `OPR-57` — "independent"
means a different encoder, not merely a different binary — and MUST retire a stage vault's
deposit addresses with the stage (`OPS-42`, `OPR-59`).

## The rollout ladder

**OPS-37** Deployment MUST climb a ten-stage ladder that varies four axes — host distribution,
host hardening, network, and value at risk — as a test matrix with a funding policy, not as one
axis at a time. Value moves LAST: reaching a mainnet rung is not authorization to move meaningful
savings.

| stage | hosts | hardening | network | notes |
|---|---|---|---|---|
| 1 | one machine | open | signet | first Path suite on signet; the protocol-core **freeze** |
| 2 | five machines, one provider | open | signet | first real transport; loopback assumptions die; waived |
| 3 | five machines, one provider | open | **mainnet** | first real funds, dust-capped; waived; requires coordinator hardening and the fire-path mempool fix |
| 4 | five machines, one provider | **sealed** | signet | first sealed hosts; begin measuring attrition; waived |
| 5 | five machines, one provider | sealed | **mainnet** | dust-capped; waived; gated on the lifecycle decision (`F8`) |
| 6 | many providers | open | signet | provider diversity; `SEC-28` enforced from here |
| 7 | many providers | sealed | signet | attrition under diversity |
| 8 | many providers | sealed | mainnet | run it for a while, capped; the Survivor vault is the subject |
| 9 | many providers | sealed | mainnet | full Path suite on the real configuration; hardware signing required; **freeze, then THE external review, then the caps lift** |
| 10 | — | — | — | public alpha |

**OPS-38** A stage is complete when its Path suite has run against both of its vaults, never
when its code merely compiles. Every stage runs two vaults because two paths are terminal: the
**Survivor** exercises an honest hot spend, a refresh and a theft refusal (allowlist and cap), then
stays funded and running; the **Sacrificial** is driven through a duress arm that freezes a pending
hot spend (`OPS-74`) to `T`, unconditional Lockdown and a best-effort sweep, then to Recovery from
cold artifacts.

**OPS-39** The Sacrificial drill MUST verify Lockdown and the sweep **independently**: Lockdown
at `T` regardless of the sweep's outcome (`FRAUD_SUSPECTED` on every node, `locked_down: true`
on every `/healthz`), and the sweep on its own terms. A drill asserting "sweep, then Lockdown"
would pass a build in which Lockdown had become conditional on the sweep — the exact theft class
`DUR-2` rules out. Recovery then runs against a FRESH deposit made to the locked-down vault,
which is the more valuable drill (a straggler deposit to a vault that can no longer sign is a
real incident) and not against a deliberately failed sweep.

**OPS-40** Stages 2–5 run under an explicit, time-limited, test-only waiver of `SEC-28`
(`ADR-0015`): a federation provisioned under it is a laboratory, never a custody deployment,
whatever network it runs on. The waiver expires at stage 6. The deployment tool's test-mode
bypass (`OPS-52`) MUST be compiled out of stage-6 and alpha binaries and shipped, where needed
before stage 6, as a separately built and visibly tainted artifact; that is verified by
confirming the bypass symbol is ABSENT from the stage-6 artifact, never by asking the binary
to refuse — a runtime "which stage am I" check is operator-controlled and therefore no control
at all. Evidence produced under the waiver MUST be machine-readably tainted as non-promotable,
and it is the bypass that writes the taint marker into every artifact the run emits, because
the bypass is the one component that knows a run is waived.

**OPS-41** Every mainnet rung MUST be capped at dust, and the cap MUST be a number with an
observer before the rung is funded: an aggregate across every live stage vault, watched by an
independent machine on a separate account outside both the provider's and the coordinator's
trust domain — during stages 2–5 one provider reaches all five consoles, so a watchtower alert
from those nodes is not sufficient. Breach handling is mandatory and immediate: abort or
descend the stage and retire the vault. The cap is a loss budget, not a security invariant;
Bitcoin cannot refuse a deposit. For mainnet commissioning, see the pilot setting in `MAN-14`.

**OPS-42** Stage deposit addresses MUST be retired with the stage; a stale address is a
permissionless path to re-fund a vault whose waiver has expired.

**OPS-43** Stages 3 and 5 accept unrepresentative fee data: at true dust, fees dominate and the
Escape's delivery form, ancestor pressure and relay evidence do not represent production.
Representative fee behaviour is acquired at stage 8. Anyone proposing to raise a waived stage's cap
for better fee data is proposing to void `ADR-0015`, not to tune it; if the cap is raised on a
waived stage the ladder MUST be reordered to reach diversity first.

**OPS-44** Sealing does not make one provider safe (`SEC-28`). Stage 4 exists for
MEASUREMENT, not only hardening: it records how long five sealed nodes actually survive
untouched, what killed them, and the true wall-clock and ceremony cost of one
migration-to-patch performed for real — expecting attrition dominated by provider maintenance,
since a live-migrated or rebooted VM is a dead node under `ADR-0007` — and hands that data to
the lifecycle decision (`OPS-62`) in a form that can decide it. Stage-4 data alone decides
that question, BEFORE stage 5 puts mainnet funds behind either answer; stage 7 continues the
measurement under diversity and is not an input to a decision that is already closed.

**OPS-45** There is ONE external human review, at stage 9, and the order is freeze, then review,
then the caps lift (`ADR-0017`). It reads the stage-9 artifact — hardware signing included — and
not the stage-1 freeze. Stage 1 keeps the freeze: stopping churn in interfaces, threat model,
ceremony, runbooks, vectors, dependency policy, rotation policy and the reproducible release,
which is discipline and not assurance. Correlated automated review is not a substitute
(`SEC-40`).

## Dependencies and the build

**OPS-46** Every dependency MUST beat writing it. Each library is code in the signing key's
address space and a supply-chain entry point, and the bar rises with blast radius: the pure
policy core has exactly two dependencies (consensus types and descriptors) and MUST NOT gain one
without a recorded decision; the wire crate takes serialisation and zeroisation only; the node
and the coordinator justify each addition case by case, and only for what is genuinely hard —
consensus encoding, Argon2, constant-time comparison, async I/O. Concrete rules: no dependency
for convenience (write the hundred lines); pin what matters, with any source-control dependency
at a full commit hash; default features off for large crates; a dependency that reaches the
network, the filesystem or the clock is a design decision, not a packaging one. The HTTP client
used for peer sends and the backend MUST disable proxies and refuse redirects at every call site
that can carry a partial signature. An implementation in another language inherits the rule,
not the list.

**OPS-47** A release MUST be reproducible — an independent rebuild of a named commit on a
DIFFERENT machine yields byte-identical binaries, and the release documentation names which
machine that is (a CI runner or a second developer box), because a hash produced by the same
box proves nothing — signed with a key whose holder and verification path are stated, and its
dependency graph MUST be gated in CI by a vulnerability audit that is proven live by
deliberately pinning a known-vulnerable version and watching the gate go red. The pipeline is
supply-chain provenance: it closes the poisoned-build and tampered-dependency vectors of
`SEC-42` and addresses neither malware resident on a correctly built coordinator nor a wrench
that begins mid-spend; its one extra benefit is detection, by re-hashing an installed binary
from OUTSIDE the host.

**OPS-48** An implementation's dependency-inventory recipe MUST have this shape: assert the committed lockfiles are current BEFORE entering the build
environment, run the dependency listing with the lockfile pinned so drift fails instead of
regenerating, and check the exit status of every stage rather than the plausibility of the
output. A recipe that can silently document a dependency graph the repository does not commit
is the one thing an inventory exists to prevent.

**OPS-49** Test-only dependencies MUST NOT reach a released binary, and a reviewer SHOULD
re-derive the inventory rather than trust a table: that the policy core still has exactly two
dependencies and no I/O, that every consensus- and crypto-critical crate is pinned, that the
process draws secrets from the operating system's random source and never from a general
random library.

## Deployment: transport, hosts, images

**OPS-50** From rollout stage 2 the deployment MUST provide a **confidential, authenticated
coordinator ingress** from the coordinator host to at least one manifest-selected node API. It
MUST be confidential because a spend request carries the plaintext PIN; it MUST authenticate
the selected node and endpoint; and it MUST preserve the exact-request ordered failover of
`API-16` — byte-identical request offered to each endpoint in manifest order under the
per-endpoint deadline. No live operator command runs on a node host, and the operator program
MUST NOT be installed on a node image: it would co-locate the user key, the PIN and the
coordinator credential with a node signer. Verification: a request POSTed to exactly ONE
ingress reaches the non-ingress nodes, is independently validated there and reaches
node-side combine and broadcast; suppressing only the request-carrier propagation while
leaving partial-signature transport intact MUST make that path fail.

**OPS-51** From stage 2 node-to-node transport MUST be routable, authenticated and
confidential, with the manifest-pinned endpoints (`MAN-4`) and the channel-key endorsements
(`NCH-5`) doing the authentication. It MUST be confidential because, as `NCH-27` says, "The
relay carries the coordinator's bytes verbatim, PIN included". Verification: the PIN cannot be
read from a relay captured on a node-to-node link, even with `payload_b64` decoded. Clearnet
dynamic-IP topologies are unsupported by design. `NCH-44` requires "TLS 1.3 with both ends
authenticated by certificate" over the routable endpoints of `MAN-4`. Exercise the connection
and envelope checks with `CNF-169`. Before exposing the nodes, apply `API-27` to the read routes
and verify the Operator's direct poll of every node (`OPS-2`, `CNF-170`).
`DUR-35` owns the acceptance argument for partition on real links. `OPS-75` governs its
operational monitoring.

**OPS-52** A deployment tool MUST enforce correlation diversity (`SEC-28`) at deploy time, so
that a misprovisioned federation FAILS rather than silently collapsing to one class, reasoning
about provider AND provider account, not merely distinct machines, because sealing does not
remove provider administration. Its test-mode bypass MUST: never be a default; record its use
in the stage's artifacts; be unavailable from stage 6 (`OPS-40`); and write the machine-readable
non-promotable marker into every artifact of a waived run. A federation MUST publish an honest,
attested statement of the diversity actually achieved — provider, region, operating system,
operator — and no compliance claim dates from before stage 6. Verification: five separate
hosts complete an honest spend, a refresh and a duress arm to Lockdown; a co-located
federation is REFUSED at deploy time unless the recorded bypass is set.

**OPS-53** The **sealed node image** MUST contain the node binary and its declared runtime dependencies and
nothing that constitutes an administrative path: no SSH, no remote administration, no reset, no reconfiguration,
no upgrade in place, no post-seal package manager or network install path, no operator program, and no embedded
user key, coordinator secret or PIN. Its only surfaces after sealing are the node API and its chain backend. It
has no swap and no hibernation (`SEC-44`). The configuration stays in the guardian's memory (`MAN-30`). The keys
and PIN digests stay inside the guardian under `MAN-15`: “none of them, and no material they could be derived
from, is ever written to a file, a RAM disk or an output stream”. See `MAN-36` for the start and sealing. The
image build MUST be reproducible (`OPS-47`): two independent builds produce identical artifacts, because after
sealing there is no way to inspect the running host. The reviewed binary's hash and version MUST be bound into
the stage's release evidence, and a stage readiness check FAILS if the artifact present is not the reviewed one.
The image deliverable MUST enumerate in writing every capability that survives on the host after sealing and why
a coercer cannot use it, and MUST state plainly that patching a node costs a full vault rotation and a dead node
has no remedy. How an image reaches a host that has no SSH, and its format, is `F40`.

**OPS-54** The **coordinator host** MUST NOT have remote administration of any kind, ambient
network egress beyond what the relay needs, other tenants, or provider-console sessions for
the node hosts (`SEC-29`). It MUST have verified or measured boot, strict network allowlists,
process sandboxing, minimal installed software, frequent clean re-image and a stated update
story. Acceptance criteria MUST test those runtime-targeted controls; disk encryption MUST NOT
be presented as one, being of little use against live resident malware, which is the threat
this host is against. It owns the operator program's reproducible install slot and its
declared interactive secret surfaces, with no argv or log persistence of secrets (`OPR-3`) and
no ad hoc install path. The deliverable MUST state what an attacker who owns this host still
gets — the plaintext PIN and so duress nullification, plus the user key while it is software,
bounded by the allowlist and the Hot budget — and MUST NOT be written up as closing `SEC-42`:
this host reduces the probability of resident malware and removes no capability, and nothing
addresses a wrench that begins mid-spend while the normal PIN is in RAM. Hardware signing
(`OPR-31`) does not block this host; it gates only stage 9.

## The ladder's gates, caps and evidence

**OPS-76** **Real devices before real money.** A simulator is evidence about firmware and not about a
person with a screen and buttons. Before the first deposit to a vault on `bitcoin` sealed with the option
of `MAN-47`, the Operator and at least two recovery-key holders MUST have done this with the device models
and firmware versions they will use, on a vault of the same `t` and `n` on `signet`: register the wallet
policy file and pass `OPR-57`'s comparison; sign a Spend, reading both reviews, that every node accepts
and that confirms; sign a Refresh that confirms; and sign a Recovery or the challenge of `OPR-92`,
which `recover finalize` or `backup verify` then accepts. The record names each model and
firmware version. A firmware change repeats the run.

This adds a condition to every mainnet rung that uses the option and moves no gate: the dust cap
(`OPS-41`), `MAN-14`'s pilot setting and stage 9's "hardware signing required" (`OPS-37`) stand as they
are. The set names no device as supported. Which models an implementation has tested is matter for its
own guide.

**OPS-55** No rung MAY be climbed with an unmet gate:

| stage | gated on |
|---|---|
| 1 | the freeze (`OPS-64`) alone; external review is at stage 9, not here (`ADR-0017`) |
| 2 | stage 1, plus the independent runtime and transport (`OPS-50`, `OPS-51`); it holds no funds, so coordinator hardening and caps do not gate it |
| 3 | stage 2, plus the coordinator host (`OPS-54`), written funding caps (`OPS-41`, `OPS-56`) and the batched ancestry check (`WTC-24`) |
| 4 | stage 3, plus the sealed image (`OPS-53`), migration tooling (`OPS-59`) and the wallet-fallback field on `/healthz` (`API-19`) |
| 5 | the lifecycle decision closed (`OPS-62`), the lifecycle drill (`OPS-63`), and the durable-state work if the decision requires it |
| 6–8 | stage 5, plus alert consumption (`OPR-60`) and refresh-maturity monitoring (`OPR-62`) |
| 9 | stages 6–8, the freeze, the custody policy (`OPS-60`) and hardware signing (`OPR-31`) |
| 10 | stage 9 remediated (`OPS-68`) and the alpha's contents decided (`OPS-70`) |

**OPS-56** The dust-cap FIGURE of `OPS-41` is an owner decision: an implementer or tool MUST
propose a number and STOP, marking it as awaiting ratification, because an automated drain
that picks it is inventing custody policy. A cap is not set until a number is ratified AND its
observer exists, since an unobserved cap is undetectable when breached. Every stage MUST have
written **abort criteria** — what result stops the stage rather than being noted and climbed
past — and **descent rules** — what failure demotes the ladder a rung, a stage-8 attrition
event for instance returning to stage 7; a ladder that only defines climbing will be climbed.
The stage-8 **attrition abort threshold** MUST be stated as a live-node count before the run
starts, not during it: a 3-of-5 Survivor at three live nodes has zero margin.

**OPS-57** Completion evidence for stages 2–5 MUST additionally record that the bypass was
engaged deliberately, that without it the enforcement refuses this exact topology, and that
the artifacts are machine-readably tainted. Stage 3's Path evidence MUST execute the
release-identified operator program from the coordinator host's reproducible build against
the authenticated ingress, with no ad hoc install.

**OPS-58** Stage-vault custody MUST be stated before a stage is funded: who holds the 2-of-3
recovery keys for each vault, on the per-vault timelock policy of `OPS-27` and the no-shared
recovery keys rule of `OPS-34`. Which stages use REAL third-party recovery holders and which
use test keys MUST be decided and recorded (`F41`): with test keys throughout, Recovery from
cold artifacts is never once exercised under the real custody arrangement before the alpha,
and the drill proves the code path rather than the human arrangement it depends on.

## Migration tooling

**OPS-59** A migration MUST be driven by tooling that performs the following steps, with their
order subject to `OPS-30` ("The order depends on the trigger"): (1) create and VERIFY
a successor vault — a fresh ceremony whose output is checked against the predecessor's, REFUSING
a shorter timelock, a smaller federation, or a reused key; (2) move the funds by the routes of
`OPS-30`, stating before the first request which route it takes, which coins that route cannot move
and whether it locks the predecessor down (`F71`); (3) retire the predecessor — deposit addresses
dead (`OPR-59`), burned secrets recorded, reuse of the old descriptor detectable; (4) assert that no
key in the successor appeared in the predecessor, which is what makes `OPS-32` checkable; (5) write
an audit record of what moved, when, from which vault to which, sufficient to reconstruct the event
without the Operator's memory. Before relying on a Normal-path route the tool MUST verify that a
Spend over the predecessor's coins can still be composed (`OPR-33`, `OPR-83`). Migration is
also the response to a compromise signal, so it MUST work when the predecessor is degraded,
stating the minimum live-node count it needs — the protocol floor is `t` not-locked-down nodes,
below which Recovery is the only freshly constructible exit; earlier signatures may still
move coins (`OPS-22`, `SEC-54`). Verification: a full migration on regtest
from a five-node vault with one deliberately dead node; the successor check refuses a shorter
timelock and a reused key; the audit record reconstructs the event unaided.

## Custody policy and drills

**OPS-60** The custody plan MUST cover the key-role list in `DOM-10` and MUST name a backup and
an independence check for every escape key. The Operator MUST identify the key sets that can
spend under the supplied descriptor and record their custody, including usable backups, so
that the Operator retains spending authority. The ceremony does not calculate these sets. On mainnet it refuses a
wallet that one key can spend or that has a way around its lock (`MAN-51`), and it sees nothing of where the keys are.
The custody MUST be such that a coercer holding the user cannot move the coins of the escape wallet
before its lock ends. The sweep pays this wallet while the coercer may still hold the user, so what
protects the coins from then on is that the user cannot spend them either. The user can visit two sites, and
a coercer can go along, so the lock of `DOM-11` gives that protection and distance does not. The plan MUST
keep each key and each backup of it away from the user's home, and no two keys in one place. Each place SHOULD have controls of its own, such
as a bank's safe deposit box or a vault company that checks identity and has opening hours; a relative's
house is weaker.

The lock helps only if somebody uses the time. The plan MUST name at least two contacts outside the
home, one of whom MAY be a monitoring company, who learn of coins that reach the escape wallet and call for
help without calling the user first. What they watch MUST NOT depend on the coordinator, because whoever controls
that machine can silence it, and the plan MUST say how the alarm was tested. No program of this set
watches those addresses for them, and how a planned move is announced is undecided (`F78`).

The authority and formula boundary
is `SEC-54`'s: "`E` means spending authority under the supplied escape descriptor" and "The
numeric threshold formulas apply only to a `k`-of-`m` escape wallet". For such a wallet, the plan
MUST record `k` and `m`; other descriptor policies require no numeric threshold. A backup is
subject to `SEC-54`'s "copies of one key count once". The theft consequence is `SEC-54` row 10.
The failure-domain check belongs to `OPS-33`; the ceremony's detection limits belong to
`MAN-28`, which states: "The evidence MUST NOT claim seed independence or physical device
separation". Where the devices and backups live afterwards is this plan's to state and the
set's to require, not to verify.

A test-network vault with an escape operator is exempt from that rule (`DOM-11`). Its plan MUST name the
custodian of every escape-operator credential (`MAN-42`). The custodian holds
the escape wallet's custody role. The credential MUST NOT be held by the coordinator host or by
anyone who holds the coordinator credential. `SEC-21` says "A post-wrench coordinator can censor,
selectively deliver and compose the Escape". The plan MUST state where each copy is kept and how the custodian's
side of the session is reached inside the export interval, whose default length is `MAN-7`'s.

The plan MUST state which compromise signal forces which rotation (`OPS-30`), a procedure for
hardware-key loss once hardware signing lands, and a recovery-holder availability drill on a
stated cadence (`F42`) that contacts each holder and confirms they still hold the key and can
use it; an inheritance key nobody has touched in three years is a guess. The plan defines the
drills; the physical instantiation — which hardware, which safe — is the owner's.

**OPS-61** The custody drill MUST be a restore actually performed from backups alone with the
primary artifacts set aside, including the coordinator auth key (`SEC-36`), with the
failure-domain check of `OPS-33` run and recorded and each recovery holder confirmed reachable
within the stated cadence. It restores KEY MATERIAL and the human arrangements; it does not
restore a node (`STO-1`).

## Node lifecycle

**OPS-62** The node lifecycle MUST be settled by an ADR choosing exactly one of: **(a)**
immutable one-shot nodes — every binary or configuration change is a migration, the key dies
with its guardian process, no supported restart; this is what `STO-1` specifies and is the
default, since the sealed image IS the one-shot model; or **(b)** recoverable hardware-backed
nodes — the signing key in hardware, restart supported, Lockdown a durable monotonic latch.
The decision takes stage-4 data (`OPS-44`) and nothing else, and the ADR MUST explicitly
supersede or amend every document it contradicts, because the failure mode being closed is
documents disagreeing. If and only if (b) wins, the five RAM-only states of `STO-2` MUST each
become durable, monotonic and rollback-resistant, and the watchtower MUST catch up over the
downtime window, BEFORE restart is supported; if (a) wins, that requirement is recorded as
not applicable with the reason.

**OPS-63** A destructive node-lifecycle drill MUST be performed: (1) reboot a node and confirm it
is dead exactly as `ADR-0007` claims; (2) under the default lifecycle (`OPS-62` (a)), confirm that
the dead node cannot rejoin from any backup, then restore capacity by rotating to a successor
vault (`STO-1`), which also fulfills step (4); (3) lose quorum and recover; (4) migrate a vault
end to end (`OPS-59`); (5) drive the 2-of-3 recovery branch from cold artifacts alone (`OPS-27`).
It MUST record what actually happened, including what broke — a drill that only reports success
was not really run — and MUST be reproducible by someone who did not design it. Afterwards every
operational document MUST point at the chosen model and no procedure may remain that a sealed node
cannot perform.

## The freeze and its evidence

**OPS-64** A freeze applies to ONE named commit and its artifact set MUST contain exactly: the
full test matrix run against that commit with the toolchain, binary hashes, effective
configuration and harness artifacts recorded, including the property-based and
decoder-robustness suites; a FRESH public-chain spend against those exact binaries,
regenerating the spend record (`OPS-65`) at that commit; and the commit hash with an explicit
statement that the matrix and the record describe THAT commit and not the head of the branch.
A freeze MUST NOT be taken against a commit lacking the stage-1 code set — the operator
program's live commands (`OPR-42`, `OPR-72`), the configurable timelock (`OPR-78`), the Escape's two
delivery forms (`DUR-37`, `OPR-86`), the reproducible pipeline (`OPS-47`) — because a freeze
with no blockers closes today against a commit that silently stops describing the code.

**OPS-65** A public-chain spend record MUST state: the network, explicitly the default global
signet or mainnet and never a custom signet; txid, confirming block hash, height and time;
size, vsize, fee and effective feerate; every input with value; every output with address,
value and role; the witness item count and the branch it proves (seven items is the normal
branch: the `CHECKMULTISIG` dummy, `t` federation signatures, the user signature, the branch
selector and the witness script); the descriptor with checksum and the vault address; the
policy in force — threshold, Hold in seconds and that it elapsed on real wall-clock, combine
slack, commitment TTL and max age, Hot budget, escape floor and coverage, the refresh interval
and fee cap, the recovery timelock, policy version, max
derivation index; and the environment — commit, compiler and build tool versions, backend
version with `txindex=1`, the hash of each binary, the chain tip at the run. It MUST state its
own scope and staleness: which build profile the hashes describe, what it does NOT claim
(duress, reorg and refusal behaviour on that chain), and that it describes one
commit and does not travel forward. It MUST demonstrate five properties: `n` separate node
processes each with its own guardian-drawn key (`MAN-16`) against a live backend; the coordinator relayed
to exactly ONE node and that node propagated it, each peer re-running its gates; a real
non-zero Hold elapsed; the federation combined and broadcast — zero broadcast calls from the
operator program; confirmation in a real block under real relay policy.

**OPS-66** The Path suite (`OPS-38`) MUST be re-runnable: invocable, returning pass or fail,
parameterised by network and by which vault — the Survivor's non-destructive paths or the
Sacrificial pair — and MUST NOT be a sequence of hand-driven commands recorded in a log,
because eight later rungs each say "full Path suite on both vaults" and without this the
phrase means something different every time.

**OPS-67** The launch gate MUST run on every push with a manual re-run trigger; on the default
branch its concurrency group MUST be commit-specific and in-flight runs MUST NOT be cancelled,
so every permanent commit keeps its own record; third-party actions MUST be pinned to commit
hashes. Steps MUST NOT carry an unconditional-run flag: the first failing step skips the rest,
the scorecard says per section which ran, log-teeing steps run under a shell that propagates a
pipeline's failure, and record assembly tolerates missing logs so a FAILED run still produces
diagnostics. It MUST retain as artifacts the lockfiles, the resolved toolchain and backend
versions, the source of the adversarial harness and every gated demo, the hash of each
executed binary, a per-step exit-code file and every log; an upload that finds no files MUST
fail. The gate's build profile is DEBUG deliberately — debug assertions and overflow checks
turn a wrapping amount bug into a panic — so a green run MUST NOT be read as evidence about a
release artifact; that gap belongs to the freeze and the reproducible pipeline. The reference
project's gate ran red for 48 consecutive runs before anyone looked (`SEC-51`).

## The stage-9 review and the alpha

**OPS-68** The stage-9 review's scope MUST include: a human security reviewer reading the
coercion procedure (`OPS-11`–`OPS-17`) end to end and signing off, with its round-by-round
defect history as the brief; a DRY RUN of that procedure by someone who did not write it, on
signet against a deliberately partial sweep, reporting where they got stuck — the only check
in the project that tests executability by a person lacking the author's context; silence end
to end, since the harness reports wall-clock timing as advisory only; and correlated-reviewer
blind spots, the project having a recorded instance of two reviewers asserting the same wrong
claim. Findings MUST be remediated and re-tested before stage 10, budgeting for the fact that
a material finding means a new binary, hence a rotation and a fresh soak. The hardware
signer's first appearance at stage 9 — the PSBT hand-off, the device-display boundary and the
two reviews of a Spend (`OPR-31`) — is a material configuration change the stage-8 soak did not exercise, and
the Path suite MUST be expected to find things there.

**OPS-69** The coercion procedure MUST NOT be closed by an automated review pass. It closes when
every step names a real operator command (`17-operator-program.md`) and the section agrees
with `ADR-0016` and `ADR-0030` as checked at review time. The root cause of its history — prose
describing operations that did not exist has no implementation to be checked against — is why each
careful rewrite produced a new plausible-but-wrong instruction, and the eight defects those
rewrites produced are the prohibitions `OPS-10`–`OPS-17` now carry.

**OPS-70** The public alpha MUST be built from the STAGE-9 frozen artifact — the one the review
read, hardware signing included — through the reproducible pipeline, with signed artifacts and
published hashes that an independent party rebuilds byte-identically. It MUST carry, in the
artifact and not only a README: a warning stating what is unproven, the funding guidance, and
that the review was scoped to a specific commit; remediation evidence with a recorded
disposition per finding, re-tested against the shipped commit; and an honest statement of the
residuals that survive into it, `SEC-42` among them, because an alpha that does not say the
pre-wrench coordinator compromise is accepted rather than closed is misrepresenting itself.
An incident and disclosure path MUST exist before users arrive. What the alpha contains, its
support commitment and its warning text are owner decisions (`F43`). Non-goals: lifting the
caps beyond the ladder, any custody-grade promise, onboarding beyond alpha scope.

**OPS-71** A **Fault suite** SHOULD exist beside the Path suite, on deterministic regtest with
scripted backend faults, and is explicitly future hardening that gates no stage: kill one node
then two — mid-Hold, at `T`, after partial release, after Lockdown — and asymmetric partitions;
clock skew, rollback and forward jumps against `fire_at` and the HotClock Hold, `T`, request expiry and channel
freshness; reorgs of hot spends, refreshes, escapes and recovery spends including below the
settled block of every completion marker the wallet holds; standalone and CPFP Escape delivery under
fee escalation, eviction and backend disagreement; coordinator crash and restart between fan-out,
acceptance, polling and retry; cold-artifact restore, coordinator-key loss, migration, recovery with
fewer than `t` live nodes; a deposit or refresh confirming during a Hold followed by a reorg;
degraded quorum — spend from four of five, and two of five refusing everything with Recovery the
only exit for coins no other permitted Normal-path spend can still move (`SEC-54`); coordinator
restore onto a fresh machine; a stuck broadcast hot spend under a fee spike, whose fee nothing can
raise; and that alerts actually surface. Live reorg testing on a public chain is not worth chasing,
being unschedulable.

**OPS-72** A merged implementation change is never a rollout authorization. Closing the
tracker for a feature — the sealed network byte, the ingress cookie cap, any of the commands
above — authorizes nothing; only a stage's completion evidence (`OPS-38`) climbs the ladder.

**OPS-75** **Peer-delivery health.** Under the routable form of `MAN-4` each node MUST keep, for
every peer, a standing report of its channel deliveries to that peer: whether the last delivery
ended with a reply (`NCH-17`), and since when deliveries have been ending without one after every
retry of `NCH-8`. The report is a condition, not an event: it stays raised while the link is failing
and clears when a delivery is answered. The node MUST make it readable by the Operator's poll of
that node (`OPS-2`), and the Operator MUST alert on a link that stays failed, because from inside
the federation a failed link is all that the partition of `DUR-35` shows.

The report MUST be derived from transport outcomes alone. A delivery's outcome MUST NOT be recorded
differently by PIN class, by arm state or by what the message carries, and wherever the report is
exposed it MUST pass the test for a new field, of which `API-20` says "if a pre-`T` duress carrier
could change it, it does not belong here". The report changes nothing between nodes: no node signs,
arms, releases or refuses because of it.

`/healthz` carries it as `peers` (`API-19`). A delivery attempt that ends with any channel reply of
`NCH-17` clears the peer's row. An attempt that ends with a transport error, a
deadline or any other reply marks the row unanswered. When a Carrier relay or a partial to that peer
is given up at its deadline while the row is unanswered, `failing_since` takes that second and keeps
it until the peer's next reply. A node's own poison cancellation leaves the report unchanged. The
Operator's poll MUST alert on every row whose `failing_since` is not `null`, and clear the alert when
it is `null` again (`OPR-87`). No theorem carries this requirement.
