# 16 — Open findings

What a builder must know before building: the design questions this set has not settled, who
settles each, and the three questions to ask first. Findings are numbered `F1`… in the order
they were carried into this set; the number is stable and never reused, and a finding that
closes moves to the withdrawn list at the end rather than disappearing. Each names the
reference project's tracking record (`btc-policy-<id>`) where one exists, so the ledgers can be
joined.

This document records **design** state only. Whether a given implementation has built a given
requirement is not a finding and is tracked in that implementation's repository (`OVR-17`).

**Status words.** *OPEN* — a design question with no decided answer; an implementer inherits it
and MUST NOT write a MUST for it. *OWNER DECISION* — open, and the answer is the vault owner's
to give, not an implementer's: propose and stop. *CONTINGENT* — open only if another finding
resolves a particular way. *CLOSED* — a correction already made to this set itself; its identifier
moves to the withdrawn list below and its narrative to the non-normative `docs/archive/`.

## The three questions a builder must ask first

1. **Is the deployment shape the one the security claims assume?** Every requirement in this set
   is written for `n = 2t − 1` nodes on independent hosts with authenticated transport (`CHN-2`,
   `NCH-1`, `SEC-28`); rollout stage 1 runs on one host with loopback endpoints and stages 2–5
   under an explicit waiver (`OPS-40`). The transport that makes the claim true from stage 2 is
   specified (`OPS-50`–`OPS-52`) except for its mechanism (`F37`). Build the transport or state
   that you have not.
2. **Which node lifecycle are you building?** This set specifies immutable one-shot nodes
   (`STO-1`–`STO-4`); the alternative and the procedure for choosing it are `OPS-62` and `F8`.
   If you build the other, five RAM-only security states must become durable first (`F9`).
3. **What does the operator program leave undecided?** `17-operator-program.md` specifies every
   command. Its open questions are recorded in `F45` (alert delivery), `F46` (the safety margin),
   `F1` (input topology for the fast exits) and `F69` (an immature coinbase).

## Findings

**F1. OPEN — toxic inputs and one-UTXO consolidation can disable the fast exits.**
(`btc-policy-yw4`.) A confirmed external deposit can pay the vault script from a consensus-valid
very large parent, or fragment the vault into enough confirmed outputs, without any vault
authorization; because every signer PSBT input carries its full previous transaction (`CHN-22`)
and the node bounds request and envelope size (`API-4`, `NCH-10`), a large or fragmented deposit
can make the normal Spend and its Escape uncomposable. (The consolidation half of this finding —
the one-change Spend leaving no disjoint residual for the claw-back — closed with `ADR-0022`: a
claw-back sweeps one coin as readily as many, `CHN-35`.) Funds remain under vault and Recovery
authority; what is lost is the fast exit. Deterministic bounded input selection is now
specified (`OPR-83`, `OPR-84`): a Spend composes when its search finds a covering set, and coins
it leaves out still count in its floor. The finding stays open for what selection cannot
reach: a wallet with no covering set within the bounds, a set the bounded search misses, and a
scan an outsider pushes past `OPR-84`'s row budget. Remaining candidates: two vault-change
outputs, another reserve topology, or a revised full-prevtx proof carrier. Whatever is chosen MUST never omit
value in a way that fails `DUR-22`'s coverage, never trust `witness_utxo` or script equality in
place of prevout authority, keep `SIGHASH_ALL` and all-validation-before-signature, stay inside
the size bounds of `OPR-35`, re-derive the change-outpoint watch anchor atomically with any change-output edit, and
distinguish an unsupported toxic fragment from insufficient funds. `BtcPolicy.Feasibility` separates a request a node
would take from one inside these bounds and from one the composer builds:
`BtcPolicy.Exhibits.Feasibility.dust_stops_composer_only` stops the all-input composer, the
Spend's only candidate before `OPR-83`, while one input covers,
`BtcPolicy.Exhibits.Feasibility.fragments_infeasible` and `BtcPolicy.Exhibits.Feasibility.toxic_infeasible` have no
bounded request at all, and `BtcPolicy.Feasibility.feasible_iff_best` characterizes existence under a count bound. No
remaining candidate is chosen (`docs/research/proof-boundaries.md`). An immature coinbase paying the vault
script is a separate case with its own rule, `F69`.

**F2. OPEN — the composer view supports one resident parent, not several or a chain.**
(`btc-policy-w2b`.) `OPR-39` permits a Spend over the exact, vault-authorized change of one
resident parent spending one or more mature confirmed roots, when a positive read binds that
change to the complete confirmed scan's tip. The change is required in the Spend, its Escape
and every rung; other mature confirmed coins are read individually at that tip and selected
under `OPR-83`, so an extra confirmed deposit no longer blocks the Spend. Separate same-tip
reads leave the coins' simultaneous liveness unproved. A second resident parent and change of
unconfirmed change are refused, so while a payment over pending change is resident the next
Spend refuses. `OPR-43` says “Composition refusal
precedes the user key, the PIN and ingress”, so these refusals reveal no PIN class and send
no new arm request. Confirmation has no protocol time bound, and eviction does not
prove an earlier transaction cannot return.
`OPR-34` requires independent reconciliation before reissue.

The bracket retry in `OPR-39` can recover when a positive leaf tags a different tip, including
when the parent confirms after the spender lookup. Confirmation before that tipless lookup
can instead return no spender and supplies no retry evidence. Absence stays terminal in that
invocation. A fresh confirmed path still needs a complete accepted bracket under `OPR-82`.

After delivery, if the parent's change stays unavailable through the sweep window, the
dependent Escape misses it and an armed node still enters Lockdown (`DUR-7`). The child
can keep its registry slot, pending entry and Hot booking under `SPN-41`, `SPN-42`, `POL-18`
and `POL-19`.
Released shares remain usable on the exact signed transaction if the input returns.
The operator program has no parent broadcast channel, and an inconclusive watch does
not authorize reissue (`OPR-51`).

`OPR-68` permits a claw-back to use one named unconfirmed change output under the same
one-parent proof. Losing the parent can
make the leaf unavailable, and assembly needs a node that accepted the parent. A
claw-back cannot replace a resident Hot spend. A fee bump over the named leaf must wait
until its parent confirms. Every bump needs a fresh full confirmed scan and null opening
and closing reads of its recorded inputs (`OPR-69`). Null cannot identify the resident
spender, and a fee based on the recorded sweep can still fail the backend's replacement
test. The private ordered input list in the authorization record helps identify coins
for reconciliation. It confers no signing authority and cannot defend against a hostile
host or authorize reissue from a null watch (`OPR-54`, `OPR-51`).

Several resident parents and chains remain open. An unbounded
mempool download and a generic wallet endpoint are excluded. Even the wider composer cannot
promise the same protected value each signing node counts under `DUR-22`, or promise a fast
exit for every fragmented wallet. Some fragmented wallets have no selection that both fits
`OPR-35` and delivers the required coverage. After the parent confirms, a node may still
count the parent's Escape and withhold its share for a new Escape that leaves the former
change out; `OPR-85` discloses it and no rule changes it. The decision register keeps the release freeze in place.
`BtcPolicy.Exhibits.Feasibility.prior_spend_composer_refuses` describes the confirmed path;
`BtcPolicy.Exhibits.Feasibility.deep_chain_infeasible` describes a state `WTC-24` itself leaves
without a bounded request.

Ordinary Hot release and node assembly have separate checks (`SEC-9`). A node may release a
share for a live change output whose parent it never accepted locally, then refuse its own
assembly. A holder of a full quorum can complete the exact user-signed transaction even then.
The backend applies its own policy, and does not enforce the wallet's 24-ancestor bound on the
wallet's behalf. A child that stays pending can block Refresh. If exposed, its booking is not
refunded at collection and awaits ledger release (`SPN-42`, `SPN-45`, `POL-18`, `POL-19`).
The automatic Escape floor and the pre-`T` concealment rules still apply.

**F3. OPEN — a forward freshness high-water can blackhole a peer for unbounded real time.**
(`btc-policy-r1g`.) The channel ingress guard advances its high-water to `max(high_water,
raw_now)` and never lowers it (`NCH-13`, `NCH-38`). A receiver clock that jumps forward past the
300-second tolerance and is then corrected leaves every honest envelope stale until real time
catches the latch. The consequence is bounded (`NCH-38`); the outage is not. The two named
directions, neither chosen and either only after its replay and state-oracle consequences are
proved: bounded high-water decay, or an exact authenticated-message exception. `BtcPolicy.Progress.f3_blackhole` runs the outage with
delivery at every slot, so no scheduling premise repairs it. The bar for a
fix: corrected traffic makes progress within a stated finite bound without accepting a captured
or replayed envelope, without bypassing quota, without consuming a nonce on refusal, and
without a PIN-dependent observable. Progress is claimed only under the premises `NCH-38` names in
full: the guard takes an envelope under `BtcPolicy.Progress.received_within`'s bounded delivery and
`BtcPolicy.Progress.envelopeFits`, the quota admitting it; counting a holder and arming further
need `NCH-34`'s bounds on `E` and `D` and `NCH-36`'s coordinator-nonce premise. The outer-stale
exception counts no holder; only its `RATE_LIMITED` answers keep an exact resident Carrier's
sender retrying (`NCH-37`). No
admission mechanism is chosen, and the finding stays open for an excursion that keeps the premise
false until `E` or `D` ends. The owner decided on 2026-12-13 to keep the forward-only freshness
high-water, accept the outage it allows, and adopt neither direction. The admitted residual is as in
`NCH-38`: `E`, `D`, capacity, the Hot budget and Recovery bound the retained state and the loss
consequence, not the outage duration. Either direction comes back only with the proofs named above.

**F4. OPEN — an unrelated Refresh can advance the coordinator-nonce high-water past a live
Carrier.** (`btc-policy-i3p`.) The nonce log shares one non-decreasing high-water across Spend
and Refresh entries (`SPN-12`); a transient forward excursion can prune a Refresh whose expiry
is later than a live Carrier's `E`, latching the high-water there, so the Carrier's receipts
read as wall-expired until `E` or `D` ends. `NCH-36` and `NCH-37` state the premise every
recovery claim must carry. Options: split the high-water per entry class; sample raw wall time
for the receipt path; or keep the shared authority and the stated bound. Any fix preserves
rollback protection for forgotten nonces (`SPN-13`), capacity accounting, accepted-`D`
immutability and PIN-uniform work, and MUST NOT lower the channel high-water, which is `F3`'s.
`BtcPolicy.Progress.f4_no_arming` runs the Carrier's outage with relays at every slot, and
`BtcPolicy.Progress.f4_log_outage` runs the log's own, which grows with an excursion but needs an
expiry signed against that excursion. The owner kept the shared authority on 2026-12-02: every
recovery claim for a live Carrier carries `NCH-36`'s premise that the coordinator-nonce high-water
is still below `E`, with the rest of `BtcPolicy.Progress.armed_within`'s premises. Splitting the
high-water and reading the raw sample on the receipt path are not chosen. The finding stays open
for a Carrier whose `E` an accept has latched the high-water past.

**F8. OPEN — the node lifecycle decision waits on stage-4 attrition data.** (`btc-policy-nju`.)
`OPS-62` is the procedure: one ADR choosing immutable one-shot nodes — the specified default —
or recoverable hardware-backed nodes, from stage-4 measurements alone, superseding every
document it contradicts. The owner decided on 2026-12-13 that a node built before that ADR is the
specified one-shot node, which starts exactly once (`STO-1`–`STO-4`). That decision is not the ADR,
which still takes the stage-4 measurements and nothing else, so the finding stays open until they
exist. It admits no residual beyond what `STO-1` already accepts: a dead node never rejoins, and
restoring capacity means rotating to a successor vault.

**F9. CONTINGENT — five RAM-only security states would need durability before restart.**
(`btc-policy-juq`.) If `F8` resolves to recoverable nodes, the states of `STO-2` plus watchtower
catch-up must become durable, monotonic and rollback-resistant before restart is supported;
each alone reopens a theft or brute-force path if missed. Under the owner's 2026-12-13 decision on
`F8`, a node built before the lifecycle ADR is one-shot, so this requirement does not arise for it.
The finding stays contingent: `OPS-62` records it as not applicable only if that ADR chooses
one-shot nodes.

**F13. OPEN — the delay before Lockdown at `T` has no finite bound.** (`btc-policy-1y2`,
`btc-policy-wqd`; `SEC-11`, `DUR-15`.) The transition is unconditional as a decision, but it
needs the one sign lock, that lock is unfair, admission control sheds rather than bounds
successive work, and a post-wrench coordinator can mint requests indefinitely. What bounds the
consequence is the release gate (`DUR-8`). No mechanism that would bound the delay is on the
table; the finding exists so nobody claims one by accident. `BtcPolicy.Progress.f13_starved` and
`BtcPolicy.Progress.f13_postponed` are the history; `BtcPolicy.Progress.latch_within` names what a
bound would take. That bound is conditional and in slots (`DUR-15`): with the deadline driver
granted the sign lock within `B` slots of every instant, and either the comparison true at every
driver sample from slot `t0` to slot `t0 + B` or the time ratchet having read `T` on the armed
node at `t0` under the clamp on the arm bit as it stood before the decision and the driver
comparing at the ratchet (`BtcPolicy.Progress.latch_within_of_read`), the latch is set by slot
`t0 + B + 1`. In this finding's own trace the service premise is false: the schedule grants a
post-wrench coordinator's requests ahead of the driver at every slot. A wall stepped back below
`T` before either enabling form holds is outside the premise. No scheduler mechanism and no change to the ratchet's updates is chosen.
The owner decided on 2026-12-13 to keep the current rule: no bound on the delay is claimed, the
deadline driver keeps its own operating-system thread (`STO-13`), which gives isolation and not
latency, and lock contention measured in runtime tests is recorded as a measurement, never as a
bound. The admitted residual is `DUR-15` in full: unconditional Lockdown at `T` is a statement about
the decision, never about its latency. A flooding coordinator can hold Lockdown off; meanwhile the
armed node releases no new hot partial (`DUR-8`), and authority released before the arm stands.

**F14. OPEN — per-rule authority is a mechanism nobody has yet seen fail.** (`btc-policy-0ip`.)
The reference project counted twelve "same claim, two places, one updated" defects across
twenty review passes; its preimage field list existed in eight places and one correction pass
fixed three files and missed further copies inside two of them. This set is the structural
answer — one requirement per rule, an executable preimage, a citation gate — chosen over
generation from code and over a drift-detecting grep. The residual: the mechanism MUST be
shown to catch a planted contradiction in each of the three historically drifted rules
(`CNF-113`); until it has, it is not known to work.

**F18. OPEN — no external human review has read this system.** (`ADR-0017`, `SEC-40`,
`OPS-68`.) One review, at rollout stage 9, gating the lift of the dust caps; everything up to
three capped mainnet rungs runs with no outside eyes, deliberately. Correlated automated
review is not a substitute.

**F21. OPEN — the coercion procedure needs a human security reviewer and a stranger's dry run.**
(`btc-policy-tv3`; `OPS-18`, `OPS-68`, `OPS-69`.) The section was rewritten repeatedly by
automated review, each round finding a defect the previous fix introduced, several
safety-relevant. It is not to be closed by another automated pass.

**F22. OPEN — end-to-end SILENCE timing has no hard gate.** (`SEC-10`; `btc-policy-c9r`.) The
wall-clock skew between normal and duress ingress is reported as advisory because CI variance
exceeded the effect the gate was meant to detect; the deterministic replacement (`CNF-40`) ends
at handler return and covers neither post-handler fan-out nor arbitrary CPU cost.

**F34. OWNER DECISION — the dust-cap figure.** (`btc-policy-cod`; `OPS-41`, `OPS-56`.) No number
exists anywhere. Constraints: dust-level minimum, aggregate across every live stage vault, an
independent observer before funding, and raising it on a waived stage voids `ADR-0015`.

**F35. OWNER DECISION — per-stage abort criteria, descent rules, and the stage-8 attrition
threshold.** (`btc-policy-cod`; `OPS-56`.) Entirely unwritten; the one worked example is a
stage-8 attrition event returning the ladder to stage 7. The threshold is a live-node count to
be fixed before the run; three live nodes on 3-of-5 is zero margin.

**F36. OWNER DECISION — which second machine verifies the reproducible build, and who holds
the release signing key.** (`btc-policy-oy3`; `OPS-47`.) A CI runner or a second developer box;
and a named key holder with a stated distribution path for the public half. "A signature
nobody can check is decoration."

**F37. OPEN — the authenticated transport mechanism.** (`btc-policy-imb`; `OPS-51`, `MAN-4`,
`NCH-2`.) Onion addresses derived deterministically from node key material, or mTLS; either way
endpoints stay manifest-pinned and endorsed, and clearnet dynamic-IP topologies are unsupported.
Nobody has chosen, and the selection is currently homeless between the runtime work and the
hardening it excludes. The owner decided on 2026-12-13 not to choose yet: a node run before the
choice uses only the loopback endpoints `MAN-4` already requires, and nothing is claimed about
authentication or confidentiality on a real link: `OPS-50` and `OPS-51` are unsupported on such a
run. The mechanism is chosen, with
its own record, before any run on more than one machine.

**F38. OPEN — the read-surface perimeter on real links.** (`OPS-51`, `SEC-20`.) For each of
`/pending`, `/healthz` and `/events`: public, firewalled to the coordinator, or authenticated;
recorded at stage 2 before the nodes are reachable. `/pending` is a spend-activity timing oracle
for any peer holding no keys, ranked when nodes were unreachable on loopback. "Firewalled to
the coordinator" and `OPS-2`'s poll-every-node are compatible only if the ingress reaches all
`n`. The owner decided on 2026-12-13 that nothing a node built under this decision serves is
reachable from outside the machine, whatever has been recorded: its routes stay on loopback
(`API-1`). The choice for each route is recorded before rollout stage 2; `OPS-51` on its own requires
it before the nodes are reachable. The admitted residual:
`SEC-20`'s spend-activity timing channel stays open to whoever can reach `/pending`, which on
loopback is the local machine only.

**F39. OPEN — the per-link partition attack on real links.** (`DUR-15`, `OPS-51`.) Arming one
node while an unfrozen quorum remains was accepted with every link on one box; on real links it
is live attack surface. Re-accept with a written argument, add a mechanism, or change the
release-gate analysis; none is preferred in the record. The owner decided on 2026-12-13 to keep
the acceptance for links on one machine, where `DUR-35` places such an adversary out of model, and
to redo the analysis before real links, as `OPS-51` requires; the choice among the three courses
above is made then. The admitted residual: if the attack happened on one machine, any pending spend,
admitted before or after the duress entry, whose partial an unarmed node releases before a holder
decision arms it could finalize; each was metered by the Hot budget when admitted, which does not
bound the total that finalizes this way (`DUR-34`); `BtcPolicy.Exhibits.Cohort.undelivered_cohort_releases` shows such a
release in the formal model. Real links stay unsupported until that re-analysis is done.

**F40. OPEN — how a sealed image reaches a host that has no SSH, and its format.**
(`btc-policy-nwd`; `OPS-53`.) The image's contents and prohibitions are specified; the delivery
mechanism, the image type, and how a provider console is used at provisioning time without
becoming an administrative path are not.

**F41. OWNER DECISION — which rollout stages use real third-party recovery holders.**
(`OPS-58`.) Real holders throughout, test keys throughout, or real from a named stage. With
test keys throughout, Recovery from cold artifacts is never exercised under the real custody
arrangement before the alpha.

**F42. OWNER DECISION — the recovery-holder availability drill cadence.** (`btc-policy-34m`;
`OPS-60`.) A stated cadence with no value; the only reasoning on record is that three years
untouched is a guess.

**F43. OWNER DECISION — what the public alpha ships.** (`btc-policy-f6y`; `OPS-70`.) Contents,
support commitment and warning text.

**F45. OPEN — alert delivery when the channel is down, and whether the recovery-key alert needs
a coordinator-independent path.** (`btc-policy-2oz`; `OPR-60`, `OPR-61`.) Coordinator-pull
suppression is accepted for the wrench case; the reasoning does not extend to
`RECOVERY_PATH_SPEND`, which fires when nothing else is wrong. If an independent path is
wanted it is a design question to raise, not to implement silently; and what the program does
when its notification channel is down must be stated.

**F46. OWNER DECISION — the numeric refresh safety margin.** (`btc-policy-msj`; `OPS-6`,
`OPR-63`.) Decided only that it is a fraction of the vault's own timelock, never a day count.

**F47. OPEN — the Lockdown latch write on a runtime worker.** (`btc-policy-wqd`; `STO-9`,
`STO-4`.) The extended-attribute write plus sync on the post-await poison path runs on a runtime
worker: blocking I/O, not a lock, on the poison path only. Accept explicitly as a documented
exception, or move it with the rest. The owner decided on 2026-12-13 that a node built under this
decision runs every path that forces the latch on a thread that is not a shared runtime worker:
inside the dedicated blocking sections rule (2) of `STO-9` already requires, or on the deadline
driver's own thread (`STO-13`). Such a node meets `STO-9` as written and needs no exception, so no
text changes, and the finding stays open for a design that runs the write on a runtime worker; if
some path cannot be arranged that way, the question returns for it. The admitted residual: the
write blocks the thread that performs it for the length of the sync, and a failed write leaves only
the in-memory latch, which `STO-4` already accepts.

**F49. OPEN — how a finalize retry proves a stale staging directory is orphaned.**
(`btc-policy-sq7`; `MAN-32`, `OPR-80`.) A process id in the name is not proof, because ids are
reused; the reference discloses the residue and tells the operator to inspect it. The
mechanism — a token, a lock file, or the chosen equivalent — is open; treating pid existence
alone as proof is ruled out.

**F69. OPEN — an immature coinbase paying the vault script can hold off the Spend for 99 blocks.**
(`OPR-33`, `OPR-38`, `WTC-6`, `DUR-22`.) A miner can pay the vault script from a coinbase
without any vault authorization. `DUR-22` counts it in every node's denominator. Until it has
100 confirmations the composer leaves it out of a spend, its Escape and `clawback --all`, never
selects it for refresh, and refuses a claw-back that names it (`OPR-33`), counting it only in
`OPR-38`'s second coverage check, `sweep × 100 ≥ (total_in + I) × escape_coverage_pct`. A
coinbase that check absorbs changes nothing. A larger one refuses the Spend, and the duress arm
that rides on it, until tip height `h + 99` for a coinbase confirmed at height `h`: 99 blocks, as
measured on a regtest backend, where a spend of the coinbase was refused as premature at 1, 98
and 99 confirmations and not at 100. Claw-back and refresh over other coins are unaffected, and
funds remain under vault and Recovery authority; what is lost is the Spend for that period,
inside the miner denial of `SEC-54` row 15. It is not `F1`: no parent is large and nothing is
fragmented, and waiting cures it. The wallet path's default listing left the coin out through 100
confirmations while the cold scan returned it, which `WTC-6` now closes by rule and `CNF-154`
checks. Open: whether a deployment needs anything beyond waiting. The composer's maturity rules are
modelled in `BtcPolicy.Coinbase` (`docs/research/proof-boundaries.md`, section 15); no theorem
says that waiting is an adequate response.

**F70. SCOPED RESOLUTION — a retained Escape can suppress a later Spend's Escape.** The
retained rule in `DUR-22` distinguishes conflicting families from co-confirmable families. If
an exact node-authorized hot parent conflicts with every variant of the old family, the later
Escape can cover the change immediately, provided the checked view, grounded values and other
fire gates permit it. A confirmed parent or a vault-authorized resident parent can supply that
evidence. This is signer accounting; `F2` remains open.

An ordinary claw-back matching an old envelope permanently records authority. It can keep
that floor counted or restore it after retirement even when the candidate has been pruned.
For an old 1,000,000-sat input and a later unrelated 500,000-sat deposit, the retained floor
can remain 1,500,000 sats, so delivery of 499,000 sats fails at 95 percent. This assumes both
records are complete and compatible, the matching claw-back has authorized authority and
the current view has only that new deposit. `STO-7` sets independent lifetime ceilings and
bounds the proof work. `STO-7` says “A later refusal keeps the committed charge even when its
originating check is ineligible for replay.” Under `SEC-21`'s “remaining lifetime history
through fresh pin-less requests” conditions, an authenticated coordinator with previously
user-signed Escape, ordinary Clawback or Refresh material can exhaust capacity with a
still-valid changed expiry or admissible padding. Where admission and preflight allow it,
earlier nonempty vault transactions, including a signed Hot Spend or an Escape with vault
change, can commit history once every principal input's valid user signature is verified.
Later role, class or other policy checks can still refuse signing. At capacity the fresh miss
refuses at the applicable history reservation. Earlier exact replays and older authorized rows
remain subject to their own gates, and Lockdown continues under its existing conditions. `STO-7`
says “There is no same-wallet history reset.” Online nodes alone supply no emergency quorum
if too few can admit new history. `OPS-30`'s sweep and actual funding, or `OPS-26`'s “2 of the 3
recovery keys after each coin's relative timelock matures”, still govern those exits. No theorem
gives a minimum operating life or proves this federation exhaustion and recovery scenario.

`SEC-21` gives the corresponding three-of-five example with two eligible shares. With the
same tip and selected records, local exposure or different retirement timing can prevent a
common Escape from reaching quorum. The older denominator already varied with local selection
and mempool observations.

The same-node claim in `DUR-28` is limited to automatic authorization of members of the
first complete checked cohort. Late material, authority from different nodes, and mixed
ordinary claw-back and automatic authority can yield two transactions on one branch. The
ordinary claw-back can deliver at `POL-12`'s cap. The new storage, timing and PIN-work
obligations of `STO-7` and `DUR-36` remain open at production level. The linked retirement
proof relies on the `WTC-10` coherent-view contract and the permanent prefix premise in
`DUR-22`.

## Withdrawn findings

Never reused. Listed so an older citation still resolves.

| Finding | Was | Why it went |
|---|---|---|
| `F5` | The federation is not independent and the transport is loopback | Implementation status; the design is `OPS-50`–`OPS-52` and the open mechanism is `F37` |
| `F6` | The harness was blind to a mixed hot-plus-escape spend | Implementation status; the prohibition is `DEF-15` and the item is `CNF-22` |
| `F7` | One harness scenario was load-sensitive | Implementation status; the rules are `CNF-4` and `CNF-112` |
| `F10` | The operator program was incomplete | Implementation status; the program is `17-operator-program.md` |
| `F11` | Alerts reached no human and maturity was unmonitored | Implementation status; `OPR-60`–`OPR-64` |
| `F12` | The recovery timelock was frozen at 180 days | Decided: per-vault with no hard floor, `CHN-4`, `OPR-78` |
| `F16` | `n ≤ 15` was not machine-checked | Decided: enforced by the template parser, `CHN-2` |
| `F17` | The ceremony's parent namespace was substitutable | Decided: validated and refused, `MAN-40` |
| `F19` | The two most severe residuals were mitigated by documents, not code | Implementation status; the mitigations are `OPS-47`, `OPS-54`, `OPR-31` and the residual stays `SEC-42` |
| `F20` | Supply chain was defended by policy, not tooling | Implementation status; `OPS-47` |
| `F23`–`F31` | Defects closed in the reference implementation | Implementation history; each is a prohibition in `14-known-defects.md` |
| `F15` | the refresh bounds are sealed; the PIN attempt budget is node-local by decision. | Corrected at `ADR-0018`, `MAN-2`, `MAN-27`; [archived narrative](docs/archive/closed-findings.md) |
| `F32` | incompatible rules and ineffective checks: admission accounting read as a completion-loss guarantee, an expiry predicate that selected live entries, and a gate that checked copied constants. | Corrected at `POL-20`, `ADR-0014`, `SPN-42`, `CHN-20`, `MAN-17`, `MAN-39`, `CHN-25`, `SPN-21`, `SPN-23`, `ADR-0013`; [archived narrative](docs/archive/closed-findings.md) |
| `F33` | conflicting implementer contracts across replay, settlement, the release cursor, signing groups and response rules. | Corrected at `SPN-23`, `SPN-24`, `SPN-33`, `SPN-38`, `CHN-22`, `CHN-23`, `WIR-6`, `NCH-24`, `API-3`, `WIR-1`; [archived narrative](docs/archive/closed-findings.md) |
| `F44` | whether the residual of an escape-class pair gets a fee ladder. | Corrected at `ADR-0022`, `CHN-35`; [archived narrative](docs/archive/closed-findings.md) |
| `F48` | whether a node accepts a `/sign` PSBT whose inputs carry no full previous transaction. | Decided: absence is accepted subject to the other checks; a PSBT carrying a `non_witness_utxo` fails decode at its request kind's existing decode step with the existing HTTP 400, and the operator program strips the field from every wire PSBT it sends. `SPN-8`, `SPN-5`, `API-5`, `SPN-43`, `SPN-50`, `NCH-27`, `OPR-65`, `BtcPolicy.Feasibility.currentParentRule` |
| `F50` | values that existed only as a library's behaviour, with no bytes or rule of their own. | Corrected at `CHN-34`, `SPN-38`, `SPN-9`, `API-21`, `WIR-11`, `MAN-2`, `NCH-11`, `WTC-2`, `DUR-10`, `ADR-0020`; [archived narrative](docs/archive/closed-findings.md) |
| `F51` | `SPN-38`'s cap anchored on the cursor, so a candidate whose lowest admissible rung sat above the cursor released nothing, forever; and two interop splits. | Corrected at `SPN-38`, `SPN-47`, `CHN-34`, `DUR-30`, `MAN-2`, `WIR-1`; [archived narrative](docs/archive/closed-findings.md) |
| `F52` | the refresh interval is read from the chain, not from a node's own log. | Corrected at `SPN-46`, `ADR-0019`, `BtcPolicy.RefreshAge.alternation`; [archived narrative](docs/archive/closed-findings.md) |
| `F53` | the refresh fee cap changed from relative to absolute with no record. | Corrected at `SPN-47`, `ADR-0018`; [archived narrative](docs/archive/closed-findings.md) |
| `F54` | defects in `ADR-0019` and `ADR-0020`, among them a refresh bump that could not fire, an unbounded refresh fan-out, and an Escape fireable once any other Carrier armed. | Corrected at `WTC-25`, `SPN-43`, `SPN-44`, `CHN-30`, `DUR-10`, `DUR-20`, `DUR-22`; [archived narrative](docs/archive/closed-findings.md) |
| `F55` | whether the duress claw-back residual is meant to fire at all. | Corrected at `ADR-0022`, `CHN-35`, `SPN-50`; [archived narrative](docs/archive/closed-findings.md) |
| `F56` | the operator program described rules that `ADR-0018` to `ADR-0020` had replaced. | Corrected at `CHN-1`, `CHN-4`, `OPR-15`, `OPR-33`, `OPR-51`, `OPR-65`, `DUR-22`, `MAN-35`; [archived narrative](docs/archive/closed-findings.md) |
| `F57` | the claw-back's one-shot burn argument was false, since with change the burn repeats every block, and the escape-class retirement was incomplete. | Corrected at `CHN-35`, `SPN-50`, `SPN-33`, `NCH-21`, `API-24`, `SEC-54`; [archived narrative](docs/archive/closed-findings.md) |
| `F58` | `CNF-47` asked for a theorem `DUR-14` does not hold. | Corrected at `DUR-14`, `BtcPolicy.Deadline.shrink_le_max`, `BtcPolicy.Deadline.shrink_le_of_now_le`; [archived narrative](docs/archive/closed-findings.md) |
| `F59` | `DUR-22` claimed one denominator fixed across every pass; the load-bearing property is a floor, and the single-sweep guarantee is per node. | Corrected at `DUR-22`, `SEC-21`, `ADR-0020`, `BtcPolicy.Coverage`; [archived narrative](docs/archive/closed-findings.md) |
| `F60` | a backward wall step after a holder decision put the effective sample below the `T` that decision wrote, or back inside a hot window the node had passed, so a fire pass leaked the PIN class before `T`. | Corrected at `DUR-7`, `SPN-38`, `SPN-39`, `SPN-30`, `DOM-24`, `CNF-152`, `ADR-0026`, `BtcPolicy.Kernel.advanceRatchet`, `BtcPolicy.Kernel.closeSample`, `BtcPolicy.Silence.silence`; [archived narrative](docs/archive/closed-findings.md) |
| `F61` | `POL-20`'s cohort was stated over one interval the federation does not have, and `DOM-24` gave the HotClock a different origin from its two owners. | Corrected at `POL-20`, `DOM-24`, `BtcPolicy.Ledger.bridge`; [archived narrative](docs/archive/closed-findings.md) |
| `F62` | a released Hot reservation could be resurrected by a backward wall step, putting a ledger above the cap. | Corrected at `POL-19`, `POL-16`, `POL-18`, `SPN-29`, `ADR-0026`, `BtcPolicy.Ledger.liveSum_le_cap`, `BtcPolicy.Ledger.released_never_due`; [archived narrative](docs/archive/closed-findings.md) |
| `F63` | the Hot budget's accounting unit was stated three ways, and `ADR-0014`'s non-netting argument was applied to a re-quote of one transaction, which cannot confirm twice. | Decided: the commitment stays the unit, booked in full per commitment. Corrected at `POL-16`, `POL-18`, `ADR-0014`; [archived narrative](docs/archive/closed-findings.md) |
| `F64` | a later holder decision rewrote `T` on an armed node, and writing the computed value alone could grow it. | Corrected at `DUR-13`, `DUR-14`, `DUR-20`, `CNF-47`, `ADR-0020`, `ADR-0026`, `BtcPolicy.Kernel.writtenDeadline`, `BtcPolicy.Kernel.holderDecision_bounds_T`; [archived narrative](docs/archive/closed-findings.md) |
| `F65` | a receipt named no sender, so a duplicate relay counted twice, and the package test read world-level availability, so a node could assemble from partials it never received; both corrected. The exposure key names no recipient, and that half is deliberate. | Corrected at `BtcPolicy.Kernel.receipt`, `BtcPolicy.Kernel.exposedQuorum`, `BtcPolicy.Kernel.packageAccepted`; [archived narrative](docs/archive/closed-findings.md) |
| `F66` | a compromised node release can leave PIN history for a later coercer on an otherwise honest coordinator. | Corrected at `SEC-10`, `OVR-13`, `DOM-2`, `DUR-1`, `SEC-54`, `OPS-30`, `OPR-66`, `OPS-2`, `OPR-52`, `OPR-60`, `OPR-8`, `CNF-122`, `CNF-130`, `ADR-0021`; [archived narrative](docs/archive/closed-findings.md) |
| `F67` | the network trust source without a manifest was unspecified. | Decided: record the network next to the descriptor in its backup; no-manifest balance, maturity reporting and recovery take it from there and check backend identity, refusing a missing or unsupported network and a backend mismatch. `OPS-23`, `OPR-74`, `WTC-3`, `MAN-14`, `MAN-29`, `MAN-33`; `ADR-0029` |
| `F68` | a coercer holding the coordinator could make Lockdown due at a moment it chose, through an old ordinary record, a replay of an old hot spend after the arm, or an old hot spend whose window shut unfired at the first arm. | Corrected at `DUR-13`, `DUR-14`, `DUR-7`, `SPN-23`, `SPN-32`, `SEC-37`, `CNF-47`, `ADR-0028`, `BtcPolicy.Kernel.decisionStart`, `BtcPolicy.Kernel.inHotDomain`, `BtcPolicy.Kernel.shrinkTarget`; [archived narrative](docs/archive/closed-findings.md) |
