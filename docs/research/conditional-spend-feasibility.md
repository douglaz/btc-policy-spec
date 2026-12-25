The original analysis below assumed that nodes accept requests that omit full previous
transactions; its comparison of F48 options 1/2 is historical, not a current choice.
For stripped output, [OPR-46](../../17-operator-program.md) says
“Every `non_witness_utxo` is stripped from the WIRE PSBTs after verification”; options
1/2 therefore have no difference in parent admission. Supplied-parent handling still
differs: ignoring a supplied parent and verifying it are different rules. Option 3
refuses omission: `Feasibility.refuse_refuses_composed` rejects every stripped composed
request. Carrying parents instead can exceed body limits, as
`Exhibits.Feasibility.f48_moves_the_verdict` demonstrates. The
[owner's F48 decision](f48-node-prevtx-decision.md#decided-formatdecode-form) now forbids
parents at existing node-request decode steps, made normative at `SPN-8` on 2026-12-02.
The absent-parent feasibility conclusions under their stated model premises are unchanged;
no production or supplied-parent theorem is gained.
This record starts no consolidation work and amends no earlier record.

## What the evidence establishes

[The feasibility record](proof-boundaries.md#9-fast-exit-feasibility) separates
discovery, bounded existence and current construction. Discovery must obtain coins,
parents and authorization evidence within a coherent bounded view. Existence asks
whether some request fits. Construction asks whether the specified composer builds
one. Evidence for one is not evidence for all three.

`Feasibility` requests are abstract Escape requests. Primary Spend classification,
complete group policy, exact PSBT framing and base64 expansion are not modeled;
ladder modeling counts PSBTs without proving its complete shape. These examples
are not a production ceremony theorem, optimizer or universal fast-exit guarantee.
The assumed 400-byte per-input per-PSBT costs and 620-input capacity are model
figures, not production measurements. The exhibits assume 2-of-3, one P2WSH output,
primary and Escape on the wire, and a 1 sat/vB floor unless stated otherwise.

In [Feasibility.CountOnly](../../tools/formal/BtcPolicy/Feasibility.lean), for
every nonempty outpoint list `r` whose valued coins are a sublist of `s.read`,
`wireOk && ancestryOk && boundOk = true` must be equivalent to
`r.length ≤ N` and every selected coin passing `usable`. This is an assumption,
not a property of arbitrary inventories. `feasible_iff_best` additionally requires
`denominator = .restoreAll`, `external = .countedWhenSpent`, ascending read
outpoints, book values agreeing with every read coin, positive total and positive
coverage percentage. Only then does the best usable value at some count through
`N`, less that count's floor fee, characterize existence against the whole total.

`countOnly_of_slack` supplies that assumption for stripped requests when the parent
rule is not refusal, `vsizeOf N ≤ vsizeCap < vsizeOf (N + 1)`, shell plus
`N × psbts × perInput` fits the body, adding envelope fits the message, every read
parent exists and has bytes at most `m`, `N × inputMaps × m ≤ retainedCap`, and
every read coin's creator is absent from the mempool.

`compose_bounded` requires a non-refusal parent rule, `.restoreAll`,
`.countedWhenSpent`, ascending confirmed outpoints, agreement between book and
confirmed values, `Sweep.additions s.A s.b = []`, every confirmed coin's creator
absent from the mempool, and `composeEvery lim txid s = .ok q`. Its conclusion
is that this abstract `q` is bounded. Neither converse nor production completion
follows.

## F1: confirmed value can exceed construction or existence bounds

`OPR-33` once said “there is no coin selection and no omission.” The Spend now
selects under [OPR-83](../../17-operator-program.md). [DUR-22](../../05-duress-and-lockdown.md) says “What the coordinator
composes over (`OPR-33`) never changes this denominator.” Selection can change
the numerator and costs, never discard deposits from the denominator.

| State | Bound and stage | Does another selection help? | Evidence and limit |
| --- | --- | --- | --- |
| A normal bounded confirmed state fits. | Retention, preflight vsize and wire bounds pass. | Selection is unnecessary if the whole request covers. | `feasible_constructed` validates the abstract construction under its premises. |
| Many confirmed outputs accumulate. | The modeled vsize capacity binds at composition. | Sometimes: 620 of 1 213 equal coins cover the unchanged total. | `fragments_feasible_below` proves existence, not current selection. |
| A signer parent is large. | Retained full-parent bytes bind before retention. | Sometimes multiplicity falls enough; size alone is insufficient to refute existence. | `one_large_parent_composes` contrasts with `toxic_infeasible`. |
| A bounded selection exists but the all-input candidate refuses. | Whole-inventory vsize preflight fails. | Yes: one valuable coin covers with dust still counted, a candidate `OPR-83` tests. | `dust_stops_composer_only` has 621 dust coins beside that coin, against the all-input composer only. |
| No bounded request exists. | Retention or vsize and whole-denominator coverage conflict. | No selection can repair the state. | `toxic_infeasible` and `fragments_infeasible` quantify over every request. |

For a concrete example, [the existing toxic fixture](../../tools/formal/BtcPolicy/Exhibits/Feasibility.lean)
uses sixteen outputs worth 100 000 sat each from one parent. `huge` has
1 000 base bytes and 3 980 000 witness bytes; `huge_in_domain` establishes
the assumed consensus domain and space for the outputs. The denominator remains
1 600 000 sat. Eight inputs retain `8 × 2 × 3 981 000 = 63 696 000` bytes;
nine retain 71 658 000 bytes, exceeding 64 MiB, or 67 108 864 bytes.
The projection uses candidate multiplicity and both input maps. Eight inputs
provide only 800 000 sat before fees, half the denominator, below the model's
greater-than-half coverage floor. More inputs fail retention. Stripping wire
parents changes neither calculation. The existing `toxic_infeasible` establishes
the universal refusal under its model assumptions; these arithmetic steps are
not measurements or a new proof about production encoding.

F1 therefore has both construction-only failures and states without bounded
requests. Discovering every confirmed output does not cure either bound. A large
parent with sufficiently few selected outputs need not be toxic; missing signer
parents remain a separate refusal, even when wire admission accepts omission.

| Proposal | Layer it could improve | Remaining refusal or conflict |
| --- | --- | --- |
| Declare an unsupported-state boundary. | It makes discovery and construction refusals intelligible. | It creates no request in an infeasible state and needs an explicit supported-state promise. |
| Add bounded selection. | It improves construction where its search finds a covering set. | Adopted as `OPR-83` with the budgets of `OPR-84` (`bps-xmq1.9`, comments 380 to 382); skipped coins still count, and the search can miss a set that exists. |
| Constrain supported topology. | It could improve existence within a maintained domain and simplify discovery. | External deposits still enter coverage; topology cannot exclude them by wish. |
| Revise the proof carrier. | It could improve retention or wire feasibility and construction. | `CHN-22` requires a “full previous transaction”; replacing it needs an owner decision. |

The [composed-shape rule](../../02-onchain-contract.md) specifies “the destination
plus one mandatory vault-change output”; a two-change proposal conflicts with
that shape and needs an owner decision. [ADR-0022, decision 3](../adr/) says
“No minimum input count and no disjointness: a one-coin vault claws back its one
coin”. Its consolidation resolution stays closed. Reintroducing a disjoint-reserve
requirement as a claw-back prerequisite conflicts with that decision and needs an
owner decision; no such amendment is drafted here. `selection_ideas_compared`
also defeats treating every-coin, prefix or largest-first selection as a universal
optimizer. All alternatives remain proposals.

## F2: authorization and a bounded view are separate obligations

[OPR-34](../../17-operator-program.md) requires refusal of the “WHOLE inventory”
outside the `OPR-39` Spend case. That case must “prove authorization from the vault-spend
ancestry — never merely from a script paying the vault”. Its one-parent bound governs
composer construction. `DUR-22` still owns the independent node floor.

The composer's parent proof and a node's accepted set have separate purposes. `SEC-9`
says “The `WTC-24` ancestry walk for Hot runs at assembly under `SPN-39`, after share
release can already have occurred.” Current direct prevout evidence permits the node to
reach its ordinary release gate without proving local parent acceptance. A valid quorum
can still finalize the exact authorized transaction independently of that node.

| State | Discovery and current construction | Conditional existence |
| --- | --- | --- |
| A prior Spend remains resident. | One verified parent over every mature root that read null, with a positive same-tip unspent leaf, qualifies; its change is required, and other mature coins read live are optional under `OPR-83`. | `prior_spend_composer_refuses` and `confirmed_only_undercovers` cover the separate confirmed path. |
| Authorized ancestry is shallow. | One resident parent is admitted; several parents and chains remain open. | `shallow_chain_feasible` fits 24 candidate ancestors in the abstraction. |
| Ancestry is deep or unavailable. | Missing evidence refuses; depth cannot be solved by inventing authorization. | `deep_chain_infeasible` rejects every request at its state; unavailable signer parents independently obstruct bounded requests. |
| The view moves or the parent later disappears. | `OPR-39` admits a fresh bracket for a positive leaf tip mismatch under the shared `OPR-82` limit. A null leaf or absent spender stays terminal. | An old verdict proves no later existence or construction guarantee. |

[WTC-24](../../10-watchtower-and-chain.md) says “more than 24 distinct ancestors
is an error” and “Every parent MUST be resolved against ONE mempool snapshot”.
The deep fixture's tail has 24 ancestors while a candidate spending it has 25.
Its remaining confirmed value cannot cover the full denominator. Removing that
tail from selection therefore cannot help. Changed membership does not revoke
already authorized bytes: OPR-34 warns that “eviction does not prove the
already-authorized bytes cannot return”.

The one-parent view uses `OPR-32`'s targeted `gettxspendingprevout` as its tenth method and
`OPR-39`'s positive leaf read to tie the verified parent to the complete scan. A failed
bracket gives none of its evidence to a retry. The closed method list still excludes a generic
wallet or full mempool download. The watch keeps one output, whose null is inconclusive
(`OPR-51`). The same proof can supply a named claw-back leaf (`OPR-68`). The
authorization record retains ordered outpoints for Spend and claw-back (`OPR-54`).
The fee bump needs the leaf to have confirmed, a new complete scan and null reads
of the exact recorded inputs (`OPR-69`). Bounded selection is `OPR-83` and its budgets
are `OPR-84`. The exhibits in
`BtcPolicy.Exhibits.ComposerView` check the accepted observation, refusal boundaries and
shared retry limit. They do not prove backend atomicity or a later node verdict.

## Bounds and preserved authority

The ledger names the enforcing owners; equality behavior follows their quoted
contracts, rather than a new threshold policy.

| Resource and unit | Owner and enforcement stage | Failure and evidence |
| --- | --- | --- |
| Signer parents use retained bytes. | OPR-35 says “at most 64 MiB, equality passing”, before retention. | Multiplicity can refuse locally; `toxic_infeasible` exhibits this. |
| Finalized size uses vB. | OPR-35 says “at most 100 000 vB”, at zero-amount preflight. | Composition refuses before candidate reads; `vsize_capacity` is model evidence. |
| Raw JSON uses bytes. | [API-4](../../07-node-api.md) says “larger than 1 048 576 bytes”, before decoding. | Node failure is HTTP 413. |
| Encoded envelopes use bytes. | API-6 checks authenticated `max_msg_bytes`; [NCH-10](../../06-node-channel.md) says “The envelope body is bounded by `max_msg_bytes`”. | Node failure is HTTP 400; `ladder_lowers_capacity` uses assumed encoding costs. |
| Peer load uses authenticated envelopes per window. | NCH-15 specifies a “rolling quota” and “no fairness”. | `RATE_LIMITED` is not a delivery-time guarantee. |
| Ancestry work uses distinct ancestors. | WTC-24 bounds validation before assembly. | Deep ancestry refuses; proposed discovery byte/call/retry budgets remain unselected. |

OPR-46 separately requires a pre-PIN “worst-case request shell” and says “the
actual request is rechecked before ingress”. Its local typed refusal precedes
the node failures above; neither successful preflight nor spare quota proves
relay or confirmation.

The feasibility exhibits below use the historical restore-all signer denominator.
The retained-accounting amendment proposes signer-side compatibility, retirement and
grounding under DUR-22. It preserves counted-input precedence and the independent live-vault
read. A smaller composer selection alone supplies no evidence for excluding a skipped coin
from that read. The wider composer discovery scope remains open. See the
[retained-floor design scope](milestone-3-decision-register.md#findings-evidence-and-completion).
[SPN-25](../../04-spend-lifecycle.md) requires confirmed prevout script and value
“to equal the chain's”; no proposal substitutes script equality for backend truth.
CHN-11 retains `SIGHASH_ALL`. CHN-23 requires “validate a request's complete
transaction group and build every sighash before signing any”, with the pair
over “the same non-empty coin set”. CHN-16's “same ordered input set” and rung
shape remain obligations. OPR-35's bounds remain “refused BEFORE allocation”.

Topology changes must rebind the watched output: OPR-51 currently watches
“output 1 of the primary — its vault change”. SPN-32 requires registration
“as one **pair** in the candidate registry atomically”. Neither watch identity
nor atomic registration can be left behind by a shape change.

## Existing evidence and the scope decision

| Fixture identifiers in `Exhibits.Feasibility` | Purpose and limit |
| --- | --- |
| `dust_stops_composer_only`, `fragments_feasible_below` | They distinguish bounded existence from whole-inventory construction. |
| `fragments_infeasible`, `toxic_infeasible`, `missing_parent_infeasible` | They refute every bounded request within their modeled states. |
| `prior_spend_composer_refuses`, `confirmed_only_undercovers` | They expose authorized-change coverage and construction refusal. |
| `shallow_chain_feasible`, `deep_chain_infeasible` | They bracket candidate ancestry, without defining discovery. |
| `f48_moves_the_verdict`, `armed_no_fast_exit` | They show conditional parent admission and one armed failure, respectively; the latter is not universal infeasibility. |

[F69](../../16-open-findings.md) remains separate: its maturity rule concerns
chain height, with OPR-38 naming “`h + 99`”. Waiting has no finite real-time
recovery promise, nor does maturity promise that other bounds pass.

The [decision register](milestone-3-decision-register.md#recorded-authority) records the
later direct owner answers on `bps-xmq1.9`, comment 364. For F1, “follow rec” on
2026-11-24 authorizes supported-state documentation plus bounded-selection design,
strengthening comment 360. OPR-33 is reopened for design only; skipped coins still count
and DUR-22 is unchanged by that authorization. No algorithm, topology, proof carrier,
amendment or implementation is chosen.

For F2, the owner's exact answer of 2026-11-24 is “We should review this limitation of
unconfirmed coins. Call a panel to design support for it”. The one-spend-in-flight limit
is not accepted. The register owns the split design-panel record; neither design was
chosen. The owner's “yes” of 2026-11-25 authorizes retained-floor design first and parks
the prior unconfirmed-value discovery choice. ADR-0020 decision 1 is reopened for design
only, with the constraint that two Escapes must not drain the vault between them; the
conditional panel result must return to the owner before anything changes. F1 and F2
next work therefore cannot be treated as wholly independent.

`bps-2egj` owns the confirmed sequential-Spend availability defect and its full history;
the register carries the compact example and scope. It is recorded on the bead pending
later authorized normative work, not added to `16-open-findings.md` here. The existing
positive and negative exhibits retain their stated premises; a selected-alone feasibility
exhibit does not prove sequential lifecycle success while an old Escape record counts.
The retained-accounting amendment is proposed for owner reading and concerns the signer.
F48's owner decision is recorded above, and the composer discovery and admission choice
remains open.
