# 17 — The operator program

The coordinator-side program an Operator runs: what it may and may not do, how it loads a
sealed vault, the user-signer seam that a hardware device replaces, the composer and its
read-only chain view, and each command — `spend`, `clawback`, `refresh`, `status`, `pending`,
`receive`, `balance`, `recover`, `rotate` — with its delivery and watch semantics. Node
behaviour is cited, never restated. Nothing here is interoperability-critical except what it
sends on the wire (`08-wire-contract.md`); the rest is what a coordinator must do to be safe
to hold the user key and hear the PIN.

## Program-wide

**OPR-1** The operator program is the coordinator (`DOM-3`). It composes transactions,
operates the user key, authenticates its requests to the federation, and pulls from the node
read surfaces. It MUST NOT combine partial signatures, finalize, or broadcast; no broadcast
call MAY be reachable from any production path rooted at a spend, clawback or refresh command
(`OVR-2`). Recovery is the one command that legitimately broadcasts (`OPR-75`).

**OPR-2** No HTTP response from a node is success, quorum proof, or proof that the exact
request was delivered. A command reports success only after its own chain backend observes
the node-side broadcast (`OPR-51`: "Success is a non-null result matching both that output's
composed value and script"); refresh requires `OPR-65`'s "every batch partitioned from the accepted
pass was sent and observed". The exception is `OPR-65`'s successful refresh no-op:
"If no coin is eligible after successful whole-inventory validation, refresh MUST send nothing
and write no authorization."

**OPR-3** Every secret path is an explicit argument with no default, adjacent-file, environment
or argv fallback. No secret byte MAY appear in `argv`, the environment, logs or CI artifacts.
The non-secret artifact directory and the coordinator credential are two separate arguments;
the credential is never formed by joining a name onto the artifact directory (`OPR-14`).

**OPR-4** Exit status is exactly: `0` — the command's own chain backend observed the exact
expected effect (for refresh, `OPR-65` requires "every batch partitioned from the accepted pass was
sent and observed"), or refresh completed `OPR-65`'s no-op ("reports on stdout that nothing is
eligible, with the held-back count, and exits `0`"); `2` — grammar or usage error; `1` — a
local refusal, an attributable no-delivery, or an inconclusive watch. A preview and an
exact-success report go to stdout; prompts, warnings, refusals, the definite-no-delivery report
and every inconclusive report go to stderr. Evidence exhaustion follows `OPR-82`: "Exhaustion
is a local refusal with exit `1`, not an inconclusive watch." Every write is checked and every
stream flushed; an unchecked write is a defect.

**OPR-5** Argument parsing MUST use the operating system's argument vector and preserve paths
as opaque OS strings. A non-UTF-8 name, a malformed socket or an unparseable scalar exits `2`
rather than crashing. IPv4 sockets are `IP:PORT`, IPv6 `[IP]:PORT`. Unknown, duplicated,
value-less or trailing positional arguments are usage errors. `<command> --help` writes the
grammar to stdout and exits `0` BEFORE any file or network access; a no-argument or
unknown-command invocation writes a synopsis to stderr and exits `2`.

**OPR-6** Confirmation text, the PIN and a node preimage MUST be read through one direct,
unbuffered file-descriptor reader, one byte at a time, wiping scratch on every exit path: no
buffered reader, no locked-stdin handle, no prefetch past the terminator into a non-zeroizing
owner. Echo control applies only when the descriptor is a terminal. The reader performs
exact-cap lookahead: only a newline or end of input is admissible at the cap, and cap+1
refuses rather than authenticating the prefix. Prompting order is echo off, checked prompt
write and flush, direct read, checked restore. No secret byte MAY be echoed before the guard
exists, and a failed UTF-8 conversion MUST recover the bytes into a zeroizing owner.

**OPR-7** A terminal-restore failure, or an empty PIN on the one command that reads a PIN
(`spend`), terminates the command before the
coordinator credential is opened, before the request or nonce is constructed, before any
node's PIN attempt budget is consumed, and before `/sign`. The read-only composition RPCs and
the user signature have by then already happened. Destructor-based restoration is only the
unwind fallback; a signal that kills the process may prevent it, and the documented recovery
is a terminal reset.

**OPR-8** Diagnostics MUST NOT reflect peer-chosen bytes, except for the closed refusal code
as treated below and the validated fault-list rendering permitted in the next paragraph.
A node's refusal `check` and `detail`
MUST NOT be retained or printed — a hostile node can echo the plaintext PIN into them
(`API-16`: "a hostile node could echo the PIN into them"); only the closed refusal code is
retained, and the explanation beside it is locally authored. A chain backend can place a chosen
64-hex string in a syntactically valid txid, block hash or outpoint, so those identifiers are
redacted from diagnostics too.

The operator program MAY render a fault list validated under `API-16` only on a live interactive
terminal, in locally authored words attributed to the node, beside its own evaluation of the same
items where it can compute one. It MUST suppress the list when the output receiving it is not a
terminal. It MUST NOT write the list or any comparison derived from it to logs, artifacts or
persisted state. No other peer-chosen bytes gain permission to be printed or retained.
Refusal-code retention is subject to `OPR-66`'s retirement rule: "MUST delete everything the
program persisted from the predecessor's nodes".

**OPR-9** A locally authored explanation MUST NOT imply a remedy the program cannot justify.
`PSBT_INCONSISTENT` is a broad adjudication: it MUST NOT say "recompose", MUST NOT imply
retry safety, and MUST NOT repeat a peer's `check`. `EXPIRY_TOO_SHORT` and
`COMMITMENT_EXPIRED` MUST NOT be reported as one peer stating a federation-wide setting.

The never-act rule: the program MUST NOT read a fault list or a comparison derived from it to
decide what it sends, retries, recomposes, selects, or reports as the command outcome or exit
status. A validated node assertion may still be a lie; `SEC-9` includes "`t − 1` compromised peers".
Optional terminal diagnostics are separate from the outcome report. An absent, malformed or
valid list MUST NOT alter delivery, watch or retry behavior. In particular, diagnostic entries
cannot authorize dropping a coin, recomposing a batch or retrying.

## The sealed-artifact substrate

**OPR-10** A **live vault** is the only thing the program authorizes against. It is built from
one artifact directory the caller names outright: the program MUST NOT infer a ceremony root,
MUST NOT append `sealed/backup`, and MUST NOT read node configuration files. It reads exactly
`manifest.json`, `descriptor.txt`, `wallet-id.txt`, `manifest-hash.txt` and
`coordinator-auth.pubkey` (`MAN-33`), each as trimmed text. It MUST load with
`coordinator-auth.secret` absent and MUST ignore a malformed decoy of that name beside the
public artifacts, because the credential is stored elsewhere (`OPS-24`).

**OPR-11** The manifest revision MUST be checked first, from a minimal JSON envelope rather
than the decoded current schema, and MUST precede every current-field error, hash error,
sibling artifact read and socket. Only the current revision (`MAN-3`) may become a live
vault; an older manifest is never hash-authenticated under its own layout.

**OPR-12** A manifest of an older revision from `4` upward MUST still parse, syntax-tolerantly
with every field defaulting, for the cold path (`OPR-75`); revisions `1`–`3` are refused
outright (`MAN-3`: "No vault was ever sealed at revision 1, 2 or 3"). A later revision's
program keeps operating a revision-4 vault's cold path (`OPS-31`), and the descriptor backup
(`OPS-23`), including its network, suffices for it (`OPR-74`).

**OPR-13** Live-vault construction MUST refuse unless all of the following hold, checked
before any network I/O: (1) `descriptor.txt` parses as a definite descriptor whose canonical
rendering equals the manifest's `vault_descriptor`; (2) it parses as a vault template
(`CHN-1`); (3) the wallet id recomputed from it (`CHN-6`) equals both `wallet-id.txt` and the
manifest's; (4) the manifest's `t`, `n`, `recovery_timelock` and node-entry count equal the
template's — the descriptor is authority, the manifest the claim; (5) `network` is one of the
three accepted values (`MAN-14`) and the escape and every hot-allowlist descriptor carry that
network's key flavour (`POL-8`); (6) `coordinator-auth.pubkey` parses as a compressed point and
equals the manifest's; (7) every node entry's `node_id` equals its index, its signing key
equals the descriptor's key at that position, and it pins at least one endpoint that parses as
a socket address; (8) the manifest hash recomputed from the manifest's own fields (`MAN-2`)
equals both `manifest-hash.txt` and the manifest's; (9) every node's channel endorsement
verifies over that hash (`MAN-6`).

**OPR-14** The **coordinator credential** is a separate type loaded from a second explicitly
named path. Loading MUST derive its public key and MUST refuse — not warn — if it differs from
the manifest-pinned key. It holds only zeroize-on-drop bytes, is not printable, and the loader
erases its own copy of the parsed key on failure as well as success. It MUST NOT be reachable
from the object the signer consumes.

**OPR-15** A live vault retains, and only retains: `wallet_id`; the recomputed `manifest_hash`;
the definite descriptor and its parsed template; the policy parameters (vault descriptor,
allowlist with the escape descriptor appended, escape descriptor, `max_derivation_index`,
`hot_max_per_tx`); `network`; `escape_bump_max_fee_pct`; `escape_feerate_floor`;
`escape_coverage_pct`; the authenticated `max_msg_bytes` through a checked width conversion;
`policy_version`, `refresh_min_interval_secs` and `refresh_max_feerate`, each hash-authenticated
by check (8) like every other preimage field (`MAN-2`); the coordinator public key; the pinned
endpoints in node and endpoint order. It holds no secret.

**OPR-16** Every secret file — the coordinator credential, the user key, the backend cookie —
MUST be opened without following a final symlink and without blocking on a FIFO, then proved a
regular file that is owner-only from the OPENED file's own metadata, so both checks describe
the bytes actually read. The text is zeroizing all the way to the caller, and a read sizes its
buffer from the open file so no reallocation leaves an un-wiped prefix. One reader serves all
three, so they cannot drift on which paths they refuse.

**OPR-17** The backend authentication **cookie** MUST be capped at 4 096 bytes: one `cap + 1`
zeroizing buffer allocated once and never grown; an interrupted read retried; exactly the cap
accepted only once end of input confirms it; cap+1 refused; non-UTF-8 refused. The selected
path appears in every diagnostic and the credential in none. The cookie is re-read per RPC and
dropped before the call returns, base64-encoded directly into a zeroizing buffer and copied
only into the zeroizing request bytes, never into an ordinary header string.

**OPR-18** A key scalar MUST live behind a non-copyable erase-on-drop guard exposing exactly
three operations — public-key derivation, signing of a supplied message, and a CONSUMING
conversion into a zeroizing 32-byte owner — and no secret-key value or reference, no
non-consuming raw view, no callback that receives the raw key, no public constructor taking a
secret key, no clone and no debug rendering. Parsing happens inside the credential and
user-key constructors, which erase the inbound copy before returning; owned temporaries are
erased on mismatch, on error, on success and on unwind. Cryptographic-library internal copies
are best-effort and MUST NOT be claimed as erased.

**OPR-19** The user key and the coordinator credential are never open at the same time: the
signer is dropped before the credential is opened (`OPR-43`), and the credential is dropped
before the first request byte (`OPR-47`).

## The user-signer seam

**OPR-20** Authorization crosses one labelled object with the arms split by request type, and
it is frozen at these three arms — no renaming, no fourth arm, no extra method, no PIN
material:

```
UserAuthorization     = Spend    { wallet_id, SpendAuthorization }
                      | Refresh  { wallet_id, RefreshAuthorization }
                      | Clawback { wallet_id, ClawbackAuthorization }
SpendAuthorization    = { spend, escape, escape_bumps[] }     // PSBTs
RefreshAuthorization  = { refresh }                            // one PSBT
ClawbackAuthorization = { clawback }                           // one PSBT
UserSigner.authorize(&UserAuthorization) -> Signed | Error
```

Every arm ships with every other even where its command does not exist yet, because an
interface missing an arm needs a method later and that retrofit is what the seam exists to
prevent. The Clawback arm was the third (`ADR-0022`): reusing the Refresh arm for a
transaction that empties the vault would have been the unlabelled-PSBT problem `OPR-40` names.

**OPR-21** No PIN and nothing PIN-dependent crosses this interface. Silence is structural
here: the seam never receives the input a signer would have to branch on.

**OPR-22** The arm tag and `wallet_id` are caller-supplied display and lookup hints carrying no
authority; no signature commits to either. A signer MUST authenticate wallet membership, the
transaction class and every role it can derive from the sealed state it loaded itself, and
MUST refuse a PSBT whose inputs are not that vault's, whatever the label says.

**OPR-23** A signer MUST validate the whole group before the first signature exists, in this
order: (1) the ladder length against the cap of 3 (`CHN-16`); (2) each member (`OPR-24`);
(3) the group shape and each member's `nSequence` form (`OPR-25`); (4) reserved — it was the
withdrawn `OPR-26`, and the numbering is kept so later steps stand; (5) the ladder
relation and the sealed ceiling (`OPR-27`); (6) the display (`OPR-29`); (7) every sighash
message for every input of every member; only then (8) the signatures. No error path returns
a partially signed group, and the caller's own PSBT objects are left untouched: only
validated clones are normalized and signed.

**OPR-24** Per-member validation, all against the full previous transaction (`CHN-22`): input
and output maps match the unsigned transaction's counts; no input carries a `scriptSig` or a
witness; no outpoint repeats; a declared sighash type is `SIGHASH_ALL`; `non_witness_utxo`
is present, hashes to the input's txid, and its `vout` is in bounds; the mandatory
`witness_utxo` equals that canonical output exactly; a supplied `witness_script` is the sealed
one; inputs
and outputs sum under checked arithmetic; outputs exceeding inputs is a refusal, not a wrap.
The member's fee, its outflow (outputs minus outputs paying the vault descriptor), its class
and its outpoint set are derived from that one canonical source, and the policy evaluation
(`03-policy-checks.md`) runs on the normalized clone.

**OPR-25** Exactly one Spend group shape is admissible:

| shape | condition | labels |
|---|---|---|
| `(Hot, Escape)` | both input sets non-empty and equal | `primary hot-destination transaction`, `escape-destination transaction` |

Anything else is refused before signing; a self-paired request — the same transaction in both
positions — and an `(Escape, Escape)` pair are refused shapes (`CHN-23`). A Refresh arm's
single member must classify `Refresh` and is labelled `vault-refresh transaction`; a Clawback
arm's single member must classify `Escape` and is labelled `claw-back transaction`. A
signer MUST check the Escape base and every rung against `CHN-15`'s "every input's `nSequence`
to `0xfffffffd`", including an empty ladder, and the claw-back against `CHN-35`'s "Every input's
`nSequence` MUST be `0xfffffffd`"; it refuses a sequence fault in either shape.

**OPR-27** Ladder validation is authorization, not construction. Base and every rung: the
same `nVersion`, `nLockTime = 0`, every input `nSequence` at `0xfffffffd`. Every rung
additionally: the base's exact ordered outpoints and output scripts; no output value above the
same output on the rung below; a STRICTLY greater total fee than the rung below, named as its
own rule so an equal-fee rung is not blamed on relay; an increase of at least the
incremental-relay minimum computed from that replacement's own maximum finalized vsize; and
`rung_fee × 100 ≤ rung_total_input × escape_bump_max_fee_pct` in arithmetic wide enough that
neither side wraps, equality passing. The base Escape is ceiling-exempt (`CHN-17`); a sealed
ceiling of `0` refuses every rung that pays any fee.

**OPR-28** The ceiling check is an honest-path composition discipline, not enforcement against
a hostile coordinator, and MUST be documented as such: a validly signed over-ceiling
transaction obtained earlier as the ceiling-exempt base, as a claw-back, or in
another authorization can be replayed later as a rung, because `SIGHASH_ALL` authenticates
bytes and not the base-or-rung role. A node-verified authorization proof or node-side
ceiling MUST NOT be added; the hostile-coordinator fee bound is node-side — the 10% ingress
cap per rung (`POL-12`) and the fire-time coverage guard (`DUR-22`).

**OPR-29** One display function renders the group from the same validated canonical data the
signer signs, and MUST be callable with the sealed vault alone, before any key file is opened,
so an Operator reads what they are about to authorize without first surrendering a key and a
hardware signer reuses it. Its shape is fixed:

```
vault <wallet_id hex> authorization (caller hint; the sealed state is authority)
<label>: <fee> sat fee, <outflow> sat leaving the vault, <n> input(s)
  output <i>: <sat> sat to <payee>[ (vault change)]
```

`outflow` excludes vault change, because over one coin at one fee a small payment and a
near-total drain have identical total output value and differ only there. Every output of
every member is rendered in transaction order; the aggregate alone is not the review
`ADR-0012` requires. `payee` is an address for the sealed network, falling back to script hex
where no address encodes it; an output about to be bound by `SIGHASH_ALL` is shown, never
dropped. No output line MAY contain the word "transaction": that word is how a member is
counted, and dropping a member is the failure the count exists to catch.

**OPR-30** The software signer reads the user scalar from one explicitly named owner-only file
(`OPR-16`), proves it derives the sealed descriptor's user key, and lets those bytes reach no
log, artifact or error. It signs only inputs whose canonical output script is the sealed
vault script; an input that is not is a refusal, not a skip, because a group with an unsigned
input is the partial authorization the seam forbids. Every signature is ECDSA `SIGHASH_ALL`
over the P2WSH sighash under the sealed witness script (`CHN-11`).

**OPR-31** A **hardware signer** replaces `OPR-30` and nothing else: the program exports the
PSBTs, the device displays and signs them, the signed PSBTs come back; a per-PSBT device
iterates internally and the seam survives unchanged. The device display is the security
boundary and MUST show the destination, the amount, and that a mandatory Escape is
co-signed — a device that blind-signs what the coordinator composed defends nothing against a
compromised coordinator (`SEC-43`). The hand-off SHOULD reuse the Operator's existing
PSBT tooling rather than add a dependency (`OPS-46`). Choosing a vendor and on-device
multisig UX are out of scope; this document names no device.

## The composer and its chain view

**OPR-32** The program's chain backend MUST be a closed, read-only set of exactly ten
calls: `getblockchaininfo`, `getbestblockhash`, `scantxoutset` over the definite vault script,
`gettxout(txid, vout, true)`, `getblockhash(height)`, block-qualified
`getrawtransaction(txid, false, blockhash)`, `getblockheader(blockhash, true)`,
`estimatesmartfee(6, "CONSERVATIVE")` and
`getmempoolinfo`, and the targeted `gettxspendingprevout` lookup below, through one private funnel with a fixed request id under Basic auth with no
CR or LF. No generic method string, no batch, no wallet endpoint, no mutating or broadcasting
method, no cache, no background work. A `null` result is admissible only for `gettxout`. The
design is safe only while the set stays read-only: one mutating method reopens delivery
semantics.

Only `OPR-39` and the named unconfirmed path of `OPR-68` may call `gettxspendingprevout`.
Request exactly one outpoint with positional
parameters `[[{"txid": txid, "vout": vout}], {"mempool_only": true, "return_spending_tx": true}]`.
The txid is 64 hex digits and vout is an unsigned 32-bit integer. Require a result array of
exactly one object echoing that outpoint. It has either only `txid` and `vout` (no resident
spender) or also `spendingtxid` (64 hex digits) and `spendingtx` (nonempty even-length hex of
the full witness-bearing spending transaction). Both spending fields MUST be present together.
Refuse a null, duplicate or unexpected field, including a confirmed `blockhash`, or a mismatched
echo. This is one mempool-only observation of the spender and its bytes, with no chain-tip tag.
Apply `OPR-50`'s raw backend reply cap of 16 MiB, framing and ordinary deadline, and check the
decoded length before retaining any parent under `OPR-35`. An unavailable method or options,
backend error, over-limit response or response outside this shape MUST refuse locally before
signing or PIN collection with an unavailable, over-limit or malformed spender-lookup reason.
Do not try weaker options or another method for that evidence.

**OPR-33** Every composer validates the **whole** stable confirmed inventory in canonical
outpoint order, and no composer omits a scanned coin from that validation. `clawback --all`
spends every coin of it. The other claw-back contracts are in `OPR-68` ("the transaction's inputs are exactly `T`") and `OPR-69`
("exactly those recorded inputs"). The Spend composer chooses its inputs by the bounded
selection of `OPR-83`, over this inventory and the one resident parent's change of `OPR-39`;
a coin it leaves out is still validated and still counts in its floor. Refresh instead applies `OPR-65`'s age filter:
"Only coins meeting this inequality are eligible; equality passes." The entire stable confirmed
inventory MUST be validated before any refresh filtering; age filtering MUST NOT narrow a
spend's or its mandatory Escape's inputs. `DUR-22` says "Apply the protected-value rule
independently of which coins the coordinator includes (`OPR-33`)." Each inventory pass
invokes `OPR-82`'s "over a caller-supplied coin set
inside one tip bracket", including "at most three brackets per invocation, with no sleep,
backoff or scheduler" and "The chain info MUST NOT report initial block download". Before other chain reads, the composer validates chain identity as a
node does (`WTC-3`: "the backend's reported chain equals the sealed `network`, and on signet
its `signet_challenge` equals the default public signet's"). It sorts the scan and rejects
duplicates, off-script records and an empty set, runs the zero-amount two-shape preflight
subject to the named claw-back rule below and, for a Spend, to `OPR-35`'s per-candidate rule
(for a Refresh, to its per-batch rule; for `clawback --all`, to its rule over `U`), opens the
candidates that path requires, resolves
grouped block-qualified full parents through the evidence contract, and closes the required
confirmed-path candidates before the bracket closes. That path accepts only if
every closing value and script equals its opening read. A confirmed-path coin needs more than
zero confirmations.

For named confirmed claw-back inputs, `OPR-68` limits the opening and closing
mempool-inclusive reads to the named set. Chain identity, the complete scan and independent
block-qualified evidence for every scanned coin still apply. For a named claw-back, the
zero-amount preflight under `OPR-35` checks the one sweep shape over its named inputs.
The replacement path in `OPR-69` likewise uses the full scan and independent chain evidence
for every scanned coin. It preflights the one sweep shape and uses its own opening and closing
rules over the recorded inputs.

An **immature coinbase** is an output of a coinbase transaction with fewer than 100 confirmations
at the accepted tip; one confirmed at height `h` has 100 at tip height `h + 99`. It lies outside
the stable confirmed inventory, which `WTC-28` defines as "every confirmed, mature (at least 100
confirmations for a coinbase), mempool-unspent output paying the vault script", so leaving it out
is not omission. Its chain evidence is validated like every scanned coin's. Where the mode
requires mempool-inclusive reads for it, a failure in its reads or evidence refuses the
whole inventory as any coin's does; only a coin that passes is left out.
Whether a coin is a coinbase's output is read from the creating transaction `OPR-82` already
obtains. Spend and its mandatory Escape do not spend it, and `OPR-38` counts its value in a
second coverage check; a claw-back does not spend it (`OPR-68`); refresh never selects it
(`OPR-65`). An immature coinbase refuses no command by being present: spend refuses only on
`OPR-38`'s second check, and a claw-back only when `T` names the coin. When leaving them out
empties the inventory, a spend refuses with that check's report and `clawback --all` refuses
because `OPR-68`'s `T` "MUST be non-empty". The node's denominator still
counts it (`DUR-22`).

For each confirmed coin with a required positive opening read, the composer MUST compare its
opening value and script to the creating transaction's referenced output. These comparisons
are composer preconditions, separate from the independent evidence contract. For an unnamed
coin in a named confirmed claw-back, compare against the complete scan under `OPR-82`.
For an unconfirmed path's root whose opening read is null, also use the complete scan's value
and script under `OPR-82`. Include verified immature coins in the opening comparisons
where the path requires their positive opening reads.

**OPR-82** The program MUST validate independent chain evidence over a caller-supplied coin set
inside one tip bracket. The caller supplies each coin's scanned outpoint, confirmation height,
value and script, the chain info and captured before-tip. The scan and all evidence reads MUST
belong to that bracket, before its closing tip read. Accept only a coherent view: the chain
info's tip, the scan's anchor, the captured before-tip, every other tip read and the closing tip
MUST agree. The chain info MUST NOT report initial block download. A coherent backend that is
behind but does not report that flag can pass; this contract imposes no freshness threshold.
This contract makes no mempool-inclusive `gettxout` call and requires no composer
empty-set refusal or Escape preflight.
`balance`, maturity reporting and `recover` MUST use this contract without composer
preconditions, including the mempool-spent-coin refusal of `OPR-34` ("MUST refuse the WHOLE
inventory").

For every supplied coin at confirmation height `h`, resolve `getblockhash(h)` and obtain
`getrawtransaction(txid, false, blockhash)` at that hash. Verify the creating transaction's txid
and its referenced output's value and script against the supplied coin evidence. Obtain
`getblockheader(blockhash, true)` for the confirming block; require a matching hash,
active-chain `confirmations >= 1`, height equal to `h`, and a valid `mediantime`. Confirmation
and age evidence comes from this block-qualified creating transaction, never from a
mempool-inclusive prevout's confirmed flag.

Validate the header at the captured before-tip hash, requiring its hash to match, active-chain
`confirmations >= 1`, height equal to the accepted chain info's height, and a valid `mediantime`.
Obtain the recovery predecessor `P` at `p = max(h - 1, 0)` through `getblockhash(p)` and
`getblockheader` at that hash. Require a matching hash, active-chain `confirmations >= 1`,
height equal to `p`, and a valid `mediantime`; for `h > 0`, the hash MUST equal the confirming
header's `previousblockhash`. At `h = 0`, use the confirming genesis block itself.
Chain-info time, wall time and height estimates MUST NOT substitute for header MTP.

Missing, stale, inactive, malformed, mismatched or failed evidence invalidates the whole
evidence set, never a reason to skip a coin or call it too young. Observed tip movement
invalidates the bracket; only observed tip movement permits a fresh bracket and new evidence.
This includes movement in the chain reads governed here, the positive leaf tip mismatch
specified by `OPR-39`, and a well-formed positive replacement read tagged to a different tip
under `OPR-69`. A same-tip positive replacement read is terminal. A null provides no
evidence of tip movement. Discard the entire invalidated bracket, including all inventory and
evidence. Start any next bracket from fresh reads. Every other error is terminal. An erroneous
header alone is not observed tip movement and does not authorize a retry. For every caller,
the limit is at most three brackets per invocation, with no sleep, backoff or scheduler.
This count includes the first bracket and all retries from these triggers. The existing
`OPR-50` deadlines apply per call without an additional invocation deadline. Exhaustion is a
local refusal with exit `1`, not an inconclusive watch. The program MUST report the evidence
failure; it MUST NOT omit a coin, report success or present exhaustion as a no-nag-due maturity result.

**OPR-34** Subject to the `OPR-39` Spend case, the named-input rules of `OPR-68` and the
replacement rules of `OPR-69`, a scanned confirmed vault coin absent from the UTXO set at the same tip MUST refuse
the WHOLE inventory — never silently omit it, never diagnose "wait for confirmation" on absence alone, because
the conflicting spend may never confirm — and MUST tell the Operator not to reissue until
independent chain reconciliation accounts for that coin. Selection under `OPR-83` leaves out
only coins whose reads passed; a coin that reads null is never left out, and under `OPR-39` it
is either an input of the proved parent or a refusal. `clawback --replace` uses the
complete confirmed scan and independent evidence under `OPR-69`. For that mode only,
the recorded inputs must read null at both mempool-inclusive reads. The replacement verdict
belongs to the nodes (`WTC-25`). A Spend composed over only the remainder can leave
an under-covered Escape. A coin mempool-spent by a prior vault spend is the common case, has
no protocol time bound, and lasts as long as that spend stays resident; eviction does not
prove the already-authorized bytes cannot return (`F2`).

**OPR-35** Two size bounds, both refused BEFORE allocation: the projected total of retained
full parent transactions — parent size × candidate multiplicity × both PSBT input maps, in
checked arithmetic — at most 64 MiB, equality passing, refused before retaining an over-cap
parent; and each composed shape's maximum finalized vsize at most 100 000 vB, checked in the
zero-amount preflight before any candidate or parent read. For a Spend, both bounds apply to
each candidate input set of `OPR-83` instead: a candidate over either bound fails or is skipped
there, and never refuses the whole Spend by itself; the budgets of `OPR-84` bound the evidence
read before selection. For a Refresh, the vsize bound applies to each batch of `OPR-65` instead,
never to one shape over the whole scan: the number of scanned or eligible coins is not measured
against it, and the whole inventory is still validated before any refresh filtering (`OPR-33`).
At every shape `CHN-2` permits, a batch of at most `SPN-44`'s 24 inputs with one output paying
the vault script measures under `CHN-34` at most `BtcPolicy.Feasibility.refreshBatchCeiling`,
which is below the bound (`BtcPolicy.Feasibility.refresh_batch_fits`), so no refresh batch
reaches it. This
Refresh rule leaves unchanged how the retained-parent bound counts a Refresh. For
`clawback --all`, the vsize bound applies to its one sweep over `U` (`OPR-68`) instead, never to
one shape over the scan: the preflight before any candidate or parent read measures no shape for
it, and the bound is checked once the accepted pass has fixed `U`, before signing, so an
immature coinbase left out of `U` (`OPR-33`) is not measured against it. The whole scan is still
validated (`OPR-33`), and how the retained-parent bound counts `clawback --all` is unchanged.

The vsize bound is a limit on what the composer builds, not on what a node releases. Release is
`SPN-38`'s per-node budget: a node releases nothing of a candidate for which
`affordable_rungs = rung_budget ÷ inputs_per_variant` is `0` at its own `per_peer_quota_per_min`,
which `NCH-15` says "is per node, not sealed". At `NCH-15`'s default quota of 600 that is every
candidate over 598 inputs per variant (`SPN-38`'s boundary rows at 598 and 599). A Spend and its
Escape are screened at 598 under `OPR-83`, and a refresh batch has at most `SPN-44`'s 24 inputs;
a claw-back has neither screen. At 2-of-3 with a 34-byte escape output script, a claw-back over
599 to 620 inputs therefore passes the vsize bound
(`BtcPolicy.Exhibits.Feasibility.vsize_capacity`) while a node at the default quota
releases none of its partials on any pass. The fee cap, the request and envelope byte limits and
the retained-history bound are separate checks and can refuse first.

**OPR-36** Fee signals are read only after the inventory is accepted and are a liveness
snapshot, not part of the consistency proof. The rate is `max(estimate if present,
incremental-relay floor, mempool-minimum floor)` through checked amount arithmetic, divided by
1000 rounding UP to integer sat/vB. Both floors may be zero, so an absent estimate can yield a
zero rate; that is a named non-relay residual of what the backend reported, and the composer
MUST NOT invent a positive floor it has no authority to set.

**OPR-37** Composition order: parse the destination and bind it to the sealed network BEFORE
any chain read; derive the change script from the sealed descriptor; derive the base Escape
script at derivation index 0 of the first canonical branch of the sealed escape descriptor,
with no address-index state; a caller-supplied change script is a check, not an input —
mismatch is terminal before any chain read and the internally derived value is used
thereafter.

**OPR-38** The primary's fee is `rate × its own preflighted vsize`; the Escape's rate is
`max(rate, escape_feerate_floor)` and its fee that rate × ITS OWN vsize (`CHN-20`). The
requested amount is preserved exactly; change and sweep are what is left by checked
subtraction, never absorbed into a fee (`CHN-19`). Each concrete output is checked against its
own script's default dust minimum, equality passing, which establishes nothing about a backend
with a custom dust relay fee. Coverage is `sweep × 100 ≥ total_in × escape_coverage_pct`,
widened, equality passing (`CHN-21`). When the accepted pass left immature coinbases out
(`OPR-33`), the composer additionally requires `sweep × 100 ≥ (total_in + I) × escape_coverage_pct`,
widened, equality passing, where `I` is the sum of their values read in that pass. When
`OPR-83` leaves mature confirmed coins out, the same check also runs, with their values added
to `total_in + I`, so that it measures `OPR-83`'s whole known value. `DUR-22` counts all of
them in every node's denominator, so without this check the pair could pass here and fail
a node's `DUR-24`. A candidate failing it moves on under `OPR-83`; a refusal there reports `I`
and, only when `I > 0`, the tip height at which every coin counted in `I` has 100
confirmations, `h + 99` for the highest confirmation height `h` among them, naming no outpoint
(`OPR-8`). That height is when those coins stop counting in `I`, not a promise that the
command then succeeds. `CHN-21` is unchanged and this check is the composer's alone. Both shapes are priced at their maximum finalized vsize
(`CHN-20`); a finalized transaction that measures smaller keeps the composed absolute fee. The
full previous transaction of every input of both is attached from the
completed inventory with an explicit `SIGHASH_ALL`; that refusal names no identifier
(`OPR-8`). Finally the policy evaluation runs on both final byte sequences — the sole
authority for the 10% whole-fee cap — and the primary must classify `Hot`, the Escape
`Escape`.

**OPR-39** The Spend composer MAY use unconfirmed change only from one **resident parent**: a
transaction in the backend's mempool that spends one or more mature confirmed vault roots and
leaves exactly one vault output, its **pending change**. The pending change is a required
input; the other mature confirmed coins of the scan are optional inputs under `OPR-83`. The
composer MUST take one bounded backend view, prove authorization from the vault-spend ancestry —
never merely from a script paying the vault — exclude external unconfirmed deposits, obey
`WTC-24`, `OPR-35` and `OPR-84`, and leave the node's coverage denominator unchanged. A second
resident parent and change of unconfirmed change are outside the supported shape. `OPR-33`
remains the confirmed inventory path. Refresh does not use this path. The named unconfirmed
claw-back path in `OPR-68` reuses the proof below, with the specified named-output check.

1. Use `OPR-33`'s chain identity, opening tip and complete successful confirmed scan, with its
   scan tag equal to the opening tip. Read every scanned coin at opening with mempool included.
   Use `OPR-82`'s independent block-qualified evidence at that tip to validate exact outpoints,
   values, scripts and maturity. Take this path only when the opening read of at least one
   mature root returns null. Any immature scanned coin must be a verified immature coinbase.
   Validate and close its reads as in `OPR-33` and count its value under `OPR-38`. A null is a
   reason to investigate the root, never evidence of the cause.
2. Call `OPR-32`'s targeted spender lookup once in this bracket, on the first mature root in
   canonical outpoint order whose opening read returned null. Independently compute the returned
   parent's non-witness txid and match the reply. Require the parent's inputs, each once, to be
   exactly the mature roots whose opening reads returned null; an empty `scriptSig` on every
   input; exactly one output paying the vault script and that output positive; and on every
   input the complete valid Normal-path user and quorum witnesses of `CHN-9`, `CHN-11` and
   `CHN-13`, checked over that root's independently proved script and value. The witnesses
   establish Normal-path authority for the exact non-witness transaction. A Recovery witness
   supplies no such proof. The final outpoint observation binds that transaction's inputs and
   outputs, not its witness bytes. Do not follow another spender, take an external unconfirmed
   coin, or infer authority from an address, a local record or an indexed transaction. A root
   that read null gets no closing read.
3. Read `gettxout` with mempool included for the parent's exact vault output. A null supplies no
   leaf. A well-formed positive leaf read whose tip differs from the bracket's tip MUST invalidate
   the entire bracket and trigger the shared fresh-bracket rule of `OPR-82`. Check its
   `bestblock` before testing zero confirmations and the exact output value and script of the
   verified bytes. A same-tip confirmation or amount/script mismatch is inconsistent backend
   evidence. A passing read witnesses one joint view: the parent consumes every root that read
   null and its only vault output is still live. After a passing leaf check, close the reads of
   every mature coin whose opening read was positive as in `OPR-33`, then read the closing tip as
   in `OPR-82`. This path needs no before-and-after parent or null-root equality. Neither a null
   nor agreement between separate leaf reads can witness this view. Each other coin is read
   individually at the same tip: its reads witness that coin alone, and the reads do not prove
   that the coins were live together.
4. Use the pending change in both members and every rung, with the same exact input set,
   together with the optional coins `OPR-83` selects, even when the confirmed coins alone would
   cover the floor. Give every full verified parent to the signer under `CHN-22` and apply the
   existing fee, size, coverage, preview and wire checks.
   The leaf observation proves the parent and its change at that instant, and each other coin's
   reads prove that coin alone at its own instant. Neither guarantees later residency,
   admission, release, assembly or confirmation. A different later view or retained floor can
   leave the Escape inadmissible. In that case `DUR-7` still governs Lockdown and Recovery. If
   the parent is replaced, evicted or conflicted, neither member nor any rung can confirm unless
   that exact change output becomes available again; if it confirms, the signed pair stays valid.

The composer proves parent authority from the full Normal witness. That proof does not populate
any node's accepted set (`WTC-18`). A node with current evidence of the live leaf can pass its
ordinary release checks (`DUR-29`) yet refuse assembly because it never accepted the parent
locally (`WTC-24`). A holder of a full quorum can still complete the exact user-signed transaction
(`SEC-9`). The 24-ancestor assembly bound is the wallet's own rule. Backend policy does not
enforce that wallet rule on behalf of another recipient.

If the parent's change is unavailable through the sweep window, the Escape that spends it
misses that window. On an armed node Lockdown still applies (`DUR-7`). The accepted child can
continue to occupy its slot and hold its Hot booking under `SPN-41`, `SPN-42`, `POL-18` and
`POL-19`. A holder of already released shares can still use them on the exact signed
transaction if its input returns.
The operator program has no channel for broadcasting the parent. Absence alone supplies
neither confirmation nor proof that authorized bytes cannot return (`OPR-34`).

Every refusal of this composition exits `1` before the preview, the user key, the PIN and
ingress, so it gives no PIN-class signal and sends no new arm request. It names no txid, block
hash or outpoint (`OPR-8`). Where a coin read null it tells the Operator to reconcile
independently before a new request (`OPR-34`), and it states no cause and no advice to wait.
The reasons are exactly:

- `unsupported unconfirmed vault shape`, when the parent spends an input outside the mature
  confirmed scan, spends one input twice, does not leave exactly one vault output, or leaves
  that output at zero;
- `unconfirmed vault authority not proved`, when the txid recomputation, an empty `scriptSig`
  or the Normal-path user and quorum witnesses of step 2 fail, a Recovery witness included;
- `unconfirmed vault evidence inconsistent`, for evidence that arrives within its reply shape
  but is inconsistent: a same-tip confirmed leaf, a confirmed-path coin read at zero
  confirmations, a value or script mismatch, a closing value or script that differs from its
  opening read, or `OPR-82` evidence that fails its checks;
- `vault coin unavailable`, when the spender lookup returns no spender; when the returned
  parent leaves out a mature root that read null, or spends a root that read positive at
  opening; or when any other read of a scanned coin or of the pending change returns null.
  Only the opening read of a mature root is excepted; closing reads and the reads of a
  verified immature coinbase are covered;
- a backend refusal: `OPR-32`'s unavailable, over-limit or malformed spender-lookup reasons
  for a lookup that fails or replies outside its shape, spending-transaction bytes that do not
  decode included; any other backend call of the composition, the scan, the tip and chain
  reads, the coin reads, the `OPR-82` evidence calls and the fee reads included, that fails or
  replies outside its shape, with its step named; `OPR-50`'s per-reply cap; or initial block
  download;
- `unconfirmed vault view changed`, when the third bracket is used up on observed tip
  movement;
- the budget refusal of `OPR-84`, naming the limit;
- `this search found no covering set`, `no covering set exists` and `the payment cannot be
  funded`, as `OPR-83` defines them.

Where more than one reason could apply, the first in this list applies.

Landed refusals outside composition keep their own reasons: the destination and change script
(`OPR-37`, `OPR-42`), chain identity (`WTC-3`), the scan's duplicates, off-script records and
empty set (`OPR-33`), the fee cap and classification (`OPR-38`) and the wire size (`OPR-46`). A refusal remains terminal. Do not read again to look for tip
movement after a terminal failure. No failure permits omission or partial inventory.

When observed tip movement discards a bracket, the next bracket redoes the scan, the opening
reads, the spender lookup, the parent proof and selection from fresh reads and may select
different inputs. The preview is always the final bracket's. No observations from the
discarded bracket may be reused. The invocation's bracket count and `OPR-84`'s cumulative
budgets carry over. A parent that confirmed between brackets leaves an ordinary confirmed
coin, which is not required; a replacement parent is proved afresh and its change is
required. The spender lookup is tipless. If the parent confirms before that lookup and no
spender is returned, this supplies no retry evidence. The retry adds no diagnostic read and
does not remove an independent reconciliation duty under `OPR-34` or `OPR-51`.

While a payment over pending change is resident, the next Spend refuses. Even this composer cannot promise the same protected
value that each signing node counts (`DUR-22`), or a fast exit for every fragmented wallet
(`F1`). `OPR-85` lists what the Operator is told.

**OPR-83** **Bounded selection.** After a complete accepted bracket the Spend composer fixes
the **whole known value** `W`: every mature confirmed coin of the bracket other than the roots
the resident parent spent, whether selected or left out, every verified immature coinbase
(`I`, `OPR-38`), and the pending change of `OPR-39` once. The **floor** is
`W × escape_coverage_pct / 100`, compared in `OPR-38`'s widened form. A coin's **parent bytes**
are the byte length of its full creating transaction obtained under `OPR-82`. Every Spend
compares these candidate input sets, each in canonical outpoint order, even when the
all-input set passes:

1. the pending change alone, when the Spend requires it;
2. the all-input set: the pending change, if any, and every mature confirmed coin read live;
3. every prefix of three walks over the optional coins, each starting from the pending change,
   or from no input without one: value descending, then parent bytes ascending; value per
   parent byte descending, then value descending; and value ÷ (parent bytes + 100 000)
   descending. Ratios compare by checked cross-multiplication, and remaining ties fall in
   canonical outpoint order. A walk skips a coin only when adding it would exceed 598 inputs,
   100 000 vB in either transaction or the 64 MiB projection of `OPR-35`, or the base pair's
   worst-case wire size under `OPR-46`; otherwise it adds the coin, tests the prefix and goes on.

Every candidate MUST pass every check, and a failed check moves on to the other candidates:
the exact payment, change at or above dust and no value absorbed into a fee (`OPR-38`); the fee
cap of `POL-12`; at most 598 inputs, the most `SPN-38`'s release budget admits per variant at
`NCH-15`'s default quota of 600; 100 000 vB and the 64 MiB projection (`OPR-35`); the ladder of
`OPR-40` derived as specified there, with each rung's coverage of the floor shown before
signing; the worst-case wire projection of `OPR-46`; and base Escape coverage of the floor
(`OPR-38`). Passing candidates rank by greatest base Escape delivery, then more inputs, then the
lexicographically smallest canonical outpoint list; the first is composed. Selection uses only
the bracket's checked chain evidence, the sealed manifest, the amount, the destination and the
fee snapshot (`OPR-9`), and adds no backend call.

If no candidate passes, refuse with exactly one of these reasons:

- `the payment cannot be funded`, when no candidate, the all-input set included, pays the exact
  amount and its fee with every output, change included, at or above dust;
- otherwise `no covering set exists`, only when the pending change and the `K − 1`
  highest-value optional coins (without pending change, the `K` highest-value optional coins),
  valued at zero fee, fall strictly below the floor, `K` being the `CHN-34` size count: the
  largest input count at which the one-output Escape's maximum finalized vsize stays within
  100 000 vB for the sealed `t` and `n` (620 at 2-of-3, 268 at 8-of-15);
- otherwise `this search found no covering set`.

Each carries `OPR-38`'s report of `I`. The bounded search can miss a covering set that exists.

**OPR-84** **Composition budgets.** The Spend composition of `OPR-33`, `OPR-39` and `OPR-83`,
and the named unconfirmed claw-back path of `OPR-68`, run within these limits per invocation:

- 1 024 scanned rows per bracket, checked on the scan reply before any per-coin read;
- 21 524 backend calls: three brackets of at most 7 174 calls each (seven per scanned row and
  five fixed, plus the spender lookup and the leaf read, less the closing read each null root
  does not get) and two fee reads;
- 1 GiB of cumulative raw replies and 256 MiB of cumulative decoded data;
- 128 MiB of unique parent evidence per bracket;
- 512 MiB of peak live memory, charging every coexisting allocation: reply buffers, decoder
  work, parent evidence, every PSBT including rung copies, signer clones and serialization.

Each budget is charged before the call or allocation it covers. Exhaustion is a local refusal,
`composition budget exhausted` naming the limit, with exit `1` before the preview, the user
key, the PIN and ingress; it never yields a truncated view or an omitted coin. These budgets
are distinct from `OPR-50`'s per-reply cap and `OPR-35`'s bounds and add no invocation deadline
(`OPR-82`). They do not apply to `clawback --all`, the named confirmed claw-back, `--replace`,
refresh or the watch after dispatch (`OPR-51`). Under the cumulative decoded limit a third
bracket after two tip movements can refuse a wallet that the first bracket admitted.

**OPR-85** **What the Operator is told.** Help text and the runbook MUST carry this list:

1. Each coin is read individually at the same tip; the reads do not prove the coins were live
   together.
2. One pending parent only; a second pending parent and change of unconfirmed change are
   refused.
3. While a parent is pending, its change is required in the payment, the paired Escape and
   every rung, even when the confirmed coins alone would suffice. If the parent confirms, the
   signed pair stays valid. If it is replaced, evicted or conflicted, none of them can confirm
   unless that exact change output becomes available again.
4. A bounded search can miss a covering set that exists. "This search found no covering set",
   "no covering set exists", an exhausted budget and "the payment cannot be funded" are
   different outcomes.
5. Mature confirmed coins left out and verified immature coinbases still count in the floor.
   The change counts once for the roots its parent spent. Coins left out can later be spent by
   a Spend or named claw-back, moved by an eligible refresh, or spent through Recovery after
   their timelock.
6. While the parent is unconfirmed, a node can assemble the payment only if it accepted the
   parent itself.
7. A deposit that confirms after signing can raise a node's floor and leave the Escape
   unreleasable.
8. If the change stays unavailable through the sweep window, the Escape misses it. Armed nodes
   still enter Lockdown, the payment can keep its slot and Hot booking, released shares stay
   usable if the exact input returns, and the wallet cannot broadcast the parent.
9. The watch reads only the payment's change. A null is inconclusive (parent gone, payment
   never appeared, another input spent, or the change already spent) and never permits reissue.
10. A claw-back naming the pending change spends only that output, needs a node that accepted
    the parent, and its fee bump waits until the parent confirms.
11. A node can release an ordinary Hot share and still be unable to assemble. A full quorum
    can complete the exact signed transaction, and an exposed Hot booking is not refunded at
    collection.
12. A node's retained accounting can already set a higher floor than the wallet's at signing,
    with no later deposit, so a passing preview does not guarantee an emergency exit.
13. Unconfirmed deposits are outside the wallet's inventory and are never spent or counted
    until they confirm.
14. Refusals name no coin. Reconcile independently; an input record from an earlier Spend or
    claw-back (`OPR-54`) can help, and a refused attempt writes none.
15. A Spend is refused with the budget reason whenever the scan returns more than 1 024 rows,
    whatever the amount. Anyone who knows the vault address can cause this, for example with
    1 025 deposits of 546 sat (559 650 sat).
16. The pending parent is proved vault-authorized by user and quorum signatures, not proved to
    be one this coordinator requested.
17. After the parent confirms, a node may still count the parent's own Escape and withhold its
    share for a new Escape that leaves the former change out. A node stops counting that
    Escape only after the parent has at least ten confirmations at the node's own tip, and
    never if the node released a share of it; the wallet cannot see either condition, so no
    wait makes a new Escape certain to be released.
18. A claw-back cannot replace a resident Hot payment.
19. While a payment over pending change is resident, the next Spend is refused; this lasts
    until the first parent confirms, or the first parent or that payment leaves the mempool,
    with no protocol time bound. During the Hold the payment is not resident and this does not
    apply.

The Hold is the period `SPN-30` gives a hot spend between acceptance and combine; "resident"
means present in the backend's mempool, unconfirmed (`CONTEXT.md`).

A Spend MUST show a separate notice beside the canonical `OPR-29` display, inside `OPR-43`'s
checked preview flush and outside `OPR-45`'s comparison, carrying the items that apply. Its
conditions come only from the final accepted bracket, the one-parent proof, selection and the
`OPR-82` evidence, so none differs by PIN class:

- item 1 when the final bracket has two or more positive coin reads (mature confirmed coins,
  selected or left out, verified immature coinbases and the change leaf);
- items 2, 3, 6, 8, 16 and 19 when the Spend requires pending change;
- items 4, 7, 11, 12 and 13 always;
- item 5 when a mature confirmed coin is left out or verified immature value is present, with a
  separate count and sum for each, and its counts-once sentence only as the next line says;
- whenever the Spend requires pending change, item 5's counts-once sentence in the words "This
  wallet's floor counts the change once for the roots its parent spent.", alone when nothing
  is left out and no immature value is present;
- item 9 always, naming the parent-gone cause only when the Spend requires pending change;
- item 17 when a left-out mature confirmed coin's creating transaction has the sealed vault
  witness script on every input, exactly one vault output, at least one other output, and
  fewer than 10 confirmations at the accepted tip.

Items 10, 14, 15 and 18 are not on the Spend notice. The named-path notice of `OPR-68` for
pending change carries items 10, 16 and 18 and the sentence that the claw-back cannot confirm
if the parent is replaced, evicted or conflicted unless that exact change output becomes
available again.

**OPR-40** When the sealed ceiling admits rungs, the **ladder composer** derives them from the
base Escape's own fee at 4×, 16× and 64× (`CHN-17`), never from a second fee source, dropping
a candidate that breaches the ceiling, the 10 000-satoshi funded-output floor or the relay
increment; a valid non-zero ceiling yielding an EMPTY ladder is a supported outcome, not a
failure. Before the user signs it MUST surface how many rungs, at what fees, and what share
of the swept value the top rung pays: an Operator authorizing rungs they cannot see is the
unlabelled-PSBT problem the seam's shape was chosen to avoid.

**OPR-41** A request composed by `spend` carries the ladder of `OPR-40`. A claw-back carries no
ladder (`CHN-35`). Its fee bump requires the same ordered inputs to be confirmed and mature
at bump time (`OPR-69`).

## `spend` — authorize, relay, watch

**OPR-42** The grammar is exactly nine flags, in any order, each exactly once:

```
btc-vault spend --artifacts <DIR> --coordinator-credential-file <PATH>
  --user-key-file <PATH> --core-rpc-addr <IP:PORT> --core-cookie-file <PATH>
  --destination <ADDRESS> --amount-sats <U64>
  --request-ttl-secs <POSITIVE_U64> --watch-grace-secs <POSITIVE_U64>
```

A zero amount, a zero TTL or grace, an overflowing `TTL + grace`, a non-loopback backend
address, and a destination or policy refusal all exit `1` BEFORE any signing secret is opened.

**OPR-43** The command executes in exactly this order and no other:

```
parse → load secret-free artifacts → per-RPC chain snapshot and fee
→ compose primary + Escape + ladder → describe → checked preview flush
→ typed confirmation → open user key → authorize
→ bind approved display and ordered txids → drop signer
→ drop the original authorization and every full-parent PSBT
→ strip signed wire parents → worst-case preflight
→ PIN → open credential → wall-clock then monotonic sample
→ build one request with one fresh nonce → authenticate → drop credential
→ compute the local expected commitment id → actual-request preflight
→ pre-ingress warning → first /sign byte
```

Composition refusal precedes the user key, the PIN and ingress. A preview sink failure opens
no key, reads no PIN, opens no credential and reaches no ingress. The Spend notice of
`OPR-85` is part of the checked preview flush, beside the canonical display.

**OPR-44** Confirmation is echo-on: the program writes and flushes exactly
`Type SPEND to authorize:` and accepts only exactly `SPEND` followed by newline — no trimming,
no synonym, and end of input is NOT acceptance. The PIN is echo-off, one line of at most 64
bytes (`WIR-16`), and only the final PIN may end at newline or end of input.

**OPR-45** After authorization the program MUST require BOTH that the signer's bound display
is byte-for-byte the approved preview AND that the ordered unsigned txids
`[primary, escape, rung…]` equal those previewed; a mismatch aborts before the PIN is
collected or any signed byte is relayed. That closes substitution between preview and
authorization without a display framework. The signer, the original authorization, every
full-parent PSBT and the preview storage are then dropped, retaining only the expected change
and txid facts and the fields for the authorization record. For Spend and claw-back, retain
the ordered input outpoints of the approved transaction group for `OPR-54`.

**OPR-46** Every `non_witness_utxo` is stripped from the WIRE PSBTs after verification; the
canonical `witness_utxo` is retained (`CHN-22`). Before the PIN a worst-case request shell —
maximum PIN length at six bytes per character of escape expansion, maximum expiry, fixed
nonce and signature placeholders — is encoded, and both the raw `/sign` JSON and its exact
channel-envelope expansion must fit the HTTP body cap (`API-4`) and the authenticated
`max_msg_bytes` (`API-6`); the actual request is rechecked before ingress. Oversize is a
local typed refusal, never a probe that lets a node answer 413. Before the preview, `OPR-83`
projects the same worst-case shell over each candidate's pair and ladder, counting every user
signature the authorization will add at its maximum length; that projection selects, and this
check after authorization still refuses.

**OPR-47** The wall clock is sampled first, then the monotonic clock, exactly once, with no
fallible work between. Checked arithmetic derives `expiry = wall + TTL`, the aggregate ingress
deadline `monotonic + TTL`, and the watch deadline `ingress deadline + grace`. Watch grace is
a positive deployment input that MUST be at least the maximum combine slack plus the 60-second
poll cadence; the program enforces positivity and arithmetic, the runbook proves the floor.
The request carries one fresh 32-byte nonce from the operating system's CSPRNG, is
authenticated (`WIR-31`), and the credential is dropped BEFORE the first request byte. The
expected commitment id is computed locally (`CHN-26`) from the final expiry, the sealed
identity and the exact stripped wire PSBT; a peer-returned id is never trusted or retained.

**OPR-48** **Delivery.** One caller-supplied ABSOLUTE aggregate deadline bounds the whole
ordered offer (`API-16`). The request is serialized once and every endpoint receives
byte-identical bytes and the same nonce in manifest node and endpoint order; only the `Host`
header differs. Immediately before each endpoint the client recomputes `min(now + 60 s,
aggregate)` from the clock — never rebased from a remaining duration, with the addition
checked so a clock near the representable end clamps to the aggregate — and spends that
absolute instant on the bounded exchange. An endpoint reached at or after the aggregate is
pre-connect `NotSent` and opens no socket. There is no minimum per-endpoint slice: a short or
nearly exhausted aggregate lets an earlier slow endpoint suppress later ones, and help text
and the runbook MUST state that without promising endpoint fairness.

**OPR-49** **Sticky delivery state.** The state starts "definitely not sent", advances to
"possibly delivered, exact bytes" on EVERY attempt that is not `NotSent` — BEFORE the status
line or body is decoded — and never moves backward. `400` and `413` both advance it and both
CONTINUE to the next endpoint. `NONCE_REPLAYED` stops the loop only when the state immediately
before that attempt was already possibly-delivered, so a preceding `400` counts; on a first
attempt a replay is someone else's and the loop continues. The loop otherwise stops only on a
`200` `accepted` whose `commitment_id` equals the locally computed expected id, compared while
borrowed from the bounded zeroizing response bytes, only the local string ever retained; a
mismatched `accepted` is not acceptance — it keeps that attempt's possible delivery and
continues. `NotSent` is reachable ONLY when connect fails before any request byte could be
written; once connect returns, every timeout, partial write, read or framing failure is
possible delivery. No single endpoint's `NotSent` authorizes anything (`OPR-51`).

**OPR-50** The bounded HTTP exchange creates ONE monotonic deadline before connect and spends
it across connect, writes, status line, headers and the whole body, recomputing before every
blocking operation and never resetting. It accumulates the entire raw response into one
pre-reserved zeroizing allocation of exactly `cap + 1` that never grows; crossing the cap is a
typed ambiguous failure that still preserves a valid status with an absent body. Caps: 64 KiB
for `/sign`; 16 MiB for backend reads. Deadlines: the caller's for ingress; 60 seconds for
ordinary backend reads in `OPR-32`'s method inventory ("a closed, read-only set"), and
600 seconds for its full scan alone. A status line is exactly `HTTP/1.0` or `HTTP/1.1` plus one
three-digit code in `100..=599`. Completion is end of stream within both bounds — a parseable JSON prefix is not completeness. After end of
stream the header block must be complete: any transfer-encoding, more than one
content-length, or a malformed content-length yields an absent body; exactly one valid
content-length must equal the received body length; field names match case-insensitively
including for duplicate detection. These are raw-wire bounds, not a bound on what decoding
costs.

**OPR-51** **Watch, and the proof.** Immediately before ingress the program writes and flushes
exactly:

> `delivery may already have happened; terminating ingress/watch is NOT proof the transaction did not/will not broadcast; the change may already be spent; NEVER reissue without an independent chain check.`

A sink failure here sends nothing. The warning repeats before the first watch poll and on
every inconclusive exit. After delivery returns, the request, the PIN and every request-owned
secret buffer are destroyed BEFORE endpoint reporting or a potentially day-long watch.

If EVERY endpoint was `NotSent`, the program does not watch: it writes and flushes exactly
`DEFINITE NO DELIVERY: no /sign request byte was written; the earlier pre-ingress warning does
not apply to this batch`, states that a new command may be started after connectivity
repair, and exits `1`. For the affected batch alone, that is the one nonzero result
that does not demand an independent chain check, and the only outcome that authorizes reissuing
a signed request (`DEF-8`). A single-transaction command has one batch for this purpose. A later
batch's no-delivery does not erase any earlier batch's history or authorize replay of the
invocation.

Otherwise it watches through exactly one typed call, `gettxout(txid, vout, true)`, on the
command's watched output: output 1 of the primary — its vault change — for `spend`, and
output 0 of the transaction for `clawback` and for `refresh`, neither of which has an output 1
(`OPR-68`, `OPR-65`). Success is a non-null result matching both that
output's composed value and script. Polling is sequential at a real 60-second cadence with no jitter, backoff,
concurrency or catch-up, against the pre-ingress monotonic deadline. A pre-deadline null, a
wrong value, a wrong script and a backend error are all inconclusive and CONTINUE — an abort
on any of them is a defect, because a later poll can still return the exact match. At or after
the deadline exactly one final attempt is made; only an exact match succeeds; a final null,
mismatch or error is inconclusive and exits `1`. A null or a final error does not prove no
broadcast. No generic lookup, no new backend method and no direct broadcast may be added to
the watch. An ordinary Hot share can have left a node even if it could not assemble the child
locally (`SEC-9`). An exposed Hot reservation is not refunded at collection (`POL-18`). The
watch supplies neither a statement about released shares nor a reason to reissue on an inconclusive
result. For a Spend over unconfirmed change, the watched output is the child's change; a null
can mean the parent vanished, the child never appeared, one of its other inputs was spent, or
the watched change was already spent.
The watch does not read the parent's output. If the parent's change output stays unavailable for
the sweep window, the dependent Escape misses the window and an armed node still enters
Lockdown (`DUR-7`).
The child can keep its slot and booking, and a holder of released shares can still use them if
the exact input returns. This watch neither restores the parent nor broadcasts it.
Once delivery is possible, a failure to write any endpoint fact, warning or report is latched,
MUST NOT skip the final poll, and makes the exit `1` even if the backend later observes the
change. A hot TTL normally outlives the Hold plus combine slack — 24 hours by default — and
the watch is a foreground session the Operator keeps alive: there is no daemon, no signal
handler and no second ingress loop.

## `status` and `pending`

**OPR-52** `status` MUST poll every one of the `n` nodes — not a quorum, never through the
coordinator's own view — on `/healthz` for liveness, the Lockdown latch and the wallet
fallback (`API-19`), on `/pending` for accepted candidates, and on `/events` for alerts,
retaining the returned cursor per node. A node that does not answer MUST be reported as
unreachable and MUST NOT be silently dropped from the comparison, and the command MUST NOT
hang on it (`OPS-2`). These polling and cursor duties are subject to `OPR-66`'s retirement
boundary: "MUST stop polling the predecessor's nodes".

**OPR-53** `pending` presents the accepted-candidate set PER NODE and diffs it against the
authorization record (`OPR-54`). Per-node disagreement MUST be presented rather than merged
into one list: one node holding a candidate the others do not is the arm-split shape
`ADR-0012` cares about, and the divergence is itself the signal. The outcomes are: agreed
across all `n`; divergent; unrecognized — present at nodes, absent from the record.

**OPR-54** The **authorization record** is an append-only local file on the coordinator host
in which `spend`, `clawback` and `refresh` write the expected commitment id, the ordered txids,
the display and the time BEFORE the first request byte. One record serves both the `pending`
diff (`OPR-53`) and the alert correlation of `OPR-60`; a second MUST NOT be defined. Its trust
limit MUST be stated plainly: nothing protects it from a coordinator that is already hostile,
so the diff detects a stolen user key and normal PIN used from elsewhere (A3, `OPS-19`) and
not a post-wrench coordinator, whose remedy is the power switch (`OPS-11`).
The refresh no-op is governed by `OPR-65`: "If no coin is eligible after successful
whole-inventory validation, refresh MUST send nothing and write no authorization."

Spend and claw-back MUST also write one versioned ordered input outpoint field in that
same record before the first request byte. Use transaction input order and 36 raw bytes
per input (32-byte txid and 4-byte output index) plus field framing. Write the field only
for Spend and claw-back, and include only their ordered outpoints in it. The other
recorded fields are exactly those specified above. The field is private
and MUST NOT appear in diagnostics (`OPR-8`). It gives the Operator a lead for independent
reconciliation and supplies the input identities for the fresh checks in `OPR-69`.
It supplies no signing authority. A null watch gives no permission to reissue (`OPR-51`).

**OPR-55** `/pending` exposes opaque commitment ids and nothing else (`API-21`). Help text and
the runbook MUST state that an unknown pending id is insufficient to identify coins and that
the Operator MUST NOT guess; the remedy is the known-outpoint claw-back of `OPR-67` against
coins the Operator independently knows are threatened, or a full sweep. No pending-detail
API, journal endpoint or automatic threat discovery MAY be added to close that gap.

## Funding: `receive` and `balance`

**OPR-56** `receive` renders the vault's single deposit address from the sealed definite
descriptor for the sealed network. There is no index: `CHN-3` admits "no derivation path and
no wildcard", so every deposit reuses the one script (`CHN-9`), and help text MUST say so
rather than imply a fresh address. Rendering the address MUST NOT require the federation to be live or the
coordinator to be trusted: a deposit address for a locked-down vault is a real requirement,
being the straggler deposit the Sacrificial drill depends on (`OPS-39`).

**OPR-57** Before the first deposit to a mainnet vault the derived address MUST be re-derived
and compared byte for byte by an implementation-diverse oracle: a pinned offline Bitcoin Core
`getdescriptorinfo` and `deriveaddresses` on the sealed network, compared against frozen
constants. A tool built on the same descriptor library family as the program is a separate
binary but not an independent encoder and MUST NOT be labelled independent; the release
documentation MUST carry a table naming, per verified property, the oracle, its library
family, and which failure classes it detects and cannot detect. This is a correctness check
against a buggy tool, not an adversarial one: a derivation bug sends funds somewhere
unrecoverable and is invisible until it does.

**OPR-58** `balance` lists the vault's unspent coins and their total, including each coin's
confirmation height and remaining chain time. Use `OPR-62`'s population, "the confirmed chain
UTXO set from `scantxoutset`", and its calculation, "Remaining chain time is
`max(0, MTP(P) + duration - MTP(tip))`". Run `OPR-82` over that set: "This contract makes no
mempool-inclusive `gettxout` call and requires no composer empty-set refusal or Escape
preflight." The total MUST sum that entire population and be labelled a confirmed-chain total,
never available-to-spend value. Help text MUST explain that distinction and the population rule
in `OPR-62`: "A confirmed coin whose vault spend is in the mempool keeps counting until that
spend confirms." While that population is unchanged, mempool arrival, eviction and prolonged
residency MUST NOT change the total. Balance MUST NOT add a per-coin mempool mark or make a
mempool-inclusive read.
Balance MUST print the accepted tip's height and MTP. An empty vault MUST list zero coins and
a zero total, without composer refusal. Without a manifest, use `OPR-74`'s network source
and backend identity check.

**OPR-59** `receive` MUST support retiring the vault's address — marking it as no longer to be
used, which is retiring the vault — because a stage's deposit address is retired with the stage
(`OPS-42`) and a migration retires the predecessor's (`OPS-59`).

## Alerts and maturity

**OPR-60** Alert consumption MUST poll `/events` on EVERY node, persisting each node's consumed
events and returned cursor atomically so that a restart neither re-processes nor skips an event
the queue still holds, and reporting a gap it cannot close — `API-18` retains 1 024 events and
drops the oldest beyond that, so losslessness past a long outage cannot be promised — correlate
across nodes — one node alerting while four are silent is a different situation from all five
agreeing — correlate every `UNRECOGNIZED_SPEND` and `RECOVERY_PATH_SPEND` event (`API-18`'s
kinds; there is no sign event) against the authorization record (`OPR-54`), deliver a notification through a channel
the Operator will see when not at a terminal, document a response per alert class pointing at
`13-operations-and-rollout.md`, and state what happens when the notification channel is down
(`F45`). These polling and persistence duties are subject to `OPR-66`'s retirement rule:
"MUST delete everything the program persisted from the predecessor's nodes" and "MUST stop
polling the predecessor's nodes".

**OPR-61** The trust limit MUST be stated: delivery is coordinator-pull (`ADR-0002`), so a
compromised coordinator can suppress alerts. That is accepted for the wrench case — the
coordinator is trusted before it and you already know during it — and the reasoning does NOT
extend to the recovery-key alert (`OPS-3`), which fires when there is no wrench and no reason
to suspect anything; whether that alert needs a coordinator-independent path is `F45`.

**OPR-62** Maturity MUST be computed per coin from the descriptor's recovery lock and the
accepted chain evidence of `OPR-82`, using its predecessor `P` at "`p = max(h - 1, 0)`", and
reported as the earliest maturity across the unspent set — never as one vault-level date,
because the relative lock runs per coin and a straggler deposit starts its own clock.
`CHN-4` owns the "**per-vault** BIP68 time-based relative lock". Let `L` be its descriptor
argument, `duration = (L & 0xffff) × 512` seconds, and `tip` the accepted tip.
The coin's earliest recovery eligibility in the next block has the time condition
`MTP(tip) >= MTP(P) + duration`, with equality passing. Remaining chain time is
`max(0, MTP(P) + duration - MTP(tip))`. Use the closed read surface in `OPR-32`; wall time,
projected 600-second blocks, the confirming block's own MTP (except at genesis) and the next
block's timestamp MUST NOT substitute for this calculation.

[BIP68](https://github.com/bitcoin/bips/blob/master/bip-0068.mediawiki) and
[BIP112](https://github.com/bitcoin/bips/blob/master/bip-0112.mediawiki) supply the time-lock
semantics: the inclusive formula above uses the predecessor's MTP. Recovery uses `CHN-10`'s
"`4224679` exactly, and in general to the sealed `recovery_timelock`". This calculation reports
time eligibility, not signature sufficiency or every other transaction-validity rule; it does
not use the refresh transaction's sequence.

The maturity population is the confirmed chain UTXO set from `scantxoutset` over the vault
script. A confirmed coin whose vault spend is in the mempool keeps counting until that spend
confirms. Mempool arrival, eviction or residency for days MUST NOT remove the coin or restart
its countdown. Earliest maturity is over this chain-unspent set. Maturity reporting MUST run
`OPR-82` on that population independently of composition: "This contract makes no
mempool-inclusive `gettxout` call and requires no composer empty-set refusal or Escape
preflight." Maturity reporting MUST print the accepted tip's height and MTP. Evidence failures
follow `OPR-82`: "The program MUST report the evidence failure; it MUST NOT omit a coin, report
success or present exhaustion as a no-nag-due maturity result." Without a manifest, use
`OPR-74`'s network source and backend identity check.

The countdown MUST be readable without the coordinator being trusted or alive,
from the descriptor backup (`OPS-23`) and a chain view alone, because a dead coordinator is exactly when a vault
drifts.

**OPR-63** Nags fire at thresholds expressed as fractions of the vault's own timelock — 2/3
and 5/6 — never as fixed day counts; on the 180-day default those are day 120 and day 150. On
a 90-day vault a day-120 nag fires after maturity and a day-150 nag never fires, precisely on
the vaults a short timelock makes weakest. The mandatory safety margin (`OPS-6`) is likewise a
fraction (`F46`). A stage-observation run whose Survivor vault crosses the margin MUST be
refreshed or aborted. Evidence exhaustion follows `OPR-82`'s prohibition on presenting it "as a
no-nag-due maturity result".

**OPR-64** This control protects the Operator who looks. It is not a control against a
recovery-key holder who acts, and MUST NOT be written up as one (`SEC-35`).

## Incidents and lifecycle

**OPR-65** `refresh` composes PIN-less vault self-spends in batches. Each batch MUST have
exactly one output to the vault script, paying the sum of its inputs less its fee.
`SPN-43` requires "only as a RefreshRequest, pin-less"; the input limit is `SPN-44`'s
"at most **24** inputs". Sequence and input order follow `CHN-18`: "`nSequence` to `0xfffffffd`"
and "inputs in canonical outpoint order (sorted by txid then vout, no duplicates)". Each
transaction's fee is capped at `refresh_max_feerate ×` its own maximum finalized vsize using the live vault's sealed bounds: `SPN-47` refuses
"`fee > refresh_max_feerate × vsize`" and defines `vsize` as "the refresh transaction's
**maximum finalized vsize**".

After validating the whole inventory, the program MUST select using only its own accepted
chain reads, with `I = refresh_min_interval_secs`:

```
MTP(tip) - MTP(confirming) >= I + min(86 400, I)
```

Only coins meeting this inequality are eligible; equality passes. `confirming` is the coin's
confirming block itself, not its predecessor. The bounded margin is a program constant, not a
manifest amendment or node parameter; `SPN-46` retains "MTP(tip) − MTP(confirming) ≥
refresh_min_interval_secs". The program MUST sort eligible coins by increasing confirming-block
MTP, break ties by canonical outpoint order, and partition that order into consecutive batches
within that input limit, all from one accepted inventory pass. Each batch MUST be filled to
the limit before starting the next; only the final batch may be smaller. A height approximation
MUST NOT replace MTP ordering. Batch membership and sending order follow that age order.
Every eligible coin MUST be included, with no input-value threshold; dust is not grounds for
omission. Existing output validity, checked arithmetic and fee bounds still apply. `OPR-35`'s
vsize bound applies to each batch, not to the whole inventory, so it refuses no refresh for the
number of coins scanned or eligible. An immature
coinbase (`OPR-33`) is never eligible, whatever its age; it is counted with the coins held back
and never refuses refresh, so a valid scan holding only immature coinbases is the no-op below.

If no coin is eligible after successful whole-inventory validation, refresh MUST send nothing
and write no authorization. It reports on stdout that nothing is eligible, with the held-back
count, and exits `0`. This no-op requires a valid nonempty scan, which may hold only immature
coinbases; `OPR-33` still "rejects
duplicates, off-script records and an empty set". Backend failures and invalid inventories
remain errors, not successful no-ops.

Each batch is a separate transaction and a separate `RefreshAuthorization` containing one PSBT;
the program MUST NOT obtain one authorization for several batches. It uses the Refresh arm of
the seam (`OPR-20`: "RefreshAuthorization  = { refresh }") — no Escape, no ladder — and the
relay contracts of `OPR-48`–`OPR-50`. The batch PSBT reaches the signer with every input's full
previous transaction (`CHN-22`, `OPR-24`). After the signer has verified and signed it, every
`non_witness_utxo` is stripped from the batch's wire PSBT and the canonical `witness_utxo` is
retained, as `OPR-46` does for spend, and the full-parent PSBT is dropped; a node refuses a refresh
PSBT that still carries the field (`SPN-8`). `OPR-47`'s expected commitment id is computed over
that exact stripped wire PSBT. Before the first `/sign` byte of each batch, a worst-case request
shell for that batch, with no PIN member and with maximum expiry and fixed nonce and signature
placeholders, and then the actual request must fit the HTTP body cap (`API-4`) and, in their
exact channel-envelope expansion, the authenticated `max_msg_bytes` (`API-6`); oversize is a
local typed refusal of that batch, never a probe that lets a node answer 413. Each batch continues through `OPR-51`'s watch on "output 0
of the transaction for `clawback` and for `refresh`"; this demonstrates broadcast, not
confirmation.

Batch k+1 MUST be sent only after batch k's watch observed it. The first unobserved batch MUST
stop the run and leave all later batches unsent, whether it was locally refused before
sending, refused by a node, a definite no-delivery or inconclusive after the watch. The program
MUST report every batch's outcome as observed, locally refused, refused, no-delivery,
inconclusive or unsent, subject to `OPR-8`'s "those identifiers are redacted from diagnostics
too". Refresh exits `0` only when every batch partitioned from the accepted pass
was sent and observed, or for the no-op above; any unobserved batch makes the exit `1`.
`OPR-51`'s report-write failure still "makes the exit `1` even if the backend later observes
the change".

The program MUST NOT drop an input, split the refused batch or retry because of that refusal. This
includes `REFRESH_TOO_SOON`, `REFRESH_FEE_EXCEEDS_CAP` and `REFRESH_SUBORDINATED` (the refusal
inventory is `API-13`). Stopping later batches does not replace the current batch's endpoint
delivery reducer or conservative watch: `OPR-49` says "The loop otherwise stops only on a
`200` `accepted` whose `commitment_id` equals the locally computed expected id". `OPR-51` says
"the only outcome that authorizes reissuing a signed request" for definite no delivery.

Coins held back for age or margin MUST be reported only by count. `OPR-8` says "those
identifiers are redacted from diagnostics too". Selection and operational outcomes MUST be
independent of fault-list presence, validity and contents: `OPR-9` says "the program MUST NOT
read a fault list or a comparison derived from it to decide what it sends, retries, recomposes,
selects, or reports as the command outcome or exit status". Optional fault-list diagnostics
may use the independently required inventory evidence already read.
This diagnostic feature adds no chain calls.

**OPR-66** `rotate` drives a rotation through the migration tooling (`OPS-59`), with ordering
owned by `OPS-30`: "The order depends on the trigger"; a duress or compromise-signal rotation
"sweeps FIRST and builds the successor after", while a routine rotation "verifies the successor
FIRST".

For a compromise-signal rotation, once the program's own chain view shows every predecessor
coin named by the sweep as spent, `rotate` MUST delete everything the program persisted from
the predecessor's nodes and MUST stop polling the predecessor's nodes. Here spent means absent
from `OPR-62`'s "the confirmed chain UTXO set from `scantxoutset`"; a mempool spend is
insufficient to trigger deletion or stop polling. This includes `OPR-60`'s
"consumed events and returned cursor" and `OPR-8`'s "closed refusal code" in every persisted
container, including copies embedded in audit records. Until this boundary, the ordinary
polling and retention duties remain in force. A node report, submission or acceptance of the
sweep alone does not establish the boundary. The predicate is spending the complete named set,
not a zero predecessor balance; later deposits do not postpone it. No additional confirmation
depth or finality policy is imposed here. Routine rotations and live-vault monitoring retain
their ordinary polling and retention duties.

Sweep-first rotation MUST NOT itself impose Lockdown on the predecessor's nodes: the claw-back
route needs `OPS-15`'s “`t` nodes that are not locked down and that pass the applicable gates,
including retained-history admission.” Retirement MUST preserve the locally
held artifacts and signing access needed to discover and claw back later deposits and coins
unconfirmed at the original sweep. Discovery MUST use the program's own chain view through
`balance` (`OPR-58`: "lists the vault's unspent coins"), independently of predecessor-node
polling. Claw-back uses `OPR-68`'s "stable confirmed inventory" once those coins qualify;
retirement does not extend the composer.

Deletion reaches the program's own state, not backups or notifications already delivered. It
promises neither forensic erasure nor restoration of SILENCE for previously exposed PINs.
Locally produced authorization and migration audit records remain local records, not permission
to retain predecessor node-supplied data in a second container.

**OPR-67** `clawback` is the incident sweep with a **known-outpoint** contract:

```
btc-vault clawback (--outpoint <txid:vout>... | --all | --replace <txid>)
  [--fee-rate-sat-vb <POSITIVE_U64>] --request-ttl-secs <POSITIVE_U64>
  --watch-grace-secs <POSITIVE_U64>
```

plus the artifact, credential, key and backend arguments of `OPR-42`, minus nothing: there is
no PIN (`SPN-50`). Exactly one selection mode is required; `--outpoint` is the one repeatable
flag, exempt from `OPR-5`'s duplicate rule, and a duplicate outpoint VALUE still refuses under
`OPR-68`. It is free-to-act and coordinator-still-trusted, for vault outpoints the Operator
independently knows are threatened, for the whole vault under `--all` when rotating (`OPS-30`)
or when a PIN is forgotten (`SEC-54` rows L4, L5), or under `--replace` to bump one of its own
earlier claw-backs within `OPR-69`'s scope. The named mode can use confirmed coins or one
proved unconfirmed change output under `OPR-68`; it does not turn an opaque pending id into coin discovery
(`OPR-55`).

**OPR-68** The target set `T` MUST be non-empty and each entry unique. With `--all`, `T`
is the stable confirmed inventory `U`; a null for any scanned coin still refuses the whole
inventory (`OPR-33`, `OPR-34`). With `--replace`, `T` is the recorded outpoints of an
eligible earlier claw-back, checked against a fresh confirmed scan under `OPR-69`.
With `--outpoint`, use the
complete scan and independent chain evidence of `OPR-33` and `OPR-82`:

1. When every named outpoint is in the confirmed scan, require a positive mempool-inclusive
   read of each named coin at opening and closing, tagged to the bracket's tip and matching
   its proved script, value and maturity. An unnamed coin is outside only the mempool-liveness
   check. A null for a named coin, an immature named coin or invalid evidence refuses the
   whole request before signing, without a spender lookup or a switch to the unconfirmed
   path.
2. An outpoint outside the confirmed scan is eligible only as the sole named input and the
   pending change of the one resident parent that `OPR-39` steps 1 to 3 prove, including a
   parent spending several mature roots and a scan holding other mature confirmed coins.
   Use exactly one targeted spender lookup, on the first root in canonical outpoint order
   whose opening read is null, and all parent checks in `OPR-39` step 2. Before
   reading a leaf, require the named outpoint to be the verified parent's sole positive
   vault output. The claw-back spends only the named leaf and uses the fee cap of `POL-12`.
   For the leaf, use `OPR-39` step 3: require a positive read at the scan tip with zero
   confirmations and matching script and value, then close the other reads and read the
   closing tip. Retain the verified full parent within `OPR-35`'s bound and attach it under
   `CHN-22`. The budgets of `OPR-84` apply.

For either named path, the program MUST show a separate notice alongside the canonical
`OPR-29` preview stating that it covers only the named coins. On the unconfirmed path it
also carries the lines `OPR-85` names for it. Include it in `OPR-43`'s
checked preview flush before approval. Compare the canonical display under `OPR-45`.

Both paths use `OPR-82`'s shared limit of three fresh brackets in total, including the
positive leaf tip-mismatch trigger in `OPR-39`. An unidentified named outpoint, invalid
named evidence or unsupported shape refuses the entire request before signing or dispatch.
For a missing or invalid named input, report the reason subject to `OPR-8` and direct the
Operator to reconcile independently before reissuing under `OPR-34`; a null supplies no
cause. Apply `OPR-32`'s backend refusal reasons and `OPR-39`'s shape, evidence, availability,
budget and retry refusal reasons on the unconfirmed path. A null, absent spender, malformed evidence or
other terminal refusal triggers no additional tip read. A retry may move to confirmed
composition only on a wholly fresh passing confirmed bracket.

Without a mature root whose opening read is null, the named outpoint is unidentified and
the request refuses. If the parent is replaced, evicted or conflicted, the claw-back cannot
confirm unless that exact change output becomes available again; it also fails if no node
that accepted the parent can assemble (`WTC-24`). The claw-back cannot replace a resident Hot spend (`WTC-25`).
A claw-back over the named leaf can use `OPR-69`'s fee-bump path once the parent has
confirmed and the leaf passes the recorded-input checks. Before the parent confirms,
that mode refuses locally (`F2`).

In all modes the transaction's inputs are exactly `T`, it pays exactly one output to the escape descriptor at
derivation index 0 of the first canonical branch (`CHN-18`), carries no vault change, sets every
`nSequence` to `0xfffffffd` and `nLockTime` to `0` (`CHN-35`), and pays `rate × its own maximum
finalized vsize` without pricing the parent's size. Use the explicit rate for `--replace`
under `OPR-69`. The other modes use the explicit rate or the existing snapshot (`OPR-36`).
Apply the dust and size checks (`OPR-35`) and `POL-12`'s cap. A one-coin vault and a selection covering every coin are
ordinary cases. An immature coinbase is not in `U` (`OPR-33`): `--all` leaves it out and reports
how many it left out. The presence of a proved immature coinbase outside `T` does not itself
refuse the request. An unknown, off-vault or immature-coinbase input, an unstable scan, a
dust failure and a fee failure all refuse BEFORE signing and the network. A spent input
refuses subject to the replacement checks in `OPR-69`.

**OPR-69** The claw-back is composed as a ClawbackRequest (`API-24`), authorized through the
Clawback arm of the seam (`OPR-20`) with the display of `OPR-29`, and relayed under
`OPR-48`–`OPR-50` in `OPR-43`'s order with the PIN step absent: the credential is opened only
after the signer is dropped (`OPR-19`). An `accepted` response is inspected for
`remaining_secs == 0`; a nonzero anomaly is reported and can make the result nonzero only AFTER
the conservative watch, never instead of it. The watch is `OPR-51`'s on output 0.

`--replace <txid>` selects one unambiguous earlier claw-back in this wallet's authorization
record (`OPR-54`) and requires its exact ordered input outpoints and original absolute fee.
Each bump runs a fresh complete confirmed scan and requires every recorded input to be
confirmed and mature at the accepted tip, with a null mempool-inclusive read at both
opening and closing.

If the entry is missing, ambiguous or malformed, or an older entry has no valid input
list, refuse before signing or dispatch. Use the recorded canonical claw-back display
(`OPR-29`) for the original fee. A positive explicit `--fee-rate-sat-vb` is required.

In each `OPR-82` bracket, use `OPR-33`'s chain identity, opening tip and complete scan.
Refuse if any recorded input is absent from the scan, before making any opening target
read. Preflight the single sweep over exactly those recorded inputs under `OPR-35`.
Open only the recorded inputs for mempool liveness. Then validate independent
block-qualified evidence for every scanned coin and require each recorded input to be
mature at the bracket's tip. Failed evidence or an immature recorded input refuses
before any closing target read. After those checks, close only the recorded inputs'
mempool-inclusive reads and take the closing tip read under `OPR-82`.

At either target read, a well-formed positive reply tagged to another tip invalidates
the bracket and starts fresh subject to the shared three-bracket limit. A same-tip
positive read or malformed reply refuses before signing, with no diagnostic read or retry.
A null supplies no spender identity or reason to reissue. Do not call the targeted spender
lookup.

Supply the full verified previous transactions of the recorded inputs to the signer
under `CHN-22`. Compose over exactly those recorded inputs and price the one escape
output under `OPR-68` at the explicit rate. Refuse unless the new absolute fee is strictly
greater than the recorded fee and passes dust, size and `POL-12`. A bump priced against
the recorded fee can still fail the backend's replacement test against the actual
resident. The nodes are the authority on whether it is a replacement (`WTC-25`), and each
node decides from its own view alone: the request names no earlier transaction, since
`API-24` gives it "`clawback` (required, base64 PSBT of the user-signed sweep to the escape
wallet), `nonce`, `expiry`, `policy_version` and `coord_sig`". Where a recorded input reads
absent from a node's mempool-inclusive prevout read, `SPN-50` says "the node MUST apply
`WTC-25`'s test — the resident is a vault-authorized claw-back over exactly these ordered
outpoints — or refuse `UNKNOWN_INPUT` / `replacement_inputs` (`API-14`)", which is the
answer when the earlier claw-back has confirmed. Where every recorded input reads unspent
at a node, as when the earlier claw-back never became resident there, that node cannot
tell the bump from a fresh claw-back: it evaluates the request as one under `SPN-50` and,
with every other check passing, signs it and answers `accepted`.
The record provides no defence against a hostile coordinator host. Help text MUST
describe the scan and fee-bump limits and state that a claw-back is pin-less.

**OPR-72** `recover` runs with NO live federation: it parses the sealed descriptor from the
cold artifacts, identifies the recovery branch and its relative timelock, verifies maturity
per coin under `OPR-62` ("from the descriptor backup (`OPS-23`) and a chain view alone"), using `OPR-82`'s
independent evidence ("This contract makes no mempool-inclusive `gettxout` call and requires
no composer empty-set refusal or Escape preflight"), composes the 2-of-3 spend with the correct
`nSequence` (`CHN-10`), and drives signature collection to broadcast. A premature attempt MUST
fail at composition with a clear message rather than being rejected by the network as non-final.
Without a manifest, use `OPR-74`'s network source and backend identity check.

**OPR-73** The recovery signing artifact is a PSBT file carrying every input's full previous
transaction. Each recovery-key holder MUST verify, from the descriptor backup they hold
(`OPS-23`) and their own chain view: that every input is a coin of that descriptor, that the
destination is the one the Operator named to them out of band, and that the transaction pays
nothing else; a holder asked to sign anything else refuses. The flow MUST work with the three
holders on three machines exchanging the file; a rehearsal that puts all three keys on the
Operator's laptop tests the code path and not the arrangement it depends on (`OPS-58`).

**OPR-74** `recover` MUST work from a pre-current-revision manifest (`OPR-12`) AND from the
descriptor backup plus a chain view with no manifest at all, because the descriptor backup is
promiscuous (`OPS-23`) and the manifest is not. Without a manifest, `balance`, maturity
reporting and `recover` MUST read `OPS-23`'s `descriptor-backup.json`, taking both the vault
descriptor and `network` from that one file, accepting only `MAN-14`'s network values. Before any other chain read they MUST check backend chain identity against
that network as in `WTC-3`: "the backend's reported chain equals the sealed `network`, and on
signet its `signet_challenge` equals the default public signet's". They MUST refuse a backup
without a network or with an unsupported value, and MUST fail visibly on a backend identity
mismatch before recovery signing or broadcast. The backup's network is the expected network
for this check; no manifest is required.

**OPR-75** Recovery is the one command that broadcasts (`OPR-1`), through its own broadcast
client outside `OPR-32`'s funnel, which admits no broadcasting method; it never talks to a
node, so loopback binding does not obstruct it.

**OPR-76** Help for every incident command MUST cite the coercion procedure's ordering
(`OPS-11`–`OPS-16`): power off the coordinator first, do nothing while captive, verify
Lockdown by `/healthz` only.

**OPR-77** A vault sealed under a revision whose program lacks a live command exits through the Recovery branch
as each coin matures, not by rotation, because rotation's sweep spends through the old
vault's Normal path, which a newer program cannot reach (`OPS-31`).

## The configurable timelock

**OPR-78** The recovery timelock is per vault, chosen at the ceremony. There is NO hard floor:
the choice stays the Operator's. On mainnet a below-default value requires a typed
confirmation containing the VALUE in human units — never a fixed word, because a wrapper
pipes a constant — and the confirmation is recorded in `ceremony-state.json` (`MAN-29`) so an
auditor sees deliberateness; the manifest carries only the value, as `MAN-5`'s convenience
field. Signet and regtest warn only. The ceremony displays the duration and the earliest
expected maturity in human units, as "earliest maturity for coins confirmed now". The template
parser's check on the timelock is a range check (`CHN-4`), not equality with a constant;
equality with the manifest is checked at `finalize` and at live-vault construction (`OPR-13`),
and every arithmetic that mentions 180 days is a default, not a rule.

**OPR-79** The timelock and the ladder ceiling (`ADR-0016`) are asked as ONE ceremony question
that displays both resulting values — the lock in days and the ceiling as a percentage with
its worst-case fee on a stated sweep — while remaining two independent manifest fields; the
ceremony MUST NOT close the pair with separate prompts, because each is only meaningful
beside the other.

## Ceremony residue

**OPR-80** An interrupted finalize can leave its private staging directory behind, holding the
same coordinator key and node secrets as the sealed output. The ceremony documentation MUST
disclose that residue and tell the Operator to inspect and remove it. A retry MAY reclaim only
a staging directory proven not to belong to a live invocation; a process id in the name is
NOT proof, because ids are reused (`MAN-32`).

**OPR-81** Every property the ceremony or the program claims to have verified with an
"independent" tool MUST name the oracle per property; the word is reserved for implementation
diversity, and "separate binary" is used where that is all the evidence provides (`OPR-57`,
`MAN-37`).
