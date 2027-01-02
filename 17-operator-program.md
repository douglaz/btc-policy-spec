# 17 — The operator program

The coordinator-side program an Operator runs, `btc-policy-operator`: what it may and may not
do, how it loads a sealed vault, the user-signer seam that a hardware device replaces, the
composer and its read-only chain view, and each command with its delivery and watch semantics.
The commands are:

| group | commands | owner |
|---|---|---|
| ceremony | `key new`, `setup` | `OPR-88`, `OPR-89` |
| spending | `spend plan`, `spend submit`, `freeze`, `refresh plan`, `refresh submit` | `OPR-42`–`OPR-51`, `OPR-90`, `OPR-65` |
| test signing | `test-sign` | `OPR-30` |
| reading | `status`, `pending`, `watch` | `OPR-52`–`OPR-55`, `OPR-87` |
| funding | `receive`, `balance` | `OPR-56`–`OPR-59` |
| cold path and lifecycle | `recover plan`, `recover finalize`, `backup challenge`, `backup verify`, `retire plan`, `rotate` | `OPR-72`–`OPR-75`, `OPR-92`, `OPR-93`, `OPR-66` |
| escape wallet | `escape-wallet init`, `escape-wallet serve` | `OPR-86`, `OPR-91` |

Every command but the two escape-wallet commands is the coordinator's. The escape-wallet
commands belong to the escape wallet's custodian (`OPS-60`) and run on that custodian's machine,
never on the coordinator host. Node behaviour is cited, never restated. Nothing here is
interoperability-critical except what it sends on the wire (`08-wire-contract.md`); the rest is
what a coordinator must do to be safe to hold the user key and hear the PIN.

## Program-wide

**OPR-1** The operator program is the coordinator (`DOM-3`). It composes transactions,
operates the user key, authenticates its requests to the federation, and pulls from the node
read surfaces. It MUST NOT combine partial signatures, finalize, or broadcast; no broadcast
call MAY be reachable from any production path rooted at a spend, freeze or refresh command
(`OVR-2`). `recover finalize` is the one coordinator command that legitimately finalizes and
broadcasts (`OPR-75`). `escape-wallet serve` is not a coordinator command: it submits only the
package of `OPR-86`, on the escape wallet's own backend (`OPR-91`).

**OPR-2** No HTTP response from a node is success, quorum proof, or proof that the exact
request was delivered. A command reports success only after its own chain backend observes
the node-side broadcast (`OPR-51`: "Success is a non-null result matching both that output's
composed value and script"); refresh requires `OPR-65`'s "every batch handed to it was
sent and observed". The exception is `OPR-65`'s successful refresh no-op:
"If no coin is eligible after successful whole-inventory validation, refresh MUST send nothing
and write no authorization."

**OPR-3** Every secret path is an explicit argument with no default, adjacent-file, environment
or argv fallback. No secret byte MAY appear in `argv`, the environment, logs or CI artifacts.
The non-secret artifact directory and the coordinator credential are two separate arguments;
the credential is never formed by joining a name onto the artifact directory (`OPR-14`).

**OPR-4** Exit status is exactly: `0` — the command's own chain backend observed the exact
expected effect (for refresh, `OPR-65` requires "every batch handed to it was sent and
observed"), or refresh completed `OPR-65`'s no-op ("reports on stdout that nothing is
eligible, with the held-back count, and exits `0`"); `2` — grammar or usage error; `1` — a
local refusal, an attributable no-delivery, or an inconclusive watch; `3` — a reporting
command (`status`, `watch`, `backup verify`) ran to its end and found an unhealthy, attention
or incomplete result, as specified by `OPR-52`, `OPR-87` and `OPR-92`. Reporting commands may
send read requests. A reporting command refused locally, before or during its run, exits `1`.
A command that sends a write request to a guardian, writes a ceremony artifact or broadcasts
never exits `3`. `setup` exits `0` only when it has seen every guardian
serve (`MAN-36`). For a command that prepares a local artifact (`key new`, `spend plan`,
`refresh plan`, `recover plan`, `test-sign`, `backup challenge`, `retire plan`, `rotate plan`,
`escape-wallet init`), `0` means its outputs were all written and flushed. `recover finalize` without
`--broadcast yes` exits `0` when the final transaction was written and passed `OPR-75`'s acceptance
test; `OPR-75` gives the one other case. A reporting command
that ran to its end with no result covered by `3` exits `0`. See `OPR-92` for the evidence required
for `backup verify` to exit `0`. A preview and an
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

**OPR-6** Confirmation text and the PIN MUST be read through one direct,
unbuffered file-descriptor reader, one byte at a time, wiping scratch on every exit path: no
buffered reader, no locked-stdin handle, no prefetch past the terminator into a non-zeroizing
owner. Echo control applies only when the descriptor is a terminal. The reader performs
exact-cap lookahead: only a newline or end of input is admissible at the cap, and cap+1
refuses rather than authenticating the prefix. Prompting order is echo off, checked prompt
write and flush, direct read, checked restore. No secret byte MAY be echoed before the guard
exists, and a failed UTF-8 conversion MUST recover the bytes into a zeroizing owner.

**OPR-7** A terminal-restore failure, or an empty PIN on a command that reads a PIN for a request
(`spend submit`, `freeze`, `rotate sweep`), terminates the command before the
coordinator credential is opened, before the request or nonce is constructed, before any
node's PIN attempt budget is consumed, and before `/sign`. The read-only composition RPCs of
`spend plan` and the user signature have by then already happened. `setup` reads both PINs under `MAN-20`, and the same
failure ends it before any guardian is prepared. No other command reads a
PIN. Destructor-based restoration is only the
unwind fallback; a signal that kills the process may prevent it, and the documented recovery
is a terminal reset.

**OPR-8** Diagnostics MUST NOT reflect peer-chosen bytes, except for the closed refusal code
as treated below and the validated fault-list rendering permitted in the next paragraph.
A node's refusal `check` and `detail`
MUST NOT be retained or printed — a hostile node can echo the plaintext PIN into them
(`API-16`: "a hostile node could echo the PIN into them"); only the closed refusal code is
retained, and the explanation beside it is locally authored. A chain backend can place a chosen
64-hex string in a syntactically valid txid, block hash or outpoint, so those identifiers are
redacted from diagnostics too. The one exception is `OPR-72`'s refusal, which names coins that the
same run has proved under `OPR-82`: each such txid is the hash of a creating transaction that the
program itself checked, and `recover` reads no PIN.

The operator program MAY render a fault list validated under `API-16` only on a live interactive
terminal, in locally authored words attributed to the node, beside its own evaluation of the same
items where it can compute one. It MUST suppress the list when the output receiving it is not a
terminal. It MUST NOT write the list or any comparison derived from it to logs, artifacts or
persisted state. No other peer-chosen bytes gain permission to be printed or retained, with one exception: the watch
file of `OPR-87` retains one number of each node, its event cursor, and no output prints it. A node
that received a PIN can write it there, so the file is readable by its owner alone and is deleted
with the rest at `OPR-66`'s boundary.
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
one sealed-set directory the caller names outright (`--sealed`): the program MUST NOT infer a
ceremony root or a subdirectory. Its authority is exactly `manifest.json`, `descriptor.txt`, `wallet-id.txt`,
`manifest-hash.txt` and `coordinator-auth.pubkey` (`MAN-33`), each read as trimmed text. It MAY
also verify the other public files of the sealed set against `backup-index.json` and refuse the
set when one fails, except `wallet-policy.json`, whose fault or absence refuses only a command that reads it
(`OPR-94`), but it MUST NOT take a hash-bound value from them. It MAY read a value that
is not hash-bound from the set's `configuration.toml` only as a default the Operator can
override on the command line, never as authority. The set holds no secret (`MAN-33`), the
coordinator credential is never read from it, and a file beside the public artifacts that
names a secret, such as a decoy `coordinator-auth.secret`, MUST be ignored, because the
credential is stored elsewhere (`OPS-24`). `wallet-policy.json` is read only for the derivation
fields of `OPR-94`, and is no authority either.

**OPR-11** The manifest revision MUST be checked first, from a minimal JSON envelope rather
than the decoded current schema, and MUST precede every current-field error, hash error,
sibling artifact read and socket. Only the current revision (`MAN-3`) may become a live
vault; an older manifest is never hash-authenticated under its own layout.

**OPR-12** A manifest of an older revision from `4` upward MUST still parse, syntax-tolerantly
with every field defaulting, for the cold path (`OPR-75`); revisions `1`–`3` are refused
outright (`MAN-3`: "No vault was ever sealed at revision 1, 2 or 3"). A later revision's
program keeps operating a revision-4 vault's cold path (`OPS-31`), and the descriptor backup
(`OPS-23`), including its network, suffices for it (`OPR-74`).

A set of the current revision may have been sealed by an earlier version of the program that lacked
a check added since. `recover plan` and `recover finalize` with `--sealed` MUST leave out such a
check where Recovery does not depend on it. A repeated channel key (`NCH-6`) is one: Recovery uses
no channel key. Live-vault construction applies the check (`OPR-13`, `MAN-41`), so such a vault is
operated by the version that sealed it, or left through Recovery.

**OPR-13** Live-vault construction runs the endorsed phase of `MAN-41`'s shared validator. It MUST
refuse unless all of the following hold, checked before any network I/O: (1) `descriptor.txt` parses
as a definite descriptor whose canonical rendering equals the manifest's `vault_descriptor`; (2) it
parses as a vault template (`CHN-1`); (3) the wallet id recomputed from it (`CHN-6`) equals both
`wallet-id.txt` and the manifest's; (4) the manifest's `t`, `n`, `recovery_timelock` and node-entry
count equal the template's — the descriptor is authority, the manifest the claim; (5) `network` is
one of the three accepted values (`MAN-14`) and the escape and every hot-allowlist descriptor carry
that network's key flavour (`POL-8`); (6) `coordinator-auth.pubkey` parses as a compressed point and
equals the manifest's; (7) every node entry's `node_id` equals its index, its signing key
equals the descriptor's key at that position, and it pins at least one endpoint that parses as
a socket address; (8) the manifest hash recomputed from the manifest's own fields (`MAN-2`)
equals both `manifest-hash.txt` and the manifest's; (9) every node's channel endorsement
verifies over that hash (`MAN-6`).

**OPR-14** The **coordinator credential** is a separate type loaded from a second explicitly
named path (`--key`), the owner-only file `key new` wrote (`OPR-88`). Loading MUST derive its public key and MUST refuse — not warn — if it differs from
the manifest-pinned key. It holds only zeroize-on-drop bytes, is not printable, and the loader
erases its own copy of the parsed key on failure as well as success. It MUST NOT be reachable
from the object the signer consumes.

**OPR-15** A live vault retains, and only retains: `wallet_id`; the recomputed `manifest_hash`;
the definite descriptor and its parsed template; the policy parameters (vault descriptor,
allowlist with the escape descriptor appended, escape descriptor, `max_derivation_index`,
`hot_max_per_tx`); `network`; `escape_feerate_floor`; `escape_coverage_pct`; the authenticated
`max_msg_bytes` through a checked width conversion; `policy_version`, `refresh_min_interval_secs`
and `refresh_max_feerate`, each hash-authenticated by check (8) like every other preimage field
(`MAN-2`); the coordinator public key; the pinned endpoints in node and endpoint order. It holds no
secret.

**OPR-16** Every secret file — the coordinator credential, the user key, the backend cookie,
a file of read credentials (`OPR-52`), and on the escape wallet's machine the session credential
and the TLS seed (`OPR-91`) —
MUST be opened without following a final symlink and without blocking on a FIFO, then proved a
regular file that is owner-only from the OPENED file's own metadata, so both checks describe
the bytes actually read. The text is zeroizing all the way to the caller, and a read sizes its
buffer from the open file so no reallocation leaves an un-wiped prefix. One reader serves all
of them, so they cannot drift on which paths they refuse. Every secret file the program
writes (`OPR-88`, `OPR-91`) is created exclusively, owner-only from birth, without following a
final symlink, and never over an existing file.

**OPR-17** The backend authentication **cookie** (`--core-auth`, one `user:password` line,
which Bitcoin Core's own cookie file also is) MUST be capped at 4 096 bytes: one `cap + 1`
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

**OPR-19** The user key and the coordinator credential are never open in the same command:
only a signer opens the user key (`test-sign`, `OPR-30`, or a hardware signer, `OPR-31`), and
no signer opens the credential; `spend submit`, `freeze` and `refresh submit` open the
credential and never the user key (`OPR-43`). The credential is dropped before the first
request byte (`OPR-47`).

## The user-signer seam

**OPR-20** Authorization crosses one labelled object with the arms split by request type, and
it is frozen at these two arms — no renaming, no third arm, no extra method, no PIN
material:

```
UserAuthorization    = Spend   { wallet_id, SpendAuthorization }
                     | Refresh { wallet_id, RefreshAuthorization }
SpendAuthorization   = { spend, escape }     // two PSBTs
RefreshAuthorization = { refresh }           // one PSBT
UserSigner.authorize(&UserAuthorization) -> Signed | Error
```

Both arms ship together even where a command does not exist yet, because an
interface missing an arm needs a method later and that retrofit is what the seam exists to
prevent. The object crosses as a file: `spend plan` and `refresh plan` write it as
`request.json` beside the PSBTs it names, and every signer reads it from there. It is public:
it carries no key, no PIN and no coordinator authentication.

The seam's validation and display (`OPR-23`, `OPR-29`) need no key, so they can run, and
SHOULD also be run, in a separate key-less validator that loads the sealed vault itself and reads
`request.json`, before any device is asked to sign. That validator is a separate binary, not an
independent oracle unless `OPR-81` can name its implementation diversity.

Before a hardware signer (`OPR-31`) the validator is a duty: it MUST pass over the complete group
before the device signs the first member. The device cannot stand in for it. It reviews one PSBT at a
time, does not know that a Spend needs an Escape, and does not show every output (`SEC-55`), while
the validator reads the whole group and shows all of it (`OPR-29`). The validator SHOULD run on a
machine other than the coordinator, from that machine's own copy of the sealed set, and hand the
files it passed to the device itself. On the coordinator host it catches a mistake there and nothing
that a compromised host wants to hide.

**OPR-21** No PIN and nothing PIN-dependent crosses this interface. Silence is structural
here: the seam never receives the input a signer would have to branch on.

**OPR-22** The arm tag and `wallet_id` are caller-supplied display and lookup hints carrying no
authority; no signature commits to either. A signer MUST authenticate wallet membership, the
transaction class and every role it can derive from the sealed state it loaded itself, and
MUST refuse a PSBT whose inputs are not that vault's, whatever the label says.

**OPR-23** A signer MUST validate the whole group before the first signature exists, in this
order: (1) each member (`OPR-24`); (2) the group shape and each member's version, `nLockTime` and
`nSequence` (`OPR-25`); (3) the display (`OPR-29`); (4) every sighash message for every input of
every member; only then (5) the signatures. No error path returns a partially signed group, and the
caller's own PSBT objects are left untouched: only validated clones are normalized and signed.

**OPR-24** Per-member validation, all against the full previous transaction (`CHN-22`): input
and output maps match the unsigned transaction's counts; no input carries a `scriptSig` or a
witness; no outpoint repeats; a declared sighash type is `SIGHASH_ALL`; `non_witness_utxo`
is present, hashes to the input's txid, and its `vout` is in bounds; the mandatory
`witness_utxo` equals that canonical output exactly; a supplied `witness_script` is the sealed
one; no global extended public key (`PSBT_GLOBAL_XPUB`) is present, which binds the composers and the
validators, while a guardian ignores that field (`SPN-8` has what it refuses); inputs
and outputs sum under checked arithmetic; outputs exceeding inputs is a refusal, not a wrap.
Derivation fields (`OPR-94`) that are well formed as `SPN-8` has it are accepted in any input and output,
and no check compares their values with anything. A malformed one is refused, one with a 65-byte key
among them: no signer of a P2WSH input writes such a key.
The member's fee, its outflow (outputs minus outputs paying the vault descriptor), its class
and its outpoint set are derived from that one canonical source, and the policy evaluation
(`03-policy-checks.md`) runs on the normalized clone.

**OPR-25** Exactly one Spend group shape is admissible:

| shape | condition | labels |
|---|---|---|
| `(Hot, Escape)` | both input sets non-empty and equal | `primary hot-destination transaction`, `escape-destination transaction` |

Anything else is refused before signing; a self-paired request — the same transaction in both
positions — and an `(Escape, Escape)` pair are refused shapes (`CHN-23`). A Refresh arm's
single member must classify `Refresh` and is labelled `vault-refresh transaction`. A
signer MUST check the Escape against `CHN-15`'s "every input's `nSequence`
to `0xfffffffd`" and against `CHN-18`'s version 2 and `nLockTime = 0`, and refuses a fault in any of
them.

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

**OPR-30** The software signer is `test-sign`, a test signer:

```
btc-policy-operator test-sign --sealed <DIR> --key <PATH> --psbt <PATH> [--psbt <PATH> …]
```

It MUST refuse, before it opens the key, a vault whose sealed `network` is `bitcoin`, and no flag,
environment variable, configuration value or file MAY override that refusal. A mainnet vault is
signed only by a hardware signer (`OPR-31`). This refusal is the program's own; `MAN-14`'s pilot
setting binds guardians, not this command.

It MUST validate and display the group before opening the key: use `OPR-23` and `OPR-29` for a
Spend or Refresh, and the holder checks in `OPR-73` for a Recovery artifact or backup challenge.
It then reads the scalar from one explicitly named owner-only file (`OPR-16`) and proves it
derives the sealed descriptor's user key for a Spend or Refresh, or one of its recovery keys
for the cold artifacts. It cannot know the destination and the highest fee named to the holder: the
holder makes those two comparisons of `OPR-73` before running it. It lets the scalar reach no log, artifact or error. It signs only inputs whose
canonical output script is the sealed vault script; an input that is not is a refusal, not a
skip, because a group with an unsigned input is the partial authorization the seam forbids.
Every signature is ECDSA `SIGHASH_ALL` over the P2WSH sighash under the sealed witness script
(`CHN-11`). It rewrites each named PSBT in place only after every PSBT it was given has
validated and signed, opens no network connection, and never opens the coordinator credential
(`OPR-19`).

**OPR-31** A **hardware signer** replaces `OPR-30` and nothing else: `spend plan` and
`refresh plan` export the PSBTs, the device displays and signs them, the signed PSBTs come back
to `spend submit` or `refresh submit`; on a mainnet vault it is the only signer; a per-PSBT device
takes the members one after the other and the seam survives unchanged. A device that signs by
registered BIP-388 wallet policies needs a vault sealed with the option of `MAN-47`. The hand-off
SHOULD reuse the Operator's existing PSBT tooling rather than add a dependency (`OPS-46`), and that
tooling MUST return the partial signature and not finalize the input (`OPR-24`). Choosing a vendor
and on-device multisig UX are out of scope; this document names no device.

**What the device shows.** For each transaction it signs, the device MUST show the destination and the
amount of every **external output**: every output whose script it has not itself derived as an address
of its registered policy. A device that blind-signs what the coordinator composed defends nothing
against a compromised coordinator (`SEC-43`) and MUST NOT be used. The device is not required to show
that a Spend has an Escape, and none that reviews one PSBT at a time can.

**What the user checks.** For a Spend the user MUST see two reviews and compare each:

- the Hot's external destination and amount with the payment they intend;
- the Escape's destination with the escape address in their own written record, made from the escape
  wallet and never from the coordinator. `OPR-37` always pays "derivation index 0 of the first
  canonical branch of the sealed escape descriptor", so the record is one address;
- every output shown as the user's own with the vault's one address (`OPR-56`), whatever name the
  device gives it.

A user who has seen the Hot and no Escape MUST NOT let the signed file leave the device's side of the
hand-off. If it may have left, that Hot stays usable until one of its coins moves, and the user MUST NOT
sign another Escape over any of the same coins unless they still accept that payment (`SEC-55`), except to
freeze (`OPS-74`). A confirmed Refresh of one of those coins ends the exposure. A
Refresh is one review, of one output to the vault's address.

**What enforces the pair.** Not the device. See `CHN-23` for who does, and `SEC-55` for what a
compromised coordinator can still obtain and what the screen leaves out.

## The composer and its chain view

**OPR-32** The program's chain backend — the one every coordinator command reads through:
composition in `spend plan` and `refresh plan`, the watch of `OPR-51`, `balance`, maturity
reporting and `recover plan`, and the chain reads of `recover finalize` — MUST be a closed,
read-only set of exactly eleven
methods: `getblockchaininfo`, `getbestblockhash`, `scantxoutset start` over the definite vault script
and `scantxoutset status` only,
`gettxout(txid, vout, true)`, `getblockhash(height)`, `getblock(blockhash, 0)`, block-qualified
`getrawtransaction(txid, false, blockhash)`, `getblockheader(blockhash, true)`,
`estimatesmartfee(6, "CONSERVATIVE")` and
`getmempoolinfo`, and the targeted `gettxspendingprevout` lookup below, through one private funnel with a fixed request id under Basic auth with no
CR or LF. No generic method string, no batch, no wallet endpoint, no mutating or broadcasting
method, no cache, no background work: a scan belongs to the command that started it (`OPR-50`).
A `null` result is admissible only for `gettxout` and `scantxoutset status`. The design is safe
only while the set stays read-only: one mutating method reopens delivery semantics.

Only the walk of `OPR-82` may call `getblock`, and only at verbosity 0. A serialized block is at
most 4 000 000 bytes by consensus, so its hex always fits `OPR-50`'s 16 MiB reply cap. The decoded
verbosities can exceed that cap on a valid block, which would end the walk and lose the scan.

Two paths sit outside this funnel, each with its own client and none reachable from it:
`recover finalize`'s broadcast client (`OPR-75`); and, on the escape wallet's machine and
against the escape wallet's own backend, never the coordinator's, the package submission of
`escape-wallet serve` (`OPR-86`, `OPR-91`).

Only `OPR-39` may call `gettxspendingprevout`. Request exactly one outpoint with positional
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
outpoint order, and no composer omits a scanned coin from that validation. The Spend composer
chooses its inputs by the bounded selection of `OPR-83`, over this inventory and the one resident
parent's change of `OPR-39`; a coin it leaves out is still validated and still counts in its floor.
Refresh instead applies `OPR-65`'s age filter: "Only coins meeting this inequality are eligible;
equality passes." The entire stable confirmed inventory MUST be validated before any refresh
filtering; age filtering MUST NOT narrow a spend's or its mandatory Escape's inputs. `DUR-22` says
"Apply the protected-value rule independently of which coins the coordinator includes (`OPR-33`)."
Each inventory pass invokes `OPR-82`'s "over a caller-supplied coin set inside one tip bracket",
including "at most three brackets per invocation may open at the same tip" and "The
chain info MUST NOT report initial block download". Before other chain reads, the composer validates
chain identity as a node does (`WTC-3`: "the backend's reported chain equals the sealed `network`,
and on signet its `signet_challenge` equals the default public signet's"). It sorts the scan and
rejects duplicates, off-script records and an empty set, runs the zero-amount two-shape preflight
subject, for a Spend, to `OPR-35`'s per-candidate rule (for a Refresh, to its per-batch rule), opens
the candidates that path requires, resolves grouped block-qualified full parents through the
evidence contract, and closes the required confirmed-path candidates before the bracket closes. That
path accepts only if every closing value and script equals its opening read. A confirmed-path coin
needs more than zero confirmations.

An **immature coinbase** is an output of a coinbase transaction with fewer than 100 confirmations
at the accepted tip; one confirmed at height `h` has 100 at tip height `h + 99`. It lies outside
the stable confirmed inventory, which `WTC-28` defines as "every confirmed, mature (at least 100
confirmations for a coinbase), mempool-unspent output paying the vault script", so leaving it out
is not omission. Its chain evidence is validated like every scanned coin's. Where the mode
requires mempool-inclusive reads for it, a failure in its reads or evidence refuses the
whole inventory as any coin's does; only a coin that passes is left out.
Whether a coin is a coinbase's output is read from the creating transaction `OPR-82` already
obtains. Spend and its mandatory Escape do not spend it, and `OPR-38` counts its value in a
second coverage check; refresh never selects it (`OPR-65`). An immature coinbase refuses no command
by being present: spend refuses only on `OPR-38`'s second check. When leaving them out empties the
inventory, a spend refuses with that check's report. The node's denominator still
counts it (`DUR-22`).

For each confirmed coin with a required positive opening read, the composer MUST compare its
opening value and script to the creating transaction's referenced output. These comparisons
are composer preconditions, separate from the independent evidence contract. For an unconfirmed
path's root whose opening read is null, also use the complete scan's value and script under
`OPR-82`. Include verified immature coins in the opening comparisons where the path requires their
positive opening reads.

**OPR-82** The program MUST validate independent chain evidence over a caller-supplied coin set
inside one tip bracket. That set is the **scanned inventory**: the result of one complete full scan
(`OPR-50`), brought forward to the tip block by block. Where another clause of this document names
the scan's coins, rows, anchor or tip, it means this inventory and the block it stands at.

**The walk.** A complete scan is a valid starting inventory at its own `(height, hash)` while that
block is on the active chain, however many blocks have arrived since it began. Until
`getbestblockhash` returns the block the inventory stands at, take the next height, however many
that needs. Resolve its `getblockhash` and obtain `getblock(blockhash, 0)`. The header MUST hash to
that block hash and name the inventory's block as its previous block, and the transactions MUST give
the header's merkle root. Then, for each transaction in block order, remove every inventory coin its
inputs spend and add every output paying the vault script, a coinbase's included, with its outpoint,
height, value and script. The inventory then stands at that block. The previous-block checks and the
bracket's tip reads below supply `WTC-12`'s "three checks". Coins leave by outpoint, so the walk
needs no prevouts.

**Losing the inventory.** Discard it only on proof that the block it stands at has left the active
chain: `getblockhash` at its height returns another hash, or none because the chain is now shorter.
That one check covers the scan's own block and every walked block, since each is its ancestor. Then
scan again. Make this check whenever no block occupies the next height, or a walked header does not
name the inventory's block. If the inventory's block is still active, then in the first case report
it and read the tip again after a retry delay of `WTC-4`, and in the second refuse: the reply is bad
evidence. Any other error reply, and any reply that fails another check of the walk, is also a
terminal refusal.

**Unanswered calls.** From a complete scan until a bracket is accepted and any fee reads after it
are done, a call is **unanswered** when its deadline passes or its connection is lost before the
complete reply, or when the backend replies that it can serve no call at the moment. In Core those
replies are error −28 while it starts and HTTP 503 while its work queue is full. An unanswered call
proves nothing and has not failed. Keep the inventory and any open bracket, report it, and repeat
the same call with the retry delays of `WTC-4`. Otherwise one timeout among a bracket's many calls
would cost a scan of hours.

**The bracket.** Open a bracket only when the inventory stands at the tip. The caller supplies each
coin's outpoint, confirmation height, value and script from the inventory, and fresh reads of the
chain info and the before-tip. All evidence reads MUST belong to that bracket, before its closing
tip read. Accept only a coherent view: the chain info's tip, the inventory's block, the captured
before-tip, every other tip read and the closing tip MUST agree. The chain info MUST NOT report
initial block download. A coherent backend that is behind but does not report that flag can pass;
this contract imposes no freshness threshold. This contract makes no mempool-inclusive `gettxout`
call and requires no composer empty-set refusal or Escape preflight. `balance`, maturity reporting
and `recover` MUST use this contract without composer preconditions, including the
mempool-spent-coin refusal of `OPR-34` ("MUST refuse the WHOLE inventory").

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

Missing, stale, inactive, malformed, mismatched or failed evidence invalidates the whole evidence
set, never a reason to skip a coin or call it too young. Observed tip movement invalidates the
bracket; only observed tip movement permits a fresh bracket and new evidence. This includes movement
in the chain reads governed here and the positive leaf tip mismatch specified by `OPR-39`. A null
provides no evidence of tip movement. Discard every observation of the invalidated bracket and keep
the inventory. Bring it forward by the walk, then start the next bracket from fresh reads. In a
bracket, every other error is terminal; an unanswered call is not an error. An erroneous header
alone is not observed tip movement and does not authorize a retry.

For every caller, at most three brackets per invocation may open at the same tip, with no sleep,
backoff or scheduler between brackets. A new block always earns a fresh bracket, so ordinary block
arrival never exhausts this limit. A backend that keeps reporting movement but shows no new tip
does. Report each discarded bracket, each discarded inventory and the height each walk has reached
as it happens. The Operator can stop at any point (`OPR-50`). The `OPR-50` deadlines apply per call
without an additional invocation deadline. Exhaustion is a local refusal with exit `1`, not an
inconclusive watch. The program MUST report the evidence failure; it MUST NOT omit a coin, report
success or present exhaustion as a no-nag-due maturity result.

**OPR-34** Subject to the `OPR-39` Spend case, a scanned confirmed vault coin absent from the UTXO
set at the same tip MUST refuse the WHOLE inventory — never silently omit it, never diagnose "wait
for confirmation" on absence alone, because the conflicting spend may never confirm — and MUST tell
the Operator not to reissue until independent chain reconciliation accounts for that coin. Selection
under `OPR-83` leaves out only coins whose reads passed; a coin that reads null is never left out,
and under `OPR-39` it is either an input of the proved parent or a refusal. A Spend composed over
only the remainder can leave an under-covered Escape. A coin mempool-spent by a prior vault spend is
the common case, has no protocol time bound, and lasts as long as that spend stays resident;
eviction does not prove the already-authorized bytes cannot return (`F2`).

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
the vault script measures under `CHN-34` at most 8 994 vB, which is below the bound, so no refresh
batch reaches it. The retained-parent bound of a Refresh counts, once for each input, the full
parents of the batches that will be written, over all of them together; the whole plan is refused
above it. A batch that `OPR-65` sets aside counts for nothing here.

A Recovery applies both bounds only to the coins it would spend, and only after `OPR-72`'s report. The
parents that `OPR-82` needs as evidence for the whole inventory are read and checked one at a time
before that, and need not be retained. The parent bound then counts the full parent of each input once,
before the artifact's input maps are built.

The vsize bound is a limit on what the composer builds, not on what a node releases. The fee cap,
the request and envelope byte limits and the retained-history bound are separate checks and can
refuse first.

**OPR-36** Fee signals are read only after the inventory is accepted and are a liveness
snapshot, not part of the consistency proof. The rate is `max(estimate if present,
incremental-relay floor, mempool-minimum floor)` through checked amount arithmetic, divided by
1000 rounding UP to integer sat/vB. Both floors may be zero, so an absent estimate can yield a
zero rate; that is a named non-relay residual of what the backend reported, and the composer
MUST NOT invent a positive floor it has no authority to set. An estimate call that fails is not an
absent estimate. A Bitcoin Core with `-blocksonly` always fails it, so over one `spend plan`,
`refresh plan` and `recover plan` without `--fee` refuse, naming the call (`OPR-39`). `recover plan` with
`--fee` needs no quote: it warns that it has none to compare the fee with, and composes. Neither does `recover
finalize`, so such a backend does not take Recovery away.

**OPR-37** Composition order: parse the destination and bind it to the sealed network BEFORE
any chain read; derive the change script from the sealed descriptor; derive the Escape
script at derivation index 0 of the first canonical branch of the sealed escape descriptor,
with no address-index state; a caller-supplied change script is a check, not an input —
mismatch is terminal before any chain read and the internally derived value is used
thereafter.

**OPR-38** The primary's fee is `rate × its own preflighted vsize`. The Spend carries exactly one
Escape, priced for one of `DUR-37`'s two delivery forms. The composer selects the form once per
invocation, before `OPR-83` compares candidates:

- *standalone*: the Escape's rate is `max(rate, escape_feerate_floor)` and its fee that rate × ITS
  OWN vsize (`CHN-20`);
- *CPFP*: the Escape's rate is an integer sat/vB rate at or above `escape_feerate_floor` whose fee
  over its own vsize falls strictly below the current standalone requirement at that vsize, as
  `WTC-15` measures it. The composer also estimates the child fee that brings parent and child
  together to `rate` (`OPR-86`). If no such rate exists, the form is refused. A node provisioned
  with no escape operator grants this form its partial like any other, and cannot export it: one
  finalizing node with the table is enough (`DUR-37`).

When the sealed `network` is `"bitcoin"` the composer MUST select the standalone form, and refuse when no
candidate passes in it: no node there can export the parent (`MAN-42`), so a CPFP Escape would have no
child. Elsewhere this set fixes no criterion for choosing between them; `OPR-85`'s notice names the one chosen. The
request carries no field for it: at fire time each node applies `DUR-37` to the signed fee. The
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
remains the confirmed inventory path. Refresh does not use this path.

1. Use `OPR-33`'s chain identity and `OPR-82`'s scanned inventory, standing at the bracket's
   opening tip. Read every scanned coin at opening with mempool included.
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
4. Use the pending change in both members, with the same exact input set,
   together with the optional coins `OPR-83` selects, even when the confirmed coins alone would
   cover the floor. Give every full verified parent to the signer under `CHN-22` and apply the
   existing fee, size, coverage, preview and wire checks.
   The leaf observation proves the parent and its change at that instant, and each other coin's
   reads prove that coin alone at its own instant. Neither guarantees later residency,
   admission, release, assembly or confirmation. A different later view or retained floor can
   leave the Escape inadmissible. In that case `DUR-7` still governs Lockdown and Recovery. If
   the parent is replaced, evicted or conflicted, neither member can confirm unless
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
- a backend refusal, which an unanswered call of `OPR-82` is not: `OPR-32`'s unavailable, over-limit
  or malformed spender-lookup reasons for a lookup that fails or replies outside its shape,
  spending-transaction bytes that do not decode included; any other backend call of the composition,
  the scan, the tip and chain reads, the coin reads, the `OPR-82` evidence calls and the fee reads
  included, that fails or replies outside its shape, with its step named; `OPR-50`'s per-reply cap;
  or initial block download;
- `unconfirmed vault view changed`, when `OPR-82`'s third bracket at one tip is used up on
  observed tip movement;
- the budget refusal of `OPR-84`, naming the limit;
- `this search found no covering set`, `no covering set exists` and `the payment cannot be
  funded`, as `OPR-83` defines them.

Where more than one reason could apply, the first in this list applies.

Landed refusals outside composition keep their own reasons: the destination and change script
(`OPR-37`, `OPR-42`), chain identity (`WTC-3`), the scan's duplicates, off-script records and
empty set (`OPR-33`), the fee cap and classification (`OPR-38`) and the wire size (`OPR-46`). A refusal remains terminal. Do not read again to look for tip
movement after a terminal failure. No failure permits omission or partial inventory.

When observed tip movement discards a bracket, the next bracket opens on the inventory that
`OPR-82` has brought forward. It redoes the opening
reads, the spender lookup, the parent proof and selection from fresh reads and may select
different inputs. The preview is always the final bracket's. No observations from the
discarded bracket may be reused. `OPR-84`'s per-bracket budgets start afresh. A parent that
confirmed between brackets leaves an ordinary confirmed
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
   100 000 vB in either transaction or the 64 MiB projection of `OPR-35`, or the pair's
   worst-case wire size under `OPR-46`; otherwise it adds the coin, tests the prefix and goes on.

Every candidate MUST pass every check, and a failed check moves on to the other candidates:
the exact payment, change at or above dust and no value absorbed into a fee (`OPR-38`); the fee
cap of `POL-12`; at most 598 inputs, so that one transaction's partials, one envelope per input to
each peer (`NCH-23`), stay two below `NCH-15`'s default quota of 600; 100 000 vB and the 64 MiB
projection (`OPR-35`); the worst-case wire projection of `OPR-46`; and Escape coverage of the floor
(`OPR-38`). Passing candidates rank by greatest Escape delivery, then more inputs, then the
lexicographically smallest canonical outpoint list; the first is composed. `POL-11`'s
limit is not among these checks: the composer compares the chosen payment's `hot_charge` with
`hot_max_per_tx` afterwards, and a refusal there names both and reopens no selection. The rolling
window of `POL-16` is each node's own and is not checked here. Selection uses only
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

**OPR-84** **Composition budgets.** The Spend composition of `OPR-33`, `OPR-39` and `OPR-83`
runs within these limits, each per bracket except the last:

- 1 024 inventory rows, checked when the bracket opens and before any per-coin read;
- 7 173 backend calls (seven per row and four fixed, plus the spender lookup and the leaf
  read, less the closing read each null root does not get), and two fee reads after the accepted
  bracket;
- 1 GiB of raw replies and 256 MiB of decoded data;
- 128 MiB of unique parent evidence;
- 512 MiB of peak live memory over the whole invocation, charging every coexisting allocation:
  reply buffers, decoder
  work, parent evidence, every PSBT, signer clones and serialization.

Each budget is charged before the call or allocation it covers. A call repeated because it was
unanswered (`OPR-82`) is charged once, and its lost replies are not charged. Exhaustion is a local
refusal, `composition budget exhausted` naming the limit, with exit `1` before the preview, the user
key, the PIN and ingress; it never yields a truncated view or an omitted coin. These budgets are
distinct from `OPR-50`'s per-reply cap and `OPR-35`'s bounds and add no invocation deadline
(`OPR-82`). They do not apply to refresh or the watch after dispatch (`OPR-51`). The full scan and
the walk of `OPR-82` are charged only to peak live memory, and the walk holds one block at a time. A
total over brackets or walked blocks would refuse a wallet because blocks arrived.

**OPR-85** **What the Operator is told.** Help text and the runbook MUST carry this list:

1. Each coin is read individually at the same tip; the reads do not prove the coins were live
   together.
2. One pending parent only; a second pending parent and change of unconfirmed change are
   refused.
3. While a parent is pending, its change is required in the payment and the paired Escape,
   even when the confirmed coins alone would suffice. If the parent confirms, the
   signed pair stays valid. If it is replaced, evicted or conflicted, neither can confirm
   unless that exact change output becomes available again.
4. A bounded search can miss a covering set that exists. "This search found no covering set",
   "no covering set exists", an exhausted budget and "the payment cannot be funded" are
   different outcomes.
5. Mature confirmed coins left out and verified immature coinbases still count in the floor.
   The change counts once for the roots its parent spent. Coins left out can later be spent by
   a Spend, moved by an eligible refresh, or spent through Recovery after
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
10. The payment carries one Escape at one signed fee, standalone or CPFP, and nothing raises that
    fee later. A CPFP Escape needs the escape wallet to build and submit its child (`OPR-86`)
    before it can confirm.
11. A node can release an ordinary Hot share and still be unable to assemble. A full quorum
    can complete the exact signed transaction, and an exposed Hot booking is not refunded at
    collection.
12. A node's retained accounting can already set a higher floor than the wallet's at signing,
    with no later deposit, so a passing preview does not guarantee an emergency exit.
13. Unconfirmed deposits are outside the wallet's inventory and are never spent or counted
    until they confirm.
14. Refusals name no coin. Reconcile independently; an input record from an earlier Spend
    (`OPR-54`) can help, and a refused attempt writes none.
15. A Spend is refused with the budget reason whenever more than 1 024 confirmed coins are at
    the vault address,
    whatever the amount. Anyone who knows the vault address can cause this, for example with
    1 025 deposits of 546 sat (559 650 sat).
16. The pending parent is proved vault-authorized by user and quorum signatures, not proved to
    be one this coordinator requested.
17. After the parent confirms, a node may still count the parent's own Escape and withhold its
    share for a new Escape that leaves the former change out. A node stops counting that
    Escape only after the parent has at least ten confirmations at the node's own tip, and
    never if the node released a share of it; the wallet cannot see either condition, so no
    wait makes a new Escape certain to be released.
18. Nothing this program sends can replace a resident Hot payment or raise its fee.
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
- items 4, 7, 10, 11, 12 and 13 always, item 10 naming the form chosen, the Escape's fee and, for
  CPFP, the estimated child fee (`OPR-38`);
- item 5 when a mature confirmed coin is left out or verified immature value is present, with a
  separate count and sum for each, and its counts-once sentence only as the next line says;
- whenever the Spend requires pending change, item 5's counts-once sentence in the words "This
  wallet's floor counts the change once for the roots its parent spent.", alone when nothing
  is left out and no immature value is present;
- item 9 always, naming the parent-gone cause only when the Spend requires pending change;
- item 17 when a left-out mature confirmed coin's creating transaction has the sealed vault
  witness script on every input, exactly one vault output, at least one other output, and
  fewer than 10 confirmations at the accepted tip.

Items 14, 15 and 18 are not on the Spend notice.

## `spend plan` and `spend submit` — compose, authorize, relay, watch

**OPR-42** A Spend is two commands with the user's signer between them. Each grammar is exactly
these flags, in any order, each exactly once except where `[ ]` marks an optional one:

```
btc-policy-operator spend plan --sealed <DIR> --core <IP:PORT> --core-auth <PATH>
  --destination <ADDRESS> --amount <U64> --out <NEW_DIR>

btc-policy-operator spend submit --sealed <DIR> --key <PATH> --hot <PSBT> --escape <PSBT>
  --core <IP:PORT> --core-auth <PATH> --journal <PATH>
  --valid-secs <POSITIVE_U64> --watch-grace-secs <POSITIVE_U64> [--node <INDEX>]
  [--save <NEW_PATH>]
```

`spend plan` composes and writes; it opens no signing secret, reads no PIN and sends nothing to
a node. Into a directory it creates, and refuses if it exists, it writes `hot.psbt` and
`escape.psbt`, the unsigned pair carrying every input's full previous transaction (`CHN-22`) and,
for a vault with a wallet policy file, the derivation fields of `OPR-94`, and
`request.json`, the Spend arm of `OPR-20` over them. `spend submit` takes the two PSBTs back
signed, authorizes, relays and watches; its `--valid-secs` is the request TTL. `--node` names the
member at which the offer of `OPR-48` starts, by its index in the manifest; without it the offer
starts at the first. An index the manifest does not have exits `1` before the PIN. `--save` writes
the signed pair and the request's `expiry` to a new file for `OPR-90`; the file carries no PIN,
nonce or coordinator signature. A path that exists is refused. The pair is written before the PIN
and the `expiry` once the clock sample of `OPR-47` gives it, at the two steps `OPR-43` names. A file
without its `expiry` is unfinished, and `freeze` refuses it. When the command ends by its own refusal
before the offer of `OPR-48` begins, it MUST remove the file it made, so that the same command can run
again. Once the offer has begun it keeps the file, even when every endpoint was `NotSent` (`OPR-51`),
since `freeze` can still send that pair until its `expiry`. A zero amount, a zero TTL or grace, an overflowing `TTL + grace`,
a non-loopback backend address, and a destination or policy refusal all exit `1` BEFORE any
signing secret is opened.

**OPR-43** Each command executes in exactly this order and no other. `spend plan`:

```
parse → load secret-free artifacts → per-RPC chain snapshot and fee
→ compose primary + Escape → describe → checked preview flush
→ write the PSBTs and request.json → exit
```

Between the two the user's signer validates, displays and signs (`OPR-23`, `OPR-29`–`OPR-31`).
`spend submit`:

```
parse → load secret-free artifacts → warn of a short watch grace (OPR-47)
→ read the two signed PSBTs
→ validate the group as a signer does and verify every user signature
→ describe → bind that display and the ordered txids → checked preview flush
→ typed confirmation → drop every full-parent PSBT
→ strip signed wire parents → worst-case preflight → save the pair if asked
→ PIN → open credential → wall-clock then monotonic sample
→ build one request with one fresh nonce → authenticate → drop credential
→ compute the local expected commitment id → actual-request preflight
→ add the expiry to the saved pair if asked
→ authorization record → pre-ingress warning → first /sign byte
```

Composition refusal precedes the user key, the PIN and ingress: it happens in `spend plan`,
before the user's signer runs. A preview sink failure in
either command writes no PSBT, reads no PIN, opens no credential and reaches no ingress. The
Spend notice of `OPR-85` is part of `spend plan`'s checked preview flush, beside the canonical
display. `spend submit` never opens the user key (`OPR-19`).

**OPR-44** Confirmation is echo-on: `spend submit` writes and flushes exactly
`Type SPEND to authorize:` and accepts only exactly `SPEND` followed by newline — no trimming,
no synonym, and end of input is NOT acceptance. The PIN is echo-off, one line of at most 64
bytes (`WIR-16`), and only the final PIN may end at newline or end of input.

**OPR-45** `spend submit` MUST validate the signed pair against the sealed vault as a signer
does (`OPR-23` steps 1, 2 and 4, `OPR-24`, `OPR-25`), verify the user signature on every input of
both members (`CHN-12`), and render the display of `OPR-29` from that validated canonical data
before the confirmation. The display the Operator confirms and the ordered unsigned txids
`[primary, escape]` are then bound, and every later step uses only those bytes: what is relayed
is what was displayed and signed. A refusal at any of these checks aborts before the PIN is
collected or any signed byte is relayed. That closes substitution between the signer and the
relay without a display framework; substitution between `spend plan`'s preview and the signer
is the validator's (`OPR-20`) and the signer's display's to catch (`OPR-31`). `non_witness_utxo` MAY be
absent from the pair
`spend submit` and `freeze` read, and the pair `--save` wrote has none (`OPR-46`): the signer checked it, and each
user signature verified here commits to the value of its input. Without it, the checks of `OPR-24`
that need the full previous transaction are left out and the values come from `witness_utxo`. One
that is present MUST pass them. Every full-parent PSBT and the preview storage
are then dropped, retaining only the expected change and txid facts and the fields for the
authorization record. For Spend, retain the ordered input outpoints of the approved
transaction group for `OPR-54`.

**OPR-46** Every `non_witness_utxo` and every derivation field (`OPR-94`) is stripped from the WIRE
PSBTs after verification; the canonical `witness_utxo` is retained (`CHN-22`). Before the PIN a
worst-case request shell —
maximum PIN length at six bytes per character of escape expansion, maximum expiry, fixed
nonce and signature placeholders — is encoded, and both the raw `/sign` JSON and its exact
channel envelope (`NCH-43`) must fit the HTTP body cap (`API-4`) and the authenticated
`max_msg_bytes` (`API-6`); the actual request is rechecked before ingress. Oversize is a
local typed refusal, never a probe that lets a node answer 413. Before the preview, `OPR-83`
projects the same worst-case shell over each candidate's pair, counting every user
signature the authorization will add at its maximum length; that projection selects, and this
check after authorization still refuses.

**OPR-47** The wall clock is sampled first, then the monotonic clock, exactly once, with no
fallible work between. Checked arithmetic derives `expiry = wall + TTL`, the aggregate ingress
deadline `monotonic + TTL`, and the watch deadline `ingress deadline + grace`. Watch grace is
a positive deployment input that MUST be at least the maximum combine slack plus the 60-second
poll cadence; the program enforces positivity and arithmetic, the runbook proves the floor.
From the `combine_slack_secs` of the set's `configuration.toml` (`MAN-7`), the program MUST warn on
stderr, before the display, of a grace below it plus that cadence. It MUST NOT
refuse for it, since no hash binds that value.
The request carries one fresh 32-byte nonce from the operating system's CSPRNG and is
authenticated (`WIR-31`). For routable delivery, also create the invocation's `WIR-39` TLS
identity before dropping the coordinator credential. Drop the credential BEFORE the first request byte. The
expected commitment id is computed locally (`CHN-26`) from the final expiry, the sealed
identity and the exact stripped wire PSBT; a peer-returned id is never trusted or retained.

**OPR-48** **Delivery.** One caller-supplied ABSOLUTE aggregate deadline bounds the whole
ordered offer (`API-16`). The request is serialized once and every attempt sends byte-identical
bytes and the same nonce, in manifest node and endpoint order; only the `Host` header differs. With
`--node` (`OPR-42`) the order starts at that node, runs to the last and goes on from the first, so
every node keeps its turn. The endpoints passed over, and the stops, are `OPR-49`'s. Immediately
before each endpoint the client
recomputes `min(now + 60 s, aggregate)` from the clock — never rebased from a remaining duration,
with the addition checked so a clock near the representable end clamps to the aggregate — and spends
that absolute instant on the bounded exchange. An endpoint reached at or after the aggregate is
pre-connect `NotSent` and opens no socket. There is no minimum per-endpoint slice: a short or nearly
exhausted aggregate lets an earlier slow endpoint suppress later ones, and help text and the runbook
MUST state that without promising endpoint fairness.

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
written, or when the aggregate deadline of `OPR-48` leaves no time to open a socket; once connect returns, every timeout, partial write, read or framing failure is
possible delivery. On a routable network the connect has returned only when the TLS handshake
has completed and the node's certificate is the pinned member's (`WIR-39`): until then the program
writes no request byte. No single endpoint's `NotSent` authorizes anything (`OPR-51`).

Where the manifest pins several endpoints for a node, a `200` refusal ends the attempts at that node,
and a loop that continues goes on at the next node. Another endpoint reaches the same node and can
answer `NONCE_REPLAYED`, which would stop the loop before the remaining nodes were asked. A replay at
the next node can still stop it: the first node may have relayed the request there already.

**OPR-50** For ingress use the caller's deadline. For ordinary backend calls, including scan
progress, use the quick-call rule of `WTC-4` ("one 60-second deadline from before connect
through the complete reply"). Compute either monotonic deadline before connect and spend it
across connect, writes, status line, headers and the whole body, recomputing before every
blocking operation and never resetting.

The full scan runs inside the command. It follows `WTC-4`'s rules for a long operation: it runs
"with no total deadline, retaining the original connection until the complete reply or a transport
failure", with the same separate progress reads, stall warning and retry delays. If another scan is
running, wait for it to end, then start this command's own. Show whether the program is waiting or
scanning, with the percentage when available, and report stalls.

The Operator may interrupt at any time, during the scan, the walk or a bracket (`OPR-82`). The
command then ends with exit `1`, having composed, sent and deleted nothing on that unfinished
inventory, and says so. If its scan was running, it also says that Bitcoin Core may still be
finishing that scan, that the result is lost, and that a later run will wait for it to end before
starting its own. The program never aborts a scan, its own included: `OPR-32`'s "read-only set" has
no abort call.

Every exchange, the full scan included, accumulates the entire raw response into one
pre-reserved zeroizing allocation of exactly `cap + 1` that never grows; crossing the cap is a
typed ambiguous failure that still preserves a valid status with an absent body. Caps: 64 KiB
for `/sign`; 16 MiB for backend reads. A status line is exactly `HTTP/1.0` or `HTTP/1.1` plus one
three-digit code in `100..=599`. Completion is end of stream within the applicable bounds — a parseable
JSON prefix is not completeness.

On completion of either kind the header block must be complete, and field names match
case-insensitively, for duplicate detection too. Any transfer-encoding, more than one content-length, or
a malformed content-length yields an absent body.

A backend reply has one more way to complete. When its header block is whole, belongs to a final
response (`200` or above), carries no transfer-encoding in any letter case and exactly one valid
content-length, the reply is that header block and the declared
number of body bytes, within the cap, and it is complete when they have arrived. Bytes after them, in
the same read or later, are not part of the reply: the program discards them unread, closes the
connection and gives the same verdict in both cases. It does not wait for the backend to close, since a
backend can hold a finished connection open for tens of milliseconds and `OPR-82` makes several calls
for each coin. The stream ending before the declared number is a lost connection with an absent body.
The body must then be exactly one JSON value answering the request's id. Every exchange has a connection
of its own, so a reply can only answer the call sent on it. A `/sign` reply completes only at end of
stream.

For a reply that completes at end of stream, exactly one valid content-length must equal the received
body length. These are raw-wire bounds, not a bound on what decoding costs.

**OPR-51** **Watch, and the proof.** Immediately before ingress the program writes and flushes
exactly:

> `delivery may already have happened; terminating ingress/watch is NOT proof the transaction did not/will not broadcast; the change may already be spent; NEVER reissue without an independent chain check.`

A sink failure here sends nothing. The warning repeats before the first watch poll and on
every inconclusive exit. After delivery returns, the request, the PIN and every request-owned
secret buffer are destroyed BEFORE endpoint reporting or a potentially day-long watch.

If EVERY endpoint was `NotSent`, the program does not watch: it writes and flushes exactly
`DEFINITE NO DELIVERY: no /sign request byte was written; the earlier pre-ingress warning does
not apply to this batch`, states that a new command may be started after connectivity
repair, or with more time where the aggregate deadline left none, and exits `1`. For the affected batch alone, that is the one nonzero result
that does not demand an independent chain check, and the only outcome that authorizes reissuing
a signed request (`DEF-8`). A single-transaction command has one batch for this purpose. A later
batch's no-delivery does not erase any earlier batch's history or authorize replay of the
invocation.

Otherwise it watches through exactly one typed call, `gettxout(txid, vout, true)`, on the
command's watched output: output 1 of the primary — its vault change — for `spend submit` and
`freeze`, and output 0 of the transaction for `refresh`, which has no output 1 (`OPR-65`). Success is a non-null
result matching both that output's composed value and script. Polling is sequential at a real
60-second cadence with no jitter, backoff, concurrency or catch-up, against the pre-ingress
monotonic deadline. A pre-deadline null, a wrong value, a wrong script and a backend error are all
inconclusive and CONTINUE — an abort on any of them is a defect, because a later poll can still
return the exact match. At or after the deadline exactly one final attempt is made; only an exact
match succeeds; a final null, mismatch or error is inconclusive and exits `1`. A null or a final
error does not prove no broadcast. No generic lookup, no new backend method and no direct broadcast
may be added to the watch. An ordinary Hot share can have left a node even if it could not assemble
the child locally (`SEC-9`). An exposed Hot reservation is not refunded at collection (`POL-18`).
The watch supplies neither a statement about released shares nor a reason to reissue on an
inconclusive result. For a Spend over unconfirmed change, the watched output is the child's change;
a null can mean the parent vanished, the child never appeared, one of its other inputs was spent, or
the watched change was already spent.
The watch does not read the parent's output. If the parent's change output stays unavailable for
the sweep window, the dependent Escape misses the window and an armed node still enters
Lockdown (`DUR-7`).
The child can keep its slot and booking, and a holder of released shares can still use them if
the exact input returns. This watch neither restores the parent nor broadcasts it.
Once delivery is possible, a failure to write any endpoint fact, warning or report is latched,
MUST NOT skip the final poll, and makes the exit `1` even if the backend later observes the
change. A hot TTL normally outlives the Hold plus combine slack — about six hours by default (`MAN-27`) — and
the watch is a foreground session the Operator keeps alive: there is no daemon, no signal
handler and no second ingress loop.

**OPR-90** **`freeze`.** `freeze` resubmits a saved pair, the first form of `OPS-74`'s
second-PIN freeze:

```
btc-policy-operator freeze --sealed <DIR> --key <PATH> --request <PATH> --core <IP:PORT>
  --core-auth <PATH> --journal <PATH> --watch-grace-secs <POSITIVE_U64> [--node <INDEX>]
```

`--request` names the file `spend submit --save` wrote (`OPR-42`). The command MUST refuse a file
whose wallet id is not the live vault's, and MUST refuse, before the PIN, when the saved
`expiry` is not later than the wall clock, read for this check alone. The one sample of `OPR-47`
still follows the PIN and sets the deadlines; the command refuses again, sending nothing, when the
pair expired in between. It gives the same warning of a short watch grace, and then runs
`spend submit`'s sequence (`OPR-43`) from reading the signed pair onward, with every check of `OPR-44`–`OPR-51`: the pair is
validated and displayed again, confirmed, and sent under the PIN now typed, one fresh nonce
and fresh coordinator authentication, with the saved `expiry` in place of a new one, as
`OPS-74`'s first form requires, and `OPR-47`'s TTL taken as that `expiry` less the wall-clock
sample. The program MUST use the same output and exit logic for either PIN. Compare output
and exit status for equal delivery and chain observations under `OPR-51`; the local command
has no PIN-class verdict. An acceptance ends the offer (`OPR-49`), and a node that already accepted
the pair can accept it again. When some nodes are locked down after a freeze and others are not, the
Operator starts the next one at a node that is not, with `--node` (`OPR-42`). `DUR-1` scopes the node's pre-`T` observations. No theorem carries
the command's output or exit status.

## `status` and `pending`

**OPR-52** `status` MUST poll every one of the `n` nodes — not a quorum, never through the
coordinator's own view — on `/healthz` for liveness, the Lockdown latch, the wallet
fallback, the chain readiness of Automatic Escape and the used history (`API-19`), on `/pending` for accepted
candidates, and on `/events` for alerts, retaining the returned cursor per node. A node that does
not answer MUST be reported as unreachable and MUST NOT be silently dropped from the comparison,
and the command MUST NOT hang on it (`OPS-2`). These polling and cursor duties are subject to
`OPR-66`'s retirement boundary: "MUST stop polling the predecessor's nodes".

```
btc-policy-operator status --sealed <DIR> [--key <PATH>] [--bearers <PATH>] [--journal <PATH>]
  [--stale-secs <POSITIVE_U64>]
```

On a routable vault every read is authenticated as `API-27` allows: with a client certificate bound to the
coordinator auth key, which needs the coordinator credential (`--key`), or with a read credential from an
explicitly named owner-only file (`--bearers`, `OPR-16`). Opening the coordinator credential for a read signs
nothing and sends no `/sign` byte. A loopback vault needs neither. The `--bearers` file has one line for each
guardian that it serves: the node index, one space and the 64 lowercase digits of that node's read credential
(`MAN-46`). `setup` writes such a file (`OPR-89`). A line of another form, a node named twice or an index the
vault does not have MUST be refused, without showing the line; an empty line is skipped. `status` writes one
line per node and a federation summary, and its last line is `status: ok` with exit `0` or `status: ATTENTION`
with exit `3` (`OPR-4`). It reports ATTENTION when any node does not answer, is not serving, is locked down, has
a heartbeat older than `--stale-secs` (default 60 seconds) or none, has fallen back from its vault wallet
(`API-19`), is not chain-ready as defined below, has a used history of 80 or 95 percent
or none reported, reports a peer link failing (`OPS-75`) or alerts it has not
consumed, or holds a pending id the authorization record does not hold (`OPR-53`). Without `--journal` every
pending id counts as one that the record does not hold. Every value it prints is a closed status word, a count
or a node index, a locally computed figure, or the scan percentage of `API-19`, checked and printed as an
integer from 0 through 100: it prints no peer-chosen bytes (`OPR-8`).

A node chooses the length of its `/pending` list and the time of its heartbeat, so a number taken
from either could spell a short PIN. `status` and `pending` MUST print a count of pending ids as a
number only up to 512, counting each id once, and as `more than 512` above it. That is a limit on what
is displayed, not on what an honest node can hold. `status` MUST give the age of a heartbeat in seconds
only up to `--stale-secs` and never above 512; beyond either it says only that the heartbeat is older
than that limit. A heartbeat later than the time its read began has the age 0. This bounds what a hostile node can write
into the output and does not remove it: a number up to the bound is still the node's choice.

A node's last `/healthz` answer in the poll decides every field read from it. The age of its
heartbeat is taken at the time that read began, so the rest of the poll does not age it. Each
node's line MUST say whether the chain prerequisite of Automatic Escape holds there, with `vault_chain_sync`'s
`state` in words and its `percent` when it is a number (`API-19`). A node is **chain-ready** when
that answer has `state` `ready` and `automatic_escape_chain_ready` `true`. A `vault_chain_sync` that
is absent, or that `API-19`'s definitions do not admit, is reported as not reported and is not
chain-ready. The line MUST NOT say that an Escape will succeed: `API-19` says of a true value that
it "reports the chain prerequisite only".

Each node's line MUST also say how much of its history is used, in one of four fixed texts for the values
0, 50, 80 and 95 of `history_used`. Any other value, or none, is reported as not reported. When a node
is at 80 or 95 and fewer than `t` nodes are live, not locked down and at 0 or 50, the federation summary MUST
say that the vault needs a successor soon (`OPS-22`).

One read has 10 seconds at each endpoint of a node. An HTTP 429 (`API-22`) is not its answer: the same
endpoint is asked again, one second after the last request began or when its answer came, whichever is
later, within the same 10 seconds.

A new block takes a healthy node out of `ready` for a moment. When every node has been read, the
command MUST read `/healthz` again at each node that answered and is not chain-ready, until it is
chain-ready. Each further one of these reads of a node begins one second after the one before it
began, or as soon as that one ends if it takes longer, so no older answer replaces a newer one. The
reads of one node do not wait for those of another. No such read begins later than 15 seconds after
the first of them in the poll, and one that is open then keeps the time limit of a first read. One
that fails does not end them. A node is unreachable when its last read fails or reaches that limit.

**OPR-53** `pending` presents the accepted-candidate set PER NODE and diffs it against the
authorization record (`OPR-54`):

```
btc-policy-operator pending --sealed <DIR> --journal <PATH> [--key <PATH>] [--bearers <PATH>]
```

It reads with the authentication of `status` (`OPR-52`). When it ran to its end it exits `0`, whatever
it found (`OPR-4`), and its text says the outcome. A node whose list could not be read MUST be named
as unread, and an id is then not agreed across all `n`. Per-node disagreement MUST be presented rather than merged
into one list: one node holding a candidate the others do not is the arm-split shape
`ADR-0012` cares about, and the divergence is itself the signal. The outcomes are: agreed
across all `n`; divergent; unrecognized — present at nodes, absent from the record. The
record MUST be read after the last `/pending` answer: a commitment that this coordinator submits
during the poll is recorded before it is sent (`OPR-54`), so it is not unrecognized. `status`
already reports the unrecognized outcome as a count beside each node (`OPR-52`); the per-node
presentation and the divergent outcome are `pending`'s.

`pending` MUST print a commitment id only when the authorization record holds it. An id the record
does not hold is 32 bytes that a node chose, and a node that received a PIN can write it there
(`OPR-8`). Such an id gets a local name when at least one node that lists it lists no more than 512
distinct ids. The ids so chosen, over all nodes of the run, are sorted, and the first 512 are named
`unrecognized 1`, `unrecognized 2` and so on. `pending` MUST show the name wherever a node holds the id, so that one
id has one name at every node and the divergence stays visible. An id without a name is not shown and
changes no number; the output MUST still say, without a number above 512, that there are ids it does
not show. A name has no meaning in another run. The order and the repeats of a node's answer
MUST NOT reach the output.

**OPR-54** The **authorization record** is an append-only local file on the coordinator host
(`--journal`) in which `spend submit`, `freeze` and `refresh submit` write the expected commitment id, the ordered txids,
the display and the time BEFORE the first request byte. One record serves both the `pending`
diff (`OPR-53`) and the alert correlation of `OPR-60`; a second MUST NOT be defined. Its trust
limit MUST be stated plainly: nothing protects it from a coordinator that is already hostile,
so the diff detects a stolen user key and normal PIN used from elsewhere (A3, `OPS-19`) and
not a post-wrench coordinator, whose remedy is the power switch (`OPS-11`).
The refresh no-op is governed by `OPR-65`: "If no coin is eligible after successful
whole-inventory validation, refresh MUST send nothing and write no authorization."

Spend MUST also write one versioned ordered input outpoint field in that same record before the
first request byte. Use transaction input order and 36 raw bytes per input (32-byte txid and 4-byte
output index) plus field framing. Write the field only for Spend, and include only its ordered
outpoints in it. The other recorded fields are exactly those specified above. The field is private
and MUST NOT appear in diagnostics (`OPR-8`). It gives the Operator a lead for independent
reconciliation. It supplies no signing authority. A null watch gives no permission to reissue
(`OPR-51`).

**OPR-55** `/pending` exposes opaque commitment ids and nothing else (`API-21`). Help text and
the runbook MUST state that an unknown pending id is insufficient to identify coins and that
the Operator MUST NOT guess; the remedy is the second-PIN freeze of `OPS-74`, which needs no
knowledge of the coins and is terminal. No pending-detail API, journal endpoint or automatic threat
discovery MAY be added to close that gap.

## Funding: `receive` and `balance`

**OPR-56** `receive` renders the vault's single deposit address from the sealed definite
descriptor for the sealed network. There is no index: `CHN-3` admits "no derivation path and
no wildcard", so every deposit reuses the one script (`CHN-9`), and help text MUST say so
rather than imply a fresh address. Rendering the address MUST NOT require the federation to be live or the
coordinator to be trusted: a deposit address for a locked-down vault is a real requirement,
being the straggler deposit the Sacrificial drill depends on (`OPS-39`). It needs nothing but a copy
of the sealed set, so it runs on a machine other than the coordinator, where `OPR-57`'s comparison
with a device needs it.

**OPR-57** Before the first deposit to a mainnet vault the derived address MUST be re-derived
and compared byte for byte by an implementation-diverse oracle: a pinned offline Bitcoin Core
`getdescriptorinfo` and `deriveaddresses` on the sealed network, compared against frozen
constants. A tool built on the same descriptor library family as the program is a separate
binary but not an independent encoder and MUST NOT be labelled independent; the release
documentation MUST carry a table naming, per verified property, the oracle, its library
family, and which failure classes it detects and cannot detect. This is a correctness check
against a buggy tool, not an adversarial one: a derivation bug sends funds somewhere
unrecoverable and is invisible until it does.

**On each device.** For a vault sealed with the option of `MAN-47`, the user's device and every recovery
key's device MUST register `wallet-policy.json` before the first deposit, on any network, and show the
policy's address at index 0 of the first branch. That address MUST equal, character for character, the
vault's address computed from the sealed set on a machine other than the coordinator. One match covers
every key, their order, the threshold and the timelock at once, because the address is a hash of the
script that holds them all; no comparison of extended keys on a small screen replaces it. It does not
cover what is not in that script: the holder MUST also read the template on the device once and see
`/**`, or `/<0;1>/*` for it, after every key. After a mismatch the vault MUST NOT be funded. This check
does stand against a hostile coordinator, which can hand a device another guardian's key, another order
or another lock and will have it registered. The match shows only that the device and that copy agree,
so the copy MUST be the federation's: the `expected_manifest_hash` in the configuration each of the `n`
guardians started from, read on that guardian's own host, MUST be one value, and `backup verify
--expect-generation` (`OPR-92`) MUST find no fault in the copy with it: exit `0`, or `3` when only the
optional proofs are missing. Fewer than all `n` are not enough: a
hostile coordinator can seal one honest guardian's real keys beside keys of its own, and that guardian
starts. Every guardian serves only on a manifest that holds its own keys (`MAN-11`), so when all `n`
name one manifest, its node keys are theirs. A device registered later or again, as a recovery device may
be at the Recovery itself, passes the same comparison before it signs, against the address of the
descriptor backup. No theorem carries this check.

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
events and returned cursor atomically so that a restart skips no event the queue still holds and,
once that write succeeded, repeats none, and reporting a gap it cannot close — `API-18` retains 1 024 events and
drops the oldest beyond that, so losslessness past a long outage cannot be promised, and
`OPR-87` owns the memory that is kept and the test for a gap — correlate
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

**OPR-87** **`watch`.** `watch` is the alert consumer of `OPR-60`, run as a foreground poll of
every node:

```
btc-policy-operator watch --sealed <DIR> [--key <PATH>] [--bearers <PATH>] [--journal <PATH>]
  [--stale-secs <POSITIVE_U64>] [--interval <POSITIVE_U64>] [--once | --count <POSITIVE_U64>]
  [--log <PATH>] [--on-alert <ABSOLUTE_PATH>] [--hook-secs <POSITIVE_U64>]
  [--burst <POSITIVE_U64>] [--burst-secs <POSITIVE_U64>]
```

Each poll reads every node as `status` does (`OPR-52`), with the same read authentication, and
polls follow one another `--interval` seconds apart (default 30, counted from the end of a poll):
once with `--once`, `--count` times with `--count`, and until stopped otherwise. `--once` and
`--count` exclude each other. It assesses a poll once, after its last read, the repeated `/healthz`
reads of `OPR-52` included. The last of those reads begins at most 15 seconds after the first and
keeps its time limit, and every alert of the poll waits for it, `UNREQUESTED_PENDING_COMMITMENT`
included. A commitment that reaches a node just after its `/pending` read can be reported from that
node no earlier than by the next poll's read. The freeze of `OPS-74` must still be submitted "before
that spend is due", so an Operator who relies on this alert SHOULD choose `--interval` so that the
rest of one poll, the interval, the whole next poll, their hooks and the time to answer fit well
inside `hold_secs`. The classes are:

| class | kind | raised while, or when |
|---|---|---|
| `GUARDIAN_UNREACHABLE_OR_STALE` | condition, per node | the node does not answer, is not serving, gives no readable `/pending` list in the time of one read (HTTP 429 and 500 included), has a heartbeat older than `--stale-secs` (default 60) or none, or answers `/healthz` and gives no readable `/events` answer; in that last case alone the node still counts as live and the level is `alerts not read` |
| `QUORUM_LOSSES_REDUCED` | condition, federation | any node is not live; its level says how many are lost and whether a signing quorum remains |
| `LOCKED_DOWN` | condition, per node | the node reports `locked_down`; it stays raised while that node is unreachable |
| `AUTOMATIC_ESCAPE_UNAVAILABLE` | condition, per node | the node answers and is not chain-ready (`OPR-52`); its level is the reported `state`, or `not reported`; it stays raised, at its last level, while that node is unreachable |
| `HISTORY_NEARLY_FULL` | condition, per node | the node answers and its used history is 80, 95 or not reported (`OPR-52`); its level is `80 percent or more`, `95 percent or more` or `not reported`; it stays raised, at its last level, while that node is unreachable |
| `CHANNEL_FRESHNESS_REJECT_BURST` | condition, per node | the node's channel freshness rejects (`API-18`) grew by at least `--burst` (default 3) within `--burst-secs` (default 300), as defined below |
| `UNREQUESTED_PENDING_COMMITMENT` | condition, per node | the node holds a pending id the authorization record does not (`OPR-53`); its level is fixed and carries no count |
| `PEER_DELIVERY_FAILING` | condition, per node and peer | the node's `peers` row for that peer has a `failing_since` that is not `null` (`API-19`, `OPS-75`) |
| `RECOVERY_PATH_SPEND` | event, per node | a node reports a Recovery-path spend that this watch had not consumed from it (`API-18`, `OPS-3`) |
| `UNRECOGNIZED_SPEND` | event, per node | a node reports an unrecognized spend that this watch had not consumed from it and whose txid the authorization record does not hold (`OPR-54`, `OPR-60`) |
| `EVENT_GAP` | event, per node | a node's alert queue dropped events this watch had not consumed (`OPR-60`) |

A condition is raised when it starts, raised again when its level changes, and cleared when it
ends; an event is raised once and never cleared. `UNREQUESTED_PENDING_COMMITMENT` is also raised
again when the node lists an unrecorded id that the last list read from it did not hold, so that the
hook runs for a second theft. A poll that cannot read the node's list changes nothing in it: the
condition stays as it was, and the next list is compared with the last one read. One Recovery-path spend can raise one event for each node that reports it. `PEER_DELIVERY_FAILING` is how the Operator
meets `OPS-75`'s "the Operator MUST alert on a link that stays failed", and it reads only the
condition the node already reports, so the watch adds no threshold of its own; it clears when
that `failing_since` is `null` again, and no line carries the node's timestamp.

**Consumed events.** Each poll reads each node's whole queue, `/events?since=0`: a diagnostic
updated in place keeps its sequence number, so a read from the last cursor would miss it (`API-18`).
An answer is readable when it is HTTP 200, each member that `API-17` and `API-18` define is there
with a value of its form, every `kind` is one of `API-18`'s, there are at most 1 024 events
(`WTC-20`) and no more than its cursor counts, and only peers of the sealed manifest are named. An
unknown member is ignored. An answer that is not readable changes nothing that the watch keeps of
that node.

For each node the watch keeps the last cursor it read, which starts at 0, and the spends it
consumed, each known by its `kind`, `spend_txid` and `outpoint`. It keeps every spend of the node's
last readable answer, in whatever order they came, and the 1 024 that it consumed last before those.
An event is consumed by the first poll that reads it, whatever the later `/healthz` reads of that
poll give. One poll raises at most one line for each node and event class, however many events it
consumed. The authorization record is read after the last `/events` answer (`OPR-54`). When that read
fails, the watch MUST say so on standard error, once until it succeeds again, and go on with what it
last read of the record, or with nothing: a request is then at worst called unrecorded. An
unrecognized spend whose txid it holds is consumed without a line; without `--journal` no spend is
explained. `RECOVERY_PATH_SPEND` is raised even when the record holds the txid (`WTC-17`).

The level of both spend classes says how many nodes report the same spend with the same `kind`, each
node judged by its last readable answer: `reported by k of n`, or `reported by j to k of n` when the
spends that the line stands for differ in it. Five nodes that report five different spends are five
lines with `reported by 1 of 5`. The summary MUST say that a line is the word of the nodes and that
the Operator's own chain view decides (`OPR-82`): one hostile node can invent a report, and can
withhold one.

Let `cursor` be the one a node returns, `held` the number of events beside it and `last` the cursor
that the watch kept. The queue has dropped `cursor − held` numbers in all. `EVENT_GAP` is raised
when `cursor − held > last`, for then at least one dropped number is later than every event that the
watch had read. An honest node drops a spend only when it is the oldest event in the queue
(`WTC-20`, `NCH-16`), so it loses no unread spend without that line. A lost diagnostic can pass
unseen, and can also be all that a gap lost. `EVENT_GAP` is also raised when `cursor < last`, which
no single process does (`API-18`). In both cases the watch keeps the new cursor with the rest of the
poll and goes on. A node that dies takes its unread events with it, and no line can say which they
were.

A freshness burst is measured within one run, on a local clock that is never set back. Each readable
answer gives one count for a peer: the highest `reject_count` that it holds for that peer, or 0 when
it names no reject of the peer and the queue has dropped nothing (`cursor = held`). An answer that
names no reject of the peer after the queue has dropped something (`cursor > held`) gives no count:
the dropped events can have held one, so the watch keeps the count before it. The first count that a
run gets for a peer is its baseline, and so is one read more than `--burst-secs` after the
count before it, and one below it. Each further rise is counted at the second at which its poll read
it, and the condition holds while the rises of all the node's peers within `--burst-secs` add up to
`--burst` or more. Rejects that a run finds at its first read therefore raise nothing, and a run of
one poll raises no burst.

**The watch file.** With `--journal`, the cursors and the consumed spends outlive the run in one
file beside the authorization record. Its path is that of the record followed by `.`, the first 16
characters of the vault's `manifest_hash` and `.watch`, so that every command that is given the
record can find it, and one record can serve two vaults. Without `--journal` a run starts from
nothing and raises a line for each node whose queue still holds a spend: nothing is hidden, and an
Operator who starts the watch from a timer needs the record.

The file holds the whole `manifest_hash` and, for each node, the cursor and the SHA-256 of each
consumed spend's three members, and no text that a node chose. The command MUST refuse, before its
first poll, a watch file that names another `manifest_hash`, is damaged, is not a regular file,
cannot be read or replaced, or can be read or written by another user, and, before it opens any of
them, a `--log` that names the watch file, its lock file or the record. A path that does not exist
is a first run. One watch at a time uses it: the watch holds, from before its first read to its end,
an exclusive lock on a second file, the path followed by `.lock`, which is never replaced or
deleted, and a watch that cannot take the lock is refused.

After a poll the watch first writes its lines, then runs its hooks, and then replaces the file
atomically and durably. Each line goes to standard output and, with `--log`, to that file, and every
write and flush is checked. A line is written when one of the two has taken and flushed it whole,
from the start of a line: after a partial write the watch first ends the broken line in that output,
and an output that does not take this end takes no line. A failure of the other is reported on
standard error, once until it works again. When neither has taken a line, a `hook-failed` line
included, nobody can hear this watch any more: it still writes the other lines of that poll and runs
the hooks of all of them, leaves the file as it was, says so on standard error and exits `1`,
whatever the poll found and also when it was the last one. The next run then raises again the events
of that poll that the queues still hold, `EVENT_GAP` when one was dropped meanwhile, and the
conditions that it can establish itself. A burst is not among them, since it has a new baseline, so
the exit `1` can be the only sign of that line. A hook that failed is `hook-failed` and holds
nothing back. A replacement that fails is reported on standard error, stops neither the polls nor
the hooks, and is tried again after the next poll. So a later run raises again, as far as the queues
still hold them, the events that no successful replacement holds, and no others. Conditions are not
in the file: one that holds when a run starts is raised by that run.

At `OPR-66`'s boundary, after `duress` or `compromise`, `rotate` takes the lock and deletes the watch
file beside the record it was given, and it does not report the rotation as complete while a watch holds
that lock. It cannot find a watch on another host, one with another record or none, a timer that starts
one later, a `--log` file, or what the Operator's own programs kept: it MUST say so, and the Operator
stops and deletes these, with the watch file beside any other record.

Every raise, clear and hook failure is one line of JSON on standard output and, with `--log`,
appended to that file, which the command refuses before its first poll if it cannot append. A line
carries `at` (Unix seconds), `class`, `state` (`raised`, `cleared` or `hook-failed`), `key`, `level`
and `summary`, and nothing chosen by a peer: `key` is a node index, a node and peer index or
`federation`, never a txid or commitment id a node returned, and `level` and `summary` are locally
authored (`OPR-8`). No line carries a credential, a PIN or a key. After each poll it writes a
summary line; at the end it exits `0` when no alert was raised during the run and `3` otherwise
(`OPR-4`), unless a line that neither output took ended it with `1`. A run without an alert also exits
`1` when standard output did not take the last summary line.

**The hook.** With `--on-alert`, every `raised` line runs that program once, isolated from the
watch:

- it is executed directly, with no shell, with exactly two arguments, the class and the line;
- its environment is exactly `BTC_POLICY_ALERT_CLASS`, `BTC_POLICY_ALERT_SUMMARY` and
  `BTC_POLICY_ALERT_JSON`, nothing inherited, so the path is absolute;
- its standard input is empty, its standard output and error are disconnected from the watch's
  streams, it inherits no other open file of the watch, and it runs in a session and process
  group of its own;
- the watch waits for it at most `--hook-secs` (default 10), then kills its whole process group
  and reaps it;
- a hook that exits non-zero, is killed or does not start is logged as a `hook-failed` line
  naming which, and changes neither the watch's exit status nor its polling.

The hook is the delivery channel `OPR-60` requires for an Operator away from the terminal; what
happens when it is down is `F45`'s. `OPR-60`'s persisted cursor, correlation and gap report,
and `OPR-61`'s trust limit, bind `watch`. No theorem carries this requirement.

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
script, brought forward to the accepted tip by `OPR-82`. A confirmed coin whose vault spend is in
the mempool keeps counting until that spend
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

**OPR-65** `refresh` composes PIN-less vault self-spends in batches, as two commands with the
user's signer between them:

```
btc-policy-operator refresh plan --sealed <DIR> --core <IP:PORT> --core-auth <PATH> --out <NEW_DIR>

btc-policy-operator refresh submit --sealed <DIR> --key <PATH> --psbt <PSBT> [--psbt <PSBT> …]
  --core <IP:PORT> --core-auth <PATH> --journal <PATH>
  --valid-secs <POSITIVE_U64> --watch-grace-secs <POSITIVE_U64> [--node <INDEX>]
```

`refresh plan` validates, selects and partitions as below and writes each batch, in sending
order, as its own unsigned PSBT and its own `request.json` (`OPR-20`); it opens no signing
secret and sends nothing. `refresh submit` takes the signed batches back in that order, checks
each against the sealed vault as `OPR-45` checks a Spend, and sends and watches them as below.
`refresh plan` carries the no-op and every selection duty; `refresh submit` carries every
sending, watch and exit duty. Each batch MUST have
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
omission from its batch.

A batch that no node could release — its fee above `POL-12`'s cap for its own inputs, or its one output
below its dust minimum — is **set aside**: `refresh plan` writes nothing for it, reports it with the
number of its coins, their sum and their earliest maturity (`OPR-62`) and no outpoint, and goes on with
the next batch. `POL-12`'s cap is "a fixed constant for every class", so a refresh meets it beside
`SPN-47`'s own. Membership does not change: no coin leaves that batch, moves to another or is split off.
Without this rule a stranger's deposits of a few hundred satoshis each, older than the vault's own
coins, would fill the first batch and stop every later one.

The coins of a batch set aside stay in the vault, and their clocks keep running. The batch can hold a
coin worth keeping, though all of them together hold less than ten times its fee, or are dust. When
any of its coins has passed the second threshold of `OPR-63`, 5/6 of the vault's timelock, `refresh
plan` says so in a warning of its own, and the vault is not refreshed in the sense of `OPS-6` until
those coins have moved: in a refresh at a lower fee rate, or in a Spend that passes its own checks.
`refresh plan` exits `0` when it wrote at least one batch, and `1` when it set every batch aside.
When it writes a batch and `refresh_max_feerate` is below the higher of the backend's two floors
(`OPR-36`), it MUST warn that this backend may take no batch of the plan until the floor falls.

Existing output validity, checked arithmetic and fee bounds still apply. `OPR-35`'s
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
the seam (`OPR-20`: "RefreshAuthorization = { refresh }") — no Escape — and the relay contracts of
`OPR-48`–`OPR-50`. The batch PSBT reaches the signer with every input's full previous transaction
(`CHN-22`, `OPR-24`). After the signer has verified and signed it, every `non_witness_utxo` and every
derivation field is stripped from the batch's wire PSBT and the canonical `witness_utxo` is retained,
as `OPR-46` does for spend, and the full-parent PSBT is dropped; a node refuses a refresh PSBT that
still carries the
field (`SPN-8`). `OPR-47`'s expected commitment id is computed over that exact stripped wire PSBT.
Before the first `/sign` byte of each batch, a worst-case request shell for that batch, with no PIN
member and with maximum expiry and fixed nonce and signature placeholders, and then the actual
request must fit the HTTP body cap (`API-4`) and, in their exact channel envelope (`NCH-43`), the
authenticated `max_msg_bytes` (`API-6`); oversize is a local typed refusal of that batch, never a
probe that lets a node answer 413. Each batch continues through `OPR-51`'s watch on "output 0 of the
transaction for `refresh`"; this demonstrates broadcast, not confirmation.

Batch k+1 MUST be sent only after batch k's watch observed it. The first unobserved batch MUST
stop the run and leave all later batches unsent, whether it was locally refused before
sending, refused by a node, a definite no-delivery or inconclusive after the watch. The program
MUST report every batch's outcome as observed, locally refused, refused, no-delivery,
inconclusive or unsent, subject to `OPR-8`'s "those identifiers are redacted from diagnostics
too". `refresh submit` exits `0` only when every batch handed to it was sent and observed; any
unobserved batch makes the exit `1`. A batch that `refresh plan` set aside has no file, so it is not one
of them.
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

```
btc-policy-operator rotate plan --sealed <DIR> --trigger <TRIGGER> --record <PATH>
  --core <IP:PORT> --core-auth <PATH> [--successor <DIR>] [--sweep <NEW_DIR>]

btc-policy-operator rotate sweep --sealed <DIR> --record <PATH> --key <PATH> --hot <PSBT>
  --escape <PSBT> --core <IP:PORT> --core-auth <PATH> --journal <PATH>
  --valid-secs <POSITIVE_U64> --watch-grace-secs <POSITIVE_U64> [--node <INDEX>]

btc-policy-operator rotate complete --sealed <DIR> --record <PATH> --core <IP:PORT>
  --core-auth <PATH> [--journal <PATH>] [--request <COMMITMENT_ID>] [--successor <DIR>]
```

`--sealed` is the predecessor. `<TRIGGER>` is `duress` or `compromise`, after which the coins go
first, or `patch`, `dead-node`, `key-change`, `forgotten-pin`, `lost-recovery-key` or
`full-history`, for which `plan` refuses without `--successor`. After the first two it may be left out, so that
no sweep waits for it. A successor is checked as `retire plan` does (`OPR-93`).

- `plan` shows the coins and what each route can move, and with `--sweep` writes a pair for the
  signer, a small Hot payment and its Escape. When none can be composed, `plan` says so, and it refuses
  only if `--sweep` asked for one.
- `sweep` is `spend submit` of that signed pair: every rule for `spend submit` binds it, the PIN's among
  them.
- `complete` judges the boundary below by the confirmed chain. After `duress` or `compromise` it refuses
  without `--journal`, beside which the watch file lies (`OPR-87`). `--request` names a sweep that
  `spend submit` or `freeze` sent, by its commitment id in the authorization record. It exits
  `0` without a successor too, and then MUST say that the rotation is not complete.

`--record` is `OPS-59`'s audit record: an owner-only file of JSON lines that the steps only append to.
It MUST NOT be the authorization record or have the name of a file of the watch. `plan` writes the
trigger, both vaults and the confirmed coins. `sweep` writes both txids, the coins it names and those the
vault holds before the first request byte. `complete` writes the confirmed coins that it saw, also when
it then refuses, and at the end the Escape it saw, the burned keys and what it deleted. Nothing that a
node sent goes in, so the deletion below leaves this record whole.

For a rotation after `duress` or `compromise`, once the program's own chain view shows every predecessor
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

Absence alone can mislead, so `complete` also looks for both transactions of each pair whose coins are
all spent. It asks for them block by block, with `getrawtransaction` and the block's hash (`OPR-32`), from
the tip back to the first block whose median time past is more than 24 hours before the earliest recorded
time of these pairs:

- A named coin counts as spent only if a step of the record saw it confirmed or the confirmed chain
  shows the Escape. The change of a payment that still waits is absent as well.
- The Hot payment of the pair in a block means that no sweep happened: the PIN was the Normal one, or a
  freeze came after nodes had released that payment (`DUR-8`). The vault can be open, and `complete`
  MUST refuse and delete nothing, although the coins are spent.
- The record can hold several pairs. One whose coins are all spent and whose Escape the chain
  shows decides, the last of them if there are several. Without one the last pair of the record decides,
  or the one that `--request` names.
- When every named coin is spent and the chain shows neither transaction, or the backend lacks a block
  that could show one, the boundary is reached. After `duress` or `compromise` the deletion is done, after
  any other trigger nothing is deleted. The end is inconclusive (`OPR-4`): the report says that the vault
  can still be open and the exit is `1`. An Escape that an earlier `complete` saw counts where a block is
  lacking, unless a Hot payment of the record that spends one of its coins was found.
- Without a sweep no coin is named. There is then no boundary and nothing is deleted, also when Hot
  spends or Recovery have emptied the vault, and always on a vault without a Hot destination
  (`POL-17`). A routine rotation without a sweep ends when the vault holds no confirmed coin.

`rotate` moves coins only by the routes `OPS-30` lists, and before the first request it MUST state
that the sweep is terminal for the predecessor (`OPS-74`) and that no non-terminal route moves the
whole vault (`F71`). Retirement MUST preserve the locally held artifacts and signing access needed
to discover later deposits and coins unconfirmed at the original sweep, and to move them by a route
that remains. Discovery MUST use the program's own chain view through `balance` (`OPR-58`: "lists
the vault's unspent coins"), independently of predecessor-node polling. On a locked-down predecessor
the route that remains is cold Recovery once each coin matures (`OPS-26`).

Deletion reaches the program's own state, not backups or notifications already delivered. It
promises neither forensic erasure nor restoration of SILENCE for previously exposed PINs.
Locally produced authorization and migration audit records remain local records, not permission
to retain predecessor node-supplied data in a second container.

**OPR-86** **The escape wallet's child.** An Escape that finalizes with `DUR-37`'s below-floor
result leaves the federation only as the exact parent that `DUR-38` exports to the escape operator's
session. `DUR-38` requires the node to "send the parent only on the connection that carried that
proof". No coordinator command stores the session credential or answers the session; the escape
wallet's side is `escape-wallet serve` (`OPR-91`), run by the escape wallet's custodian. The escape wallet MUST check that the parent it received has the txid its own
proof named, that its virtual size and every output it names are the ones the parent's own bytes
give, and that those outputs pay the escape wallet. The escape wallet MUST:

1. build one child that spends one or more of the exported parent's outputs that pay the escape
   wallet, optionally adds confirmed inputs the escape wallet controls, and pays a non-dust
   output to the escape wallet, to a script of the sealed escape descriptor: a new address of the
   custodian's wallet could have other keys;
2. keep the child's absolute fee at or below the escape operator's chosen maximum in satoshis.
   The package feerate is the configured one or, when it is higher, the mempool-minimum floor that the
   escape wallet's own backend reports for this export, rounded up to integer sat/vB: `serve` runs long
   after its flags were given, and an Escape is exported because fees rose. Refuse the package if
   lifting it to that feerate requires a child fee above that maximum;
3. submit the parent, then the child, in one Bitcoin Core 31.0 `submitpackage` call, with
   `maxfeerate` 0 and a combined weight of at most 404 000 weight units;
4. verify BOTH per-transaction results against the identities it submitted.

`maxfeerate` bounds the feerate of each transaction by itself, and defaults to 0.10 BTC/kvB. The
child pays for the parent too, so its own feerate passes that default on an ordinary rise: a child
of 150 vB that lifts a parent of 16 000 vB by 100 sat/vB pays more than 10 000 sat/vB. Step 2's
maximum is the bound here. Bitcoin Core refuses a heavier package as `package-too-large`
(`MAX_PACKAGE_WEIGHT`). A parent at `OPR-35`'s 100 000 vB leaves the child 4 000 weight units, so
the wallet adds only the confirmed inputs that fit.

Two states of the escape wallet's backend can refuse a package that is sound in itself. When the Escape
spends `OPR-39`'s pending change, the resident parent has to be in that backend's mempool or confirmed,
since the package cannot carry it: `submitpackage` takes a child with its parents alone. The other is a
transaction there that conflicts with the Escape, as the Hot member of the same Spend does. Bitcoin Core
tries each transaction alone first, and an Escape whose own fee meets that backend's floor and its
replacement rules takes the place of the conflict by itself, with or without an unconfirmed ancestor.
Only when the Escape fails there for its fee is the package judged as a replacement, and
`PackageRBFChecks` refuses that while the Escape has an unconfirmed ancestor. Either ends when the
resident parent confirms.

A failure at any step MUST be reported as the package unavailable. It leaves the federation latched
(`DUR-7`), and coins the Escape did not move follow `OPS-26`. Local acceptance of the package attests
neither propagation nor confirmation.

**OPR-91** **The escape-wallet commands.** They run on the escape wallet custodian's machine,
never on the coordinator host and never with the coordinator credential (`OPS-60`):

```
btc-policy-operator escape-wallet init --out <NEW_DIR>

btc-policy-operator escape-wallet serve --sealed <DIR> --credential <PATH> --core <IP:PORT>
  --core-auth <PATH> --wallet <NAME> --package-feerate <SAT_PER_VB> --max-child-fee <SAT>
  [--tls-seed <PATH>] [--listen <SOCKET>] [--connections <POSITIVE_U64>]
```

`init` draws the session credential and a TLS seed, 32 bytes each from the operating system's
random generator, writes each as a new owner-only file (`OPR-16`) and prints the Ed25519 public
key the seed gives, for the `[escape_operator]` table of every node (`MAN-42`). It never
overwrites a file.

`serve` takes the endpoint, the recipient and the pinned TLS key that `MAN-42` provisions on the
nodes from the vault's public values, and refuses to start when none is provisioned, when the
credential is not 32 bytes, or, with a pinned TLS key, when `--tls-seed` does not give exactly
that key. It MUST also refuse to start when every way to spend the sealed escape descriptor needs a
relative or an absolute time lock: the child of `OPR-86` has to confirm with its parent, so it cannot
wait, and the custodian would learn that only when an Escape needs it. On a loopback endpoint it serves the session in plaintext; on a routable one it serves
TLS 1.3 under the pinned key only, and MUST require the client certificate the dialing node
presents to be bound (`NCH-44`) to a channel key the manifest seals for a member, as
`ADR-0031` decision 5 makes the connection "mutual TLS 1.3 anywhere else". Each connection
carries one session of `DUR-38`'s exchange: the wallet checks that the session names this vault
and the provisioned recipient, answers with a fresh value of its own and its proof, accepts the
export only on that same connection and only with a node proof that verifies over the same
values, compared over every byte, and accepts each of its own values for one export at most. It
then runs `OPR-86`, with `--package-feerate` as the configured package feerate and `--max-child-fee`
as the absolute child-fee limit, answers with its receipt only after both package results verify,
and answers a failure without a receipt. Its backend is the escape wallet's own (`OPR-32`), and it
broadcasts only through the package submission of `OPR-86`. It writes one JSON line per event to
standard output, carrying no credential, seed or key. The line of a session without an export names no
parent, because its caller proved nothing; a line names a parent only once the exported bytes gave its id
(`OPR-8`). `--connections` ends the command once that many connections have ended and no proved export waits
for its answer. On a routable endpoint a caller that fails the handshake or the certificate check is not
counted; every other connection is. No theorem carries this requirement.

**OPR-72** `recover` runs with NO live federation: it parses the sealed descriptor from the
cold artifacts, identifies the recovery branch and its relative timelock, verifies maturity
per coin under `OPR-62` ("from the descriptor backup (`OPS-23`) and a chain view alone"), using `OPR-82`'s
independent evidence ("This contract makes no mempool-inclusive `gettxout` call and requires
no composer empty-set refusal or Escape preflight"), composes the version-2 2-of-3 spend with the
correct `nSequence` (`CHN-10`), and drives signature collection to broadcast. A premature attempt
MUST fail at composition with a clear message rather than being rejected by the network as
non-final. Without a manifest, use `OPR-74`'s network source and backend identity check.

`recover` is two commands with the recovery-key holders between them:

```
btc-policy-operator recover plan (--sealed <DIR> | --backup <descriptor-backup.json>
  [--wallet-policy <wallet-policy.json>])
  --core <IP:PORT> --core-auth <PATH> --to <ADDRESS> --out <NEW_PATH> [--coin <TXID:VOUT> …]
  [--fee <U64>]

btc-policy-operator recover finalize (--sealed <DIR> | --backup <descriptor-backup.json>)
  --core <IP:PORT> --core-auth <PATH> --psbt <PATH> --out <NEW_PATH> [--broadcast yes]
```

`recover plan` composes the recovery spend of the vault's coins, or of those named by repeated
`--coin <TXID:VOUT>`, to `--to`, parsed and bound to the network locally as `OPR-37` binds a
destination, and writes it as the signing artifact of `OPR-73`. It reports each coin's maturity
(`OPR-62`) and refuses at composition when any coin it would spend is immature. A coinbase output with
fewer than 100 confirmations at the accepted tip is immature here too, whatever its lock. Inputs are
written in `OPR-33`'s canonical outpoint order; `recover finalize` accepts any order without a
duplicate.

The report comes first. `recover plan` writes the accepted tip and every coin's outpoint, value and
maturity to standard output before it applies any limit of composition: maturity, `OPR-35`'s two
bounds, the fee or the dust minimum. Anyone can pay the vault, so deposits must not be able to take
that report away; the one limit left is `OPR-50`'s cap on the scan's reply, which some tens of
thousands of coins would fill. When the form without `--coin` is refused at composition, the refusal
ends with the `--coin` arguments of coins that can be recovered now: mature, by value descending, within
both bounds. Without `--fee` each is worth more than its own input costs at the fee rate used. With
`--fee` no coin is measured alone, since the fee does not grow with the inputs: coins are taken in that
order while the rate stays at or above the backend's floors, and beyond that only as far as the set
needs to compose at all. The program checks the
whole set before it prints it: with the same `--to` and `--fee` it passes composition at the accepted
tip and fee rate. If no such set exists the refusal says so. The list is one choice and not a promise:
a coin in it can already be spent in the mempool, which this inventory does not read (`OPR-82`).
Without `--coin` the plan spends every coin, and it never leaves one out by itself; the Operator
chooses by repeating the command.

**The fee of a Recovery** is the rate of `OPR-36` times the maximum finalized vsize of the Recovery
shape (`CHN-34`). `--fee` replaces it with a whole fee in satoshis, because the Operator's own backend
may have no estimate or a bad one and no node checks this fee. Either way `recover plan` shows, and
`recover finalize` shows again before it sends, the fee, its rate in sat/vB over that maximum vsize and
its share of the coins spent; `recover plan` also says where the fee came from: `--fee`, the backend's
estimate, or its floors alone. A fee
above a tenth of the coins spent, or a rate below the backend's floors, is a warning on standard error
and never a refusal: `POL-12` binds nodes, and this is the exit when there are none. A fee that leaves
the output below its dust minimum is refused, and the refusal names `--fee`.

`recover finalize` requires the PSBT to be exactly the recovery spend this vault's descriptor and the
accepted chain evidence give, over unspent confirmed vault coins at their amounts, assembles each
input's Recovery-branch witness from valid recovery signatures, each strict DER, low-S and
`SIGHASH_ALL` as `WIR-6` has it for user signatures, in descriptor order, writes the final transaction
and, only with `--broadcast yes`, broadcasts it (`OPR-75`). Any other value of `--broadcast` is a
usage error (`OPR-5`).

**OPR-73** The recovery signing artifact is a PSBT file carrying every input's full previous
transaction. `recover plan` writes it as one line of base64, and `recover finalize` reads that form
and the binary one. `recover finalize` writes the final transaction as one line of lowercase hex. Each
recovery-key holder MUST verify, from the descriptor backup they hold (`OPS-23`) and their own chain
view: that every input is a coin of that descriptor, that the destination is the one the Operator
named to them out of band, and that the transaction pays nothing else; a holder asked to sign anything
else refuses. The one exception is the backup challenge of `OPR-92`, which a holder signs only after
verifying its amounts as that requirement says and, from their own chain view, that its one input spends no output the chain holds.

A device's screen does not replace this check, because it hides an output to the policy's second branch
and no guardian takes part in a Recovery to refuse one (`SEC-55`). Before the device signs, the holder
MUST read every output of the transaction out of the file on a machine of their own and refuse a file
with any output that is not the named destination's. As a second sign, the amount the device shows and
the fee MUST add up to the value of the coins spent.

No node checks the fee of a Recovery, and the display of `OPR-72` is the coordinator's own. So the holder
MUST also compute the fee, the value of the coins spent less the outputs, and refuse a file whose fee is
above the highest one the Operator named to them out of band. The Operator MUST name it and MUST NOT take
it from the coordinator's display; a holder who was given none refuses. A file can pay the named destination alone
and still burn the rest.

The file a holder receives may already carry another holder's partial signature, and the derivation
fields of all three recovery keys (`OPR-94`); neither is a reason to refuse it. A holder's tool MUST NOT
finalize an input: `recover finalize` assembles the witness. The flow MUST work with the three holders
on three machines exchanging the
file; a rehearsal that puts all three keys on the Operator's laptop tests the code path and not the
arrangement it depends on (`OPS-58`).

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

**OPR-75** `recover finalize` is the one coordinator command that broadcasts (`OPR-1`), and only when
its invocation carries `--broadcast yes`. It checks and broadcasts through its own client, outside
`OPR-32`'s funnel, which admits no broadcasting method: a mempool-acceptance test, then the broadcast.
The final transaction is written to `--out` before either, so its exact bytes outlive a lost answer.
`--out` is a new path in every run. The acceptance test runs without `--broadcast yes` too, and its
refusal exits `1` and keeps the file.

A run can end after the broadcast and before its answer. So the command first checks everything that
needs no unspent input: the descriptor, the transaction's shape, each input's previous transaction,
amount and script, and the signatures. Then it asks its backend for output `0` of the final
transaction with `gettxout`, the mempool included. A reply with this transaction's value and script
shows that the backend holds a transaction with this txid, in its mempool or, with one or more
confirmations, in its chain. The command then writes the file, says which of the two it found and that
this run sent nothing, and exits `0`. The txid binds every input, amount and output, though not the
witness: another valid pair of recovery signatures has the same effect. A null proves nothing, since
the output can already be spent, and the command goes on. `OPR-72`'s requirement that the inputs are
unspent confirmed vault coins of the accepted inventory binds only from here, on the path that can
broadcast or that writes a transaction not yet known to the backend. It never talks to a node, so
loopback binding does not obstruct it.

**OPR-76** Help for every incident command MUST cite the coercion procedure's ordering
(`OPS-11`–`OPS-16`): power off the coordinator first, do nothing while captive, verify
Lockdown by `/healthz` only.

**OPR-77** A vault sealed under a revision whose program lacks a live command exits through the Recovery branch
as each coin matures, not by rotation, because rotation's sweep spends through the old
vault's Normal path, which a newer program cannot reach (`OPS-31`).

**OPR-92** **`backup challenge` and `backup verify`.** Before funding, and again on the
cadence the custody plan states (`OPS-60`), the Operator proves the backups usable:

```
btc-policy-operator backup challenge --sealed <DIR> --out <NEW_PATH> [--escape-out <NEW_PATH>]

btc-policy-operator backup verify <DIR> [--expect-generation <MANIFEST_HASH>]
  [--cold-proof <PSBT>] [--escape-proof <PSBT>] [--max-age-secs <POSITIVE_U64>]
```

`backup challenge` writes a recovery-shaped PSBT over one input drawn at random, which no
chain output holds, with its lock time set to the current time. The input states 1 000 sats and the one
output pays 546 sats to the vault. It is a challenge for the
recovery-key holders (`OPR-73`), with the derivation fields of `OPR-94` when the set has a wallet policy
file. It reads no key and no backend. The input has no previous transaction to give, and some device
libraries refuse a PSBT without one: such a holder cannot give this proof. `OPS-76`'s rehearsal shows
that the device signs, not that the key of this vault is there. The holder can compare the extended key
that the device shows with the one in `wallet-policy.json`, which this command does not count. While too
few other holders sign, `--cold-proof` cannot pass and `backup verify` cannot exit `0`.

*The escape challenge.* `--escape-out` also writes a challenge for the keys of the escape wallet, which
stay on their own devices (`DOM-11`). It is a version 0 PSBT for a version 2 transaction that looks like a spend of the
escape wallet. Its one input is output 0 of a transaction id drawn at random and states 1 000 sats. Its one
output pays 546 sats to the script of that input, and its lock time is the current time. The script
is the escape descriptor's, on its first branch, at the index that the first eight hex characters of the displayed
transaction id give as a number, modulo `max_derivation_index + 1`. The input's sequence is the largest argument of
an `older` in the descriptor, or `0xfffffffe` when it has none. The input carries its witness UTXO, the witness
script, `SIGHASH_ALL` and one derivation field for each distinct public key of that script: the fingerprint and the path of the key's
origin, then its path in the descriptor. It carries no previous transaction, as above. The command MUST refuse
`--escape-out` for an escape descriptor that is not `wsh`.

*Before a key signs either challenge*, its holder MUST read on a machine of their own that its one input is output 0 of its
transaction, states 1 000 sats and carries no previous transaction, and that its one output is 546 sats, and verify from a chain view of their own that the input spends no output the chain holds. The chain
view alone is not enough: the coin of an Escape or a deposit that somebody has signed and not yet sent is not in the chain either, and a
signature over it would spend it later. A signature commits to the amount, so one over 1 000 sats fits no coin of another amount. A signer
that finds a previous transaction in the file takes the amount from there and not from the stated one.

`backup verify` checks a copy of the sealed set offline, in this order, and names the file and the fix at the
first failure (a set that was sealed before a check of `MAN-35` existed is verified with the release that sealed
it): `backup-index.json` lists every file the set requires, each under a safe name, with matching hashes and no
file beside them; the set loads as a live vault would (`OPR-10`–`OPR-13`); the index's generation is the
manifest hash, and equals `--expect-generation` when given; `descriptor-backup.json` carries the manifest's
descriptor and network (`OPS-23`); `configuration.toml` passes `MAN-35`'s configuration check against that
manifest; `wallet-policy.json`, when the set has one, passes `MAN-48`'s check; and the escape and Hot
descriptors derive. Its output MUST say whether the set has a wallet policy file (`OPS-24`). Two proofs are
optional. `--cold-proof` requires the challenge signed by enough recovery keys to satisfy the Recovery branch
(`CHN-1`), its age within `[−300, --max-age-secs]` seconds (default 86 400). `--escape-proof` requires an escape
challenge for this vault's escape descriptor, within the same age, signed by one or more keys that together
satisfy one spending condition of the sealed escape descriptor once its locks have passed. Each signature is
checked against the key of the challenge's own script, and a key the descriptor repeats counts as itself. A
signature by any other key counts for nothing. The signatures MUST be partial ones: a finalized input is
refused, so a holder's tool returns the file without finalizing it. A file whose input no longer carries the
witness script passes, because the command makes the script itself; one that carries another script is refused.
The output MUST name the keys that signed by the fingerprints of their origins. This shows that those keys can
spend what an Escape pays. It does not show where they are kept or that the other keys still exist, which is
`OPS-60`'s. It shows no more about the day than the file says: a holder can date a challenge of their own ahead
and sign it in advance. So `backup challenge` MUST print the transaction id of each challenge it writes, `backup
verify` MUST print the one of each proof, and the Operator MUST compare them. No wallet and no backend takes
part. It prints `backup: verified` and exits `0` only when both proofs ran and passed; when either was not
given, as for an escape descriptor that is not `wsh`, it reports the check incomplete and exits `3`; any failure
exits `1` (`OPR-4`). It signs nothing and sends nothing to a node.

**OPR-93** **`retire plan`.** Before a vault is retired the Operator plans its exit:

```
btc-policy-operator retire plan --sealed <DIR> [--balance <U64>] [--successor <DIR>]
  [--record <NEW_PATH>]
```

It reads only the sealed set: no node, no backend and no key. It prints the three routes
`OPS-30` lists, each with its limits: Hot spends within the sealed budget, estimated in spends and
windows from `--balance`; the terminal Escape (`OPS-74`); and cold Recovery, with its wait in
time units of the sealed lock (`CHN-4`). It states that no route moves the whole vault without
ending it (`F71`). `--successor` checks a successor sealed set and refuses one on another network,
one with the same wallet id, a shorter recovery timelock, a smaller `n` or `t`, or any key the
predecessor uses. `--record` writes the plan and the check as a new audit file, never
replacing one. It is a plan, not a rotation: `rotate` (`OPR-66`) moves coins, and `OPR-59`
retires the address.

## Ceremony commands

**OPR-88** **`key new`.** The coordinator auth key is generated by its own command, apart from
the ceremony:

```
btc-policy-operator key new --out <NEW_PATH>
```

It draws 32 bytes from the operating system's random generator and writes them as one line of lowercase hex in a
new owner-only file (`MAN-34`, `OPR-16`). If the bytes are not a valid secp256k1 scalar it draws again. It never
reduces or hashes them. Its output MUST state that losing the secret without a backup bricks the Normal path
(`OPS-9`), and that the secret must be backed up separately (`OPS-24`). It prints the compressed public key.
`setup` takes the file as its `--key`, and puts the public key in the vault (`OPR-89`); it is the coordinator
credential of `OPR-14`, and its custody is `OPS-24`'s. The same command MAY make throwaway user and recovery
keys for `test-sign` on a test network; a vault's real user and recovery keys come from their own signers
(`DOM-10`). No guardian key ever comes from it (`MAN-16`).

**OPR-89** **`setup`.** One command sets a vault up with its running guardians:

```
btc-policy-operator setup --key <COORD_KEY> --out <NEW_DIR> [--input <FILE>]
  [--read-credential-out <NEW_PATH>] [--allow-shared-parent]
```

It asks for each value of `MAN-27` in turn, and then does steps 4 to 11 of `MAN-24`. `--input` names a file with
the whole input as `WIR-14`'s JSON text, and the command then asks only for the confirmations and the two PINs.
The program MUST refuse an input whose `coordinator_auth_pubkey` is not the public key of `--key`, and where it
asks for the values it takes that one from the key. `--out` is a folder that does not exist. It gets `sealed/`
and `record/`, both public (`MAN-29`, `MAN-32`, `MAN-33`). `--read-credential-out` is required when the vault
has `read_auth` and refused otherwise, and refused inside `--out` (`MAN-46`).

The command opens the coordinator credential, because that key is what a guardian is paired with (`MAN-43`). It
makes one TLS identity for the run (`WIR-45`). It contacts the guardians and no backend. For each step it MUST
print which guardian it waits for, and for a failure the guardian and the reason, where the answer is an error
body the word of `WIR-46`'s table, and any other text only as unrecognized (`OPR-8`). On a failure it MUST say
what to do next: run `setup` again, or stop every guardian and begin again (`MAN-24`). At the end it prints the
check code again.

## The configurable timelock

**OPR-78** The recovery timelock is per vault, chosen at the ceremony in 512-second units. The
choice is the Operator's within `CHN-4`'s canonical form: `0x00400000 | units`, no other bit set, `1
≤ units ≤ 65535`, default 30375 units (`4224679`, 180 days). On mainnet a below-default value
requires a typed confirmation containing the VALUE in human units — never a fixed word, because a
wrapper pipes a constant. It is the exact line `<D> days`, with two decimals rounded down, or
`<S> seconds` for a lock shorter than one day; any other lock is confirmed with `yes`. The typed value
is recorded in the `record/` folder of `setup` (`MAN-29`, `OPR-89`), so
an auditor sees deliberateness; the manifest carries only the value, as `MAN-5`'s convenience field.
Signet and regtest warn only. The ceremony displays the duration and the earliest expected maturity
in human units, as "earliest maturity for coins confirmed now". The template parser checks the
canonical form, not equality with a constant (`S25.Figures.canonicalLockIff`, over every raw value);
equality with the manifest is checked in the phases of `MAN-41`, live-vault construction included
(`OPR-13`), and every arithmetic that mentions 180 days is a default, not a rule.

Cold artifacts of an older revision keep that revision's own lock parser and stay spendable
(`OPR-12`). A descriptor backup names no revision, so a reader that has only the backup (`OPR-74`)
MUST accept every lock one of those parsers accepts.

**OPR-79** The ceremony asks for the timelock as ONE question that displays the resulting lock
in units and in days, and the raw value it seals, before the Operator confirms it. The question is
the ceremony input's one `recovery_timelock` value (`WIR-14`): `setup` MUST display
it in those three forms and take the Operator's confirmation before it pairs with a guardian.

## Ceremony residue

**OPR-80** A `setup` that stops while it writes can leave its output folder with a staging directory and no
`sealed/`. What it stages holds no secret (`MAN-33`), but a partial set is unverified and MUST NOT be mistaken
for a sealed one. The ceremony documentation MUST disclose that residue and tell the Operator to inspect and
remove it. No run reclaims it: the next one needs a new folder (`MAN-32`). The coordinator credential is never
in it: `key new` writes it once, elsewhere (`OPR-88`).

**OPR-81** Every property the ceremony or the program claims to have verified with an
"independent" tool MUST name the oracle per property; the word is reserved for implementation
diversity, and "separate binary" is used where that is all the evidence provides (`OPR-57`,
`MAN-37`).

## Derivation fields for hardware signers

**OPR-94** **Derivation fields.** A BIP-388 device finds its key in a PSBT by the derivation field of that
key and refuses a PSBT without one. When the vault has a wallet policy file (`MAN-48`), the commands that
write PSBTs MUST add BIP-174's derivation fields:

| command | field | for the key | where |
|---|---|---|---|
| `spend plan`, `refresh plan` | `PSBT_IN_BIP32_DERIVATION` (`0x06`) | the user key | every input |
| `spend plan`, `refresh plan` | `PSBT_OUT_BIP32_DERIVATION` (`0x02`) | the user key | every output whose script is the vault's |
| `recover plan`, `backup challenge` | `PSBT_IN_BIP32_DERIVATION` (`0x06`) | each of the three recovery keys | every input |

They MUST add no other field for the option, and never a global extended key. With the option or without,
all four commands MUST write the sealed witness script (`PSBT_IN_WITNESS_SCRIPT`) in every input, because a
device computes the P2WSH sighash from it. The key data of a field is
the 33-byte definite key of the descriptor. Its value is the four fingerprint bytes of the key's origin,
then each component of the origin's path, then `0` and `0`, each component a 32-bit little-endian
integer with bit 31 set when it is hardened. `WIR-44` publishes the values. The order of fields within a
map carries no meaning.

Only keys that can sign the file are named. A device needs its own key's field and no other, a guardian
signs with no device, and a field for every key would cost each input some fifty to seventy bytes a key
for nothing.
A Recovery names all three, because one file goes from holder to holder and the plan does not know who
will sign. The field on an output to the vault lets a device label that output as its own; the user still
compares its address (`OPR-31`).

**Where the file comes from.** The commands read `wallet-policy.json` from the sealed set. `recover plan`
with `--backup` reads it from `--wallet-policy`, which is a usage error beside `--sealed`. The command MUST
run `MAN-48`'s check against the descriptor it composes for, and MUST refuse, naming the file, when the
check fails; it never writes a field from a file that failed. A damaged file cannot take the exit away:
`recover plan --backup` without `--wallet-policy` composes the same transaction without the fields, for a
signer that needs none.

**No authority.** The fields are hints to a device. Validation (`OPR-24`), `spend submit`, `refresh submit`,
`recover finalize` and a guardian (`POL-4`) derive nothing from them and accept a file with them, with
them altered but well formed (`SPN-8`), or without them. The one thing such a field changes is the
refusal code `POL-10` gives an output that is refused anyway. What a device returns is therefore the
planned file with one partial signature added on each input, and each of the three commands MUST accept
it. The two that send strip the fields with the previous transactions (`OPR-46`, `OPR-65`), so the
request, its projected size and what a guardian reads are those of a vault without the option.
