# 07 — The node HTTP API

The five routes a vault node serves, their bodies, status codes and limits, and the closed set
of refusal codes. JSON conventions and byte encodings are `08-wire-contract.md`; the channel
protocol behind `/channel` is `06-node-channel.md`; what each gate decides is
`04-spend-lifecycle.md`.

## Transport

**API-1** A node has one listener and one port for every route: the port of its own first endpoint (`MAN-25`), which
MUST NOT be 0. The guardian binds it when it starts, and until it serves the listener carries only the setup
interface (`MAN-43`). What follows holds from the moment it serves. Under the loopback form of `MAN-4` the node MUST bind
`127.0.0.1` at that port only, with no TLS and no authentication header on any route:
authentication is the coordinator signature in the body of `/sign` and the envelope signature in the
body of `/channel`. This is the rollout stage-1 transport.

Under the routable form the listener MUST serve TLS 1.3 only, presenting a certificate bound to the
node's own sealed channel key (`NCH-44`), and the node MUST NOT also serve any route in plaintext.
The routes and their bodies are the same in both forms. The transport check of `NCH-44` on
`/channel` and the coordinator ingress of `OPS-50` in front of `/sign` precede `API-2`'s request
checks. The read routes apply caller authentication at the point specified by `API-27`.

*The routable listener.* It binds the host and port of the node's own first endpoint: an IP
literal's address, or the first address a host name resolves to. The listening address of `MAN-45` names
another local address instead. Whatever it binds, the node MUST serve a connection only when the
local address and port it arrived at is one of the node's own pinned endpoints, comparing the
canonical text of `MAN-11` with an IPv4 arrival on an IPv6 socket written as its IPv4 address. A
pinned host name stands for every address it resolved to once at startup, and a name that resolves
to nothing refuses the start. Any other arrival MUST be closed before the handshake. A served request
is bound to the pinned endpoint as the manifest writes it, the first on a tie, so a host-name endpoint
stays that name.

*Who is served.* Under the routable form the node MUST decide by the caller that `WIR-39` classes
from the handshake:

| caller | `POST /channel` | `POST /sign` | `GET /pending`, `/events`, `/healthz` |
|---|---|---|---|
| certificate bound to a member's channel key | served (`NCH-44`) | dropped | `API-27` |
| certificate bound to the coordinator auth key | dropped | served | served |
| no certificate, or one bound to no sealed key | dropped | dropped | `API-27` |

*Dropped* means the node closes the connection with no HTTP response. It MUST decide as soon as the
request line names the path, before it checks the method and before it reads any header or body
byte after that line. A request to `/sign` or `/channel` that carries the read credential of
`API-27` MUST also be dropped, before its body is read, even on a connection with that route's
certificate: the credential authorizes reading and nothing else. Under the routable form a
connection to `/sign` is therefore bound at both ends: the node's certificate to its own sealed
channel key, which the coordinator checks before it sends a byte because `OPS-50` requires that it
"MUST authenticate the selected node and endpoint", and the coordinator's to the coordinator auth
key. The coordinator signature in the body is still checked (`SPN-7`). No theorem carries this
table: the model has no caller identity (`API-27`).

**API-2** From its start (`MAN-36`) a node MUST serve exactly these routes:

| method | path | when |
|---|---|---|
| `POST` | `/sign` | always |
| `GET` | `/events` | always |
| `GET` | `/healthz` | always |
| `GET` | `/pending` | always |
| `POST` | `/channel` | when the node has a `[channel]` configuration, which every production node has (`MAN-8`) |

An unknown path answers 404 and a wrong method on a known path answers 405, both with an empty
body. On every route but `/events` the request target MUST be exactly the path: a `?` in it, with or
without anything after it, makes the path unknown, so `/healthz?x=1`, `/healthz?` and `/sign?x=1` all
answer 404. The query of `/events` is `API-17`'s.

On a `GET` route the handler MUST ignore request content. Once it has the request line and headers,
it MUST proceed without checking a body size limit, waiting for the body or reading it. It MUST
close the connection after responding. The header checks of `API-26` and the caller checks of
`API-1` and `API-27` still apply. No theorem carries these request-target or connection rules.

A node MUST refuse to serve at all without channel configuration. Before its start it answers only the four requests
of `WIR-46`, and after it none of them: each is then an unknown path.

A node MUST check a request in this order on every route: method and path, then `API-26`'s header
bounds, then the route's own checks. On `/sign` those are the body size (`API-4`), the request
schema (`API-5`), the admission permit (`API-4`), and the gates of `SPN-5` or `SPN-43`. On
`/channel` they are the poison answer (`API-23`), the concurrency permit and the bounded body read
(`NCH-19`, `NCH-10`), and the envelope checks (`NCH-18`).

**API-3** A node MUST require no request header except as specified for caller authentication
under `API-27`, MUST ignore `Content-Type`, and MUST emit
`Content-Type: application/json` on every response it produces. Every nonempty transport-error body
has the one shape `{"error": "<detail>"}` except `/channel`'s tagged bodies (`NCH-17`). Unknown
members in a `/sign` request body MUST be refused (`API-5`).

**API-4** `/sign` MUST refuse a body larger than 1 048 576 bytes with HTTP 413 before decoding
it, and MUST read the body through a zeroizing buffer since it carries the PIN. The handler
deadline is 10 seconds plus the largest entry of the PIN attempt budget's backoff schedule
(`MAN-23`). On expiry the node answers HTTP 408 but MUST NOT abort the job. It keeps running,
commits its verdict if eligible for the replay log and drains its applicable outbox. `SPN-23`
and `SPN-24` govern which resubmissions can use a replay. A history-capacity refusal keeps the
nonce and propagation effects of its own gate and creates no replay entry. For a SpendRequest,
`SPN-23` requires the node to “stage and propagate the bound refused intent”.

`/sign` is a **bulkhead** with a fixed concurrency of **2**, a hardcoded constant — not
configuration, not manifest-sealed, not adaptive, because an adaptive bound hands the flood
author influence over it. Admission is a non-blocking try-acquire that runs AFTER the size check
and after the body is parsed and its buffer wiped, and BEFORE the job is spawned; on saturation
the request is shed immediately with HTTP 429 and the one fixed body
`{"error":"sign capacity exhausted"}`, never queued. The decision depends on nothing but permit
availability, so the shed response is byte-identical across PIN classes even though the PIN has
by then been read; a shed request consumes no nonce, does no memory-hard work, evicts, stages
and relays nothing. The permit is moved into the detached job, not held by the handler, so it
survives the handler deadline: a request answered 408 holds its permit until its job finishes,
and a disconnecting client cannot release it early (`API-22` fixes the same ownership for
`/pending`). A refresh consumes a permit on the same counter. The bulkhead is per-surface: a
request relayed through `/channel` runs the same ingress work under `NCH-19`'s permit, so no
node-wide memory-hard bound follows from this, and it bounds nothing about the delay to
Lockdown (`DUR-15`). The value is 2 because permits above 1 buy no memory-hard throughput — a
single work lock serialises it — while the handler's own contract invites exactly one overlap:
an honest coordinator's idempotent resubmit after a 408 races its still-running predecessor.

**API-5** `/sign` MUST answer HTTP 400 with an error body for: a body that cannot be read; a body
that does not decode as the tagged request, including one with an unknown outer tag, or with an
unknown or duplicate member at any depth; a `pin` or a `nonce` longer than 64 bytes, or a
`coord_sig` longer than 144 characters, each measured over the UTF-8 bytes of the decoded JSON
string (`WIR-16`); a `spend`, `escape` or `refresh` that is not canonical
base64 (`WIR-5`) or not a decodable PSBT. The three length bounds belong to decoding: a body that
exceeds one is refused before any node state is read, before the nonce is examined or consumed and
before any PIN evaluation, so it consumes no nonce and relays, stages and records nothing. No
admissible request exceeds them, since a PIN is at most 63 bytes (`MAN-20`), and `NCH-21`'s fixed
pad budget is sized to them. Use this same HTTP 400 with an error body for the PSBT checks at the
decode step of `SPN-8`. No detail text is specified for these PSBT errors. Everything decodable that
is refused is a policy outcome at HTTP 200 (`API-12`), including `HISTORY_CAPACITY`.

**API-6** `/sign` MUST answer HTTP 400 when the request's padded canonical form does not fit a
channel envelope under the federation-uniform `max_msg_bytes` (`NCH-43`), with the detail naming the
bound. The check runs after the nonce is consumed (`SPN-8`) and before the relay's fan-out is
reserved (`STO-16`) and any retained-history reservation. A failed fan-out reservation is a policy
outcome at HTTP 200: `HISTORY_CAPACITY` / `relay_outbox_capacity`.

**API-7** `/sign` answers HTTP 500 for an internal encoding failure or a panicked job; a panic
also forces the fail-closed Lockdown of `DUR-9` where a critical lock is poisoned.

**API-8** `/channel` is bounded by `max_msg_bytes` with the channel's own tagged 400 for
oversize, a 5-second body read under a pre-authentication concurrency permit
(`NCH-19`), and has no handler deadline of its own.

**API-26** **Connection bounds.** A node MUST hold at most 128 concurrent TCP connections across all routes, the
setup interface included (`MAN-43`), MUST accept at most 16 KiB of request headers, and MUST allow at most 5
seconds to receive them. Those 5 seconds run from the connection's arrival and include the handshake, so a
connection that stays silent keeps its place no longer than that. One whose handshake is not complete by then is
closed with no response. All three are checked before the body is read and are identical under either PIN.
Malformed or oversize headers answer HTTP 400 and the header timeout answers HTTP 408, with `API-3`'s error
body.

*The members' share.* Under the routable form the node MUST keep 32 of the 128 places for the other
members and MUST assign a place when a connection arrives, before the handshake. A share given only to
callers the handshake has identified would let strangers hold every place before it. A **member
address** is the IP literal of an endpoint the manifest pins for another member, or an address the host
name of such an endpoint gave the last time this node resolved it with success, at startup or to dial.
The node MUST try each name once at startup, and a name that gives nothing neither refuses nor delays
the start. Ports are not compared, and an IPv4 arrival on an IPv6 socket counts as its IPv4 address.

An arrival takes one of the 96 common places while one is free. Otherwise it takes a place of the share
if its source is a member address of a member that holds fewer than `⌊32 / (n − 1)⌋` of them, counted
for the first such member in node-id order. Otherwise the node MUST close it at once. A connection keeps
its place until it closes.

The source address gives a place and no authority: `WIR-39` still classes the caller, and every deadline
is the same. A member that dials from an address the manifest does not pin for it, behind address
translation or from a second interface, has only the common places, and so has the coordinator, whose
address nothing seals. Whoever can connect from a member's address can use up the part of
each member that address belongs to, and no other. A false answer to the lookup of a member's host name
moves that member's part to another address, and only that part. The share does not help against
traffic that fills the host's own accept queue or its link.
Under the loopback form every caller has one address and there is no share. No theorem carries this
requirement.

**API-27** **Authenticated read surfaces.** On every listener that is not loopback a node MUST
answer `/pending`, `/events` and `/healthz` only to an authenticated caller. A caller is
authenticated when the connection's client certificate is bound, as `NCH-44` defines binding, to the
coordinator auth key that `MAN-2` seals, or when the request carries the vault's read credential.
For this check the credential is the one configured on the receiving node (`MAN-46`).
The read credential authorizes these three routes and nothing else: it MUST NOT be the coordinator
auth key, a PIN, a PIN digest or any value that authorizes a request.

After the method, path and header checks in `API-2`, an unauthenticated request MUST be answered
HTTP 401 with an empty body, before the read handler runs. The answer MUST be the same on the
three routes, under either PIN, armed or idle, locked
down or not and poisoned or not, and the node MUST NOT wait on the sign lock or take `/pending`'s
snapshot permit (`API-22`) to give it. An authenticated request is answered exactly as on loopback.

On a loopback listener the three routes stay unauthenticated (`API-1`). `OPS-2`'s poll of every node
uses one of the two credentials on each node directly. `MAN-46` provisions the read credential and
`WIR-40` fixes the header that carries it and the exact unauthenticated answer. A member's channel
certificate does not authenticate a read. No theorem carries this requirement: the model has no
caller identity on a read.

## `POST /sign`

**API-9** The body is an **externally tagged** union: an object with a single member whose KEY is
the variant name, `"spend"` or `"refresh"`, and whose value is the request object. Any other key,
and any member the variant's table does not list, MUST be refused HTTP 400 (`API-5`). The decoder
fixtures are in `WIR-7`, [08 — Wire contract](08-wire-contract.md).

**API-10** A `SpendRequest` has these members and no others. Field order on the wire is as listed; a
receiver MUST accept any order.

| member | JSON type | required | meaning |
|---|---|---|---|
| `spend` | string | yes | base64 PSBT of the user-signed spend (`WIR-5`) |
| `escape` | string | yes | base64 PSBT of the user-signed mandatory Escape |
| `pin` | string | no; missing reads as empty and is refused | the plaintext PIN, at most 64 bytes |
| `nonce` | string | no; missing reads as empty and is refused | 1–64 bytes, any encoding; over 64 fails decode (`API-5`); single-use per logical request |
| `expiry` | integer | no; missing reads as 0 and is refused | unix seconds |
| `policy_version` | integer | no; missing reads as 0 | bound into the signature; must equal the node's own (`API-15`) |
| `coord_sig` | string | no; missing reads as empty and is refused | lowercase hex DER ECDSA over `WIR-21` |

A body without `spend` or `escape` does not decode (HTTP 400): the Escape is mandatory by
schema, so a hostile coordinator cannot strip it.

**API-11** A `RefreshRequest` has `refresh` (required, base64 PSBT of the user-signed
self-spend), `nonce`, `expiry`, `policy_version` and `coord_sig` with the same semantics, and no
`pin` or `escape`. There is no other request kind.

**API-12** A decodable request answers HTTP 200 with one of two externally tagged bodies:

```json
{"accepted": {"commitment_id": "c6b4a2e0f8d6c4b2a0e8f6d4c2b0a8e6f4d2c0b8a6e4f2d0c8b6a4e2f0d8c6b4", "first_seen": 1757456400, "remaining_secs": 86400}}
```

```json
{"refusal": {"code": "DEST_NOT_ALLOWED", "check": "destination_allowlist", "detail": "output 0 pays non-allowlisted scriptPubKey 0014d3f1a9c7e5b3d1f9a7c5e3b1d9f7a5c3e1b9d7", "faults": {"tx": "spend", "entries": [{"output": 0, "code": "DEST_NOT_ALLOWED"}], "truncated": false}}}
```

`API-25` owns refusal diagnostics: "An eligible refusal MUST carry `faults`; every other
refusal MUST omit it."

`commitment_id` is `CHN-26`. For `first_seen` and `remaining_secs`, `SPN-34` says "with
`first_seen` the ingress time and `remaining_secs = fire_at − first_seen`", "A retained acceptance
key returns the commitment's first `Accepted` verbatim until commitment expiry", and "While the pair registered by the commitment's
first acceptance on this node is still resident, an accepted request for that commitment MUST
return that first acceptance's `first_seen` and `remaining_secs`"; and `SPN-34` says "For a hot
spend it is a lower bound on the time until the spend can fire, not that time".
There is no variant carrying a signature or a PSBT, and a body of the retired `{"signed_psbt": …}` shape MUST NOT decode.

**API-13** The refusal `code` is one of exactly these strings and no other:

| code | produced when |
|---|---|
| `WRONG_DESCRIPTOR` | never; declared for completeness |
| `UNKNOWN_INPUT` | an input is not the vault's (`POL-9`), or a mempool-spent input fails `WTC-25`'s replacement test (`SPN-43`) |
| `DEST_NOT_ALLOWED` | an output pays outside the allowlist (`POL-10`) |
| `CHANGE_NOT_DERIVABLE` | an output labelled change does not derive from the vault (`POL-10`) |
| `FEE_EXCEEDS_CAP` | fee above 10% of inputs (`POL-12`) |
| `BAD_SIGHASH` | the user signature is not `SIGHASH_ALL` (`CHN-12`) |
| `USER_SIG_INVALID` | the user signature is missing or does not verify (`CHN-12`) |
| `COMMITMENT_EXPIRED` | expiry outside the freshness window (`SPN-10`, `SPN-17`) |
| `PSBT_INCONSISTENT` | structural, class, prevout, signing or registration inconsistency |
| `BAD_PIN` | wrong PIN, or any PIN on a locked-out node (`SPN-18`) |
| `FRAUD_SUSPECTED` | Lockdown (`DUR-7`) |
| `COORD_AUTH_INVALID` | coordinator signature or nonce length (`SPN-7`, `SPN-5`) |
| `NONCE_REPLAYED` | nonce already seen (`SPN-14`) |
| `COORD_NONCE_CAPACITY` | nonce log full (`SPN-11`) |
| `CANDIDATE_CAPACITY` | candidate registry cannot admit the request's candidate group (`SPN-32`, `SPN-48`) |
| `EXPIRY_TOO_SHORT` | delivery horizon (`SPN-9`) or Hold plus slack (`SPN-30`) |
| `REFRESH_TOO_SOON` | `SPN-46` |
| `REFRESH_FEE_EXCEEDS_CAP` | `SPN-47` |
| `REFRESH_SUBORDINATED` | `SPN-45` |
| `HOT_BUDGET_EXCEEDED` | per-transaction cap (`POL-11`) |
| `HOT_VELOCITY_EXCEEDED` | rolling window or ledger capacity (`POL-16`) |
| `HISTORY_CAPACITY` | the node cannot reserve the required retained history before fresh evaluation, or cannot provisionally reserve a missing Escape binding for a recorded Spend refusal (`SPN-23`, `SPN-43`), or cannot reserve the relay's fan-out (`STO-16`) |

**API-14** The `check` member names the gate. These are the pairs a decoded request can meet:

<!-- formal: S25.Render.api14Checks -->
| code | check |
|---|---|
| `FRAUD_SUSPECTED` | `lockdown` |
| `COORD_AUTH_INVALID` | `coord_sig` |
| `COORD_AUTH_INVALID` | `coord_nonce` |
| `PSBT_INCONSISTENT` | `policy_version` |
| `COMMITMENT_EXPIRED` | `commitment_expiry` |
| `NONCE_REPLAYED` | `coord_nonce` |
| `COORD_NONCE_CAPACITY` | `coord_nonce_capacity` |
| `HISTORY_CAPACITY` | `relay_outbox_capacity` |
| `EXPIRY_TOO_SHORT` | `delivery_horizon` |
| `BAD_PIN` | `pin` |
| `BAD_PIN` | `pin_attempt_budget` |
| `HISTORY_CAPACITY` | `retained_history_capacity` |
| `PSBT_INCONSISTENT` | `psbt_consistency` |
| `UNKNOWN_INPUT` | `input_ownership` |
| `DEST_NOT_ALLOWED` | `destination_allowlist` |
| `FEE_EXCEEDS_CAP` | `fee_cap` |
| `HOT_BUDGET_EXCEEDED` | `hot_budget` |
| `BAD_SIGHASH` | `user_signature` |
| `USER_SIG_INVALID` | `user_signature` |
| `PSBT_INCONSISTENT` | `prevout_ground_truth` |
| `UNKNOWN_INPUT` | `replacement_inputs` |
| `PSBT_INCONSISTENT` | `transaction_class` |
| `HOT_VELOCITY_EXCEEDED` | `hot_budget_velocity` |
| `EXPIRY_TOO_SHORT` | `commitment_expiry` |
| `PSBT_INCONSISTENT` | `signing` |
| `PSBT_INCONSISTENT` | `candidate_identity` |
| `CANDIDATE_CAPACITY` | `candidate_registry_capacity` |
| `REFRESH_SUBORDINATED` | `refresh_subordination` |
| `REFRESH_TOO_SOON` | `refresh_min_interval` |
| `REFRESH_FEE_EXCEEDS_CAP` | `refresh_fee_cap` |
<!-- /formal -->

Pairs the registry also admits, outside the table: `CHANGE_NOT_DERIVABLE` / `verified_change`, when
the refused output is labelled change (`POL-10`), and `PSBT_INCONSISTENT` / `candidate_registration`,
when a candidate cannot be built at registration (`SPN-32`). `WRONG_DESCRIPTOR` is never produced and
has no check.

A check the Escape can reach has an `escape:` prefixed twin — `escape:user_signature`,
`escape:prevout_ground_truth`, `escape:psbt_consistency`, `escape:input_ownership`,
`escape:verified_change`, `escape:destination_allowlist`, `escape:fee_cap`, `escape:hot_budget`,
`escape:transaction_class`. `detail` is free text a client MUST NOT parse. For `HISTORY_CAPACITY`,
`retained_history_capacity` has the fixed detail `retained history reservation unavailable` and
`relay_outbox_capacity` the fixed detail `relay outbox reservation unavailable`, both with no input
or transaction fault list. Neither result MAY reveal any selection, exposure, retirement or PIN bit.
Gate ownership and the handling of a refused request follow `SPN-5`, `SPN-23` and `SPN-43`.

**API-15** The request's `policy_version` is bound into the coordinator signature so it cannot be
tampered with. A node MUST bake its OWN configured `policy_version` into the commitment (`CHN-24`),
never the request's, and one combined verifier MUST first verify the coordinator signature and then
require the request's `policy_version` to equal the node's, at every entry: a direct Spend and a
direct Refresh answer `PSBT_INCONSISTENT` with the locally authored check `policy_version`; a fresh
relay receipt stays silent to the peer and creates no receipt state; an outer-stale receipt stays
stale and creates no state. The mismatch is judged BEFORE the nonce log records anything and before
any PIN, Carrier, claim, intent, holder, candidate or preflight mutation, and before the coordinator
request memo; envelope replay nonces, peer high-water and quota consumption stay outside that
invariant (`SPN-5` gate 4). The node's own value is manifest-sealed (`MAN-2`), so every honest node
holds the same one, the commitment ids agree, and the mismatch refusal is a federation-uniform
policy refusal under `SPN-19`; a node whose value differs from the federation's never reaches
serving (`MAN-11`).

**API-16** A coordinator delivering one request to a federation SHOULD serialise it once, offer
byte-identical bytes to each endpoint in order under a per-endpoint deadline, parse
`commitment_id`, `first_seen`, `remaining_secs` and `code` from the reply, and stop on an
`accepted` whose `commitment_id` equals its own precomputed id or on a `NONCE_REPLAYED` that
follows a possible earlier delivery. It MAY additionally decode `faults` for diagnostics under
`API-25`. A reply's `check` and `detail` MUST remain unparsed for diagnostic authority, MUST NOT
be printed and MUST NOT be retained: a hostile node could echo the PIN into them. The full
delivery contract is `OPR-48`–`OPR-51`.

Allocation MUST be bounded before decoding, including entry storage; the raw exchange bound is
separately owned by `OPR-50`: "These are raw-wire bounds, not a bound on what decoding costs."
The coordinator MUST discard the entire diagnostic member unless it has the shape of `API-25`
and all of these contextual checks pass:

- `tx` names a transaction actually sent in this request;
- every index is in bounds for that transaction's named side;
- the entries have the same side, strictly ascending indices without duplicates, and a nonempty
  length within the cap in `API-25`;
- `truncated = true` accompanies a full cap-length prefix;
- the first entry's code equals the outer refusal code;
- the codes form one admissible family from the eligibility inventory in `API-25`.

To check the last condition without parsing `check`, input entries MUST be homogeneous:
all `PSBT_INCONSISTENT`, all `UNKNOWN_INPUT`, or all `REFRESH_TOO_SOON`, with the last family
admissible only for `tx = refresh`. Output entries MUST use only `CHANGE_NOT_DERIVABLE` and
`DEST_NOT_ALLOWED`, each matching that output's own hint in the sent PSBT. These families allow
the checks in the inventory; a code alone does not identify which check actually ran. The
coordinator MUST NOT interpret `check`, including an `escape:` prefix, to choose a transaction,
a side or a code family.

Validation is structural and contextual, not proof that the node's assertion is true, that it
ran the claimed check, or that `truncated` is truthful. An absent or invalid member is unusable
diagnostics and MUST NOT change the refusal's delivery semantics, watch or retry behavior.
`OPR-8` and `OPR-9` own display, retention and the never-act rule.

## `GET /events`

**API-17** `/events` takes one query parameter, `since=<u64>`, and answers
`{"alerts": [...], "cursor": <u64>}` at HTTP 200, one atomic snapshot of the queue. The reference
parser reads the query string as an exact `since=<integer>` prefix and treats anything else — no
query, an unparsable value, another parameter first or after — as `since=0`; an implementation MUST
accept at least the exact form and MUST treat an unparsable `since` as 0.

**API-18** The queue assigns sequence numbers from 1; a response carries every retained event with
`seq > since` and `cursor = the highest sequence number the queue has ever assigned` — not one less,
and not the highest sequence still retained — so a fresh node answers `cursor: 0` and the cursor
advances even when nothing new is returned. A client that always passes back the returned cursor
never re-fetches and never misses an appended event within the queue's capacity of 1 024 events,
beyond which older ones are evicted (`WTC-20`, `NCH-16`). A diagnostic updated in place keeps its
sequence number, and a dropped one leaves a gap, so a client can miss either (`NCH-16`). Entries,
cursor and sequence numbers belong to one process generation. Each event is one of, with no wrapper
key and discriminated by `kind`:

```json
{"kind": "RECOVERY_PATH_SPEND", "spend_txid": "7a1e5c3d9b8f6e4d2c0a1b3d5f7e9c8b6a4d2e0f1c3b5a7d9e8f6c4b2a0d1e3f", "outpoint": "925d90816847313b28865b47847603635729eef69e36b654526385a69d36aa7f:1", "script": "0020a3f1c9e7b5d3f1a9c7e5b3d1f9a7c5e3b1d9f7a5c3e1b9d7f5a3c1e9b7d5f3a1"}
```

```json
{"kind": "CHANNEL_FRESHNESS_REJECT", "peer_node_id": 3, "reject_count": 12, "skew_secs": 412}
```

`kind` is `RECOVERY_PATH_SPEND`, `UNRECOGNIZED_SPEND` or `CHANNEL_FRESHNESS_REJECT`
(`WTC-17`, `NCH-16`). `/events` carries nothing about pending or armed state, reads only the
alert queue's own lock, and never waits on the sign lock.

## `GET /healthz`

**API-19** `/healthz` answers, at HTTP 200, with exactly the members defined below, `peers` only
under the routable form.
The JSON bodies here and in `WIR-9` are decoder fixtures with fixed decoded values; live
values follow the field definitions below.

```json
{"serving": true, "locked_down": false, "last_deadline_tick": 1757456400, "setup_attempt": "ea0092a24c0a9e9940082122aa2bd91b1b46d683838fbaea3d8c230b5c56a34b", "vault_wallet_serving": true, "vault_chain_sync": {"state": "ready", "percent": null, "automatic_escape_chain_ready": true}, "history_used": 0}
```

`serving` is the constant `true`; `locked_down` is the Lockdown latch; `last_deadline_tick` is `null` before the
deadline driver's first pass and thereafter a unix second bucketed down to a multiple of 10, published by the
deadline driver alone and never regressing — it attests that the deadline driver's own thread is alive and has
not stopped itself on poison, and NOT that the async runtime is scheduling, because that thread is independent
of the runtime (`STO-13`); `setup_attempt` is `tagged_hash("btc-policy/setup-attempt/v0", attempt)` over the 32
bytes of the attempt that started this guardian (`MAN-36`), as 64 lowercase hex characters, the same in every
answer of this guardian; `vault_wallet_serving` is whether the watch-only descriptor wallet is serving the
vault-unspent cache, `false` while the node has fallen back to the full UTXO-set scan (`WTC-6`), fed from the
fallback counter the cache refresher already keeps. The handler reads published values, takes no lock, makes no
backend calls, and answers while every other lock is held.

`vault_chain_sync` is one snapshot published by the cache refresher alone. Its `state` is the
first of these that applies: `ready` when the cache matches a successfully observed current tip;
`stalled` while a full scan is reported stalled or awaits a retry after failure; `scanning` during
a full scan or while it waits for a busy backend; `catching_up` while a cache exists; and
`never_synced` otherwise. A failed tip check clears readiness.
`percent` is the reported whole
percentage, 0 through 100, for an active scan or `null` when unavailable or inapplicable.
`automatic_escape_chain_ready` is true exactly in `ready`. When false, the guardian MUST
show that Automatic Escape is unavailable from its current cache, including at startup.
When true it reports the chain prerequisite only. `WTC-5` still says the fire-time read
"MUST refuse if the cache's anchor is not the current tip".

`history_used` says how full this node's retained history is, as one of the four numbers 0, 50, 80 and
95. It is the highest of them for which the node has used at least that many percent of any one of the
five history ceilings of `STO-7`: accounting records, accounting input references, transaction and
lineage entries, lineage edges, and bytes. It counts the history charges that fresh Spends and
Refreshes have committed, which `STO-7` does once the user signatures verify, and nothing else: no
provisional reservation, replay index, certificate, scan buffer or cohort. So it never falls. The
node publishes it as it commits a charge. What one request takes in bytes is the implementation's
own, so two programs can reach a level at different times. A low number does not promise that the
next request fits, since what is not counted takes room too.

Under the routable form of `MAN-4`, and only there, the body carries one more member, `peers`:
`OPS-75`'s peer-delivery report, one row for every other member in node order. A loopback node's
`/healthz` has no `peers`. A routable decoder fixture:

```json
{"serving": true, "locked_down": false, "last_deadline_tick": 1757456400, "setup_attempt": "ea0092a24c0a9e9940082122aa2bd91b1b46d683838fbaea3d8c230b5c56a34b", "vault_wallet_serving": true, "vault_chain_sync": {"state": "ready", "percent": null, "automatic_escape_chain_ready": true}, "history_used": 0, "peers": [{"member": 1, "ok": true, "failing_since": null}, {"member": 2, "ok": false, "failing_since": 1757456380}]}
```

`member` is the peer's node id; `failing_since` is the unix second at which a delivery to that
peer was first given up unanswered since the peer's last reply, or `null`; `ok` is `true` exactly
while `failing_since` is `null`. The handler reads the rows without the sign lock or any lock a
writer of the rows waits on.

**API-20** Every `/healthz` field MUST be pin-uniform and MUST be byte-identical between an armed pre-`T` node
and an idle one. There is deliberately no arm state, candidate count, `T`, fire deadline or per-commitment
field, and no timing derived from the completion-scheduled release pass; a stale heartbeat beside `locked_down:
true` is the signal of a poison-bricked node (`DUR-9`). Adding a field requires the `DUR-1` test: if a pre-`T`
duress carrier could change it, it does not belong here. `vault_wallet_serving` passes that test because the
cache refresher reads no PIN, duress or arm state, and the byte-identity assertion of `CNF-41` covers it.
`vault_chain_sync` uses only the cache refresher's own chain observations, clock and scan state. No ingress,
arm, release or fire path may drive or delay its publication, and neither `/sign` nor `/channel` reads it. On
the premise of the same starting cache and the same backend replies, clock and refresh schedule, the new
snapshot and chain warning are PIN-uniform. No theorem carries this projection. `peers` is admitted on the same
test because `OPS-75` requires that "The report MUST be derived from transport outcomes alone": its rows change
only with what the links do, never with PIN class, arm state or content. That holds on the premise that the
twin's links answer alike; no theorem carries it, and the formal `/healthz` observation (`S25.ObservationBody`)
does not include `peers`, so law 1 of the proof record says nothing about it. `history_used` is admitted
because it counts only the charge that `STO-7` commits when the user signatures verify, and `STO-7` has a node
make "the same reservation, verification outcome, commit or release" under either PIN. An arm, a release, a fire
pass, a prune and a certificate do not change it. Its premise is `DUR-1`'s: both nodes start alike and have the
same requests, clock, backend, transport and faults. No theorem carries it, and the formal observation does not
include it. Nor does that observation include
`setup_attempt`: that is fixed before the guardian serves, so nothing that happens afterwards changes it. The
observation still has a flag for the generation, which no body carries any more.

## `GET /pending`

**API-21** `/pending` answers, at HTTP 200, `{"pending": ["<commitment_id>", …]}` — the
**sorted** lowercase-hex commitment ids of live hot-class spends this node has accepted and not
yet seen settle. Liveness follows `SPN-42`: "The pending log MUST retain an unsettled entry while
`expiry ≥ now`, including equality, and prune it when `expiry < now`." Sorting is mandatory
because an unsorted projection leaks its container's iteration order, which differs per process
and would break the armed-versus-idle twin comparison `API-20` and `CNF-41` require. It is NOT a
claim of cross-implementation byte identity: equal pending sets MUST decode to equal arrays, but
two implementations MAY serialise them with different insignificant whitespace. Nothing in this
set depends on response bytes matching ACROSS nodes; `DUR-1`'s SILENCE compares one node's bytes
across the two PIN classes, and a per-implementation serialisation constant is PIN-independent.
Refreshes are never listed. Nothing else is present: no expiry, fire time, `T`, arm
state, txid, PSBT, amount, destination, fee, signature material or timestamp.

**API-22** `/pending` serves one snapshot at a time. A concurrent request is shed immediately
with HTTP 429 `{"error":"pending query already in progress"}` (never queued), the permit is held
by the detached snapshot job so a disconnecting poller cannot release it, and a poisoned sign
lock answers HTTP 500 rather than an empty list a poller could read as "nothing pending". A
locked-down node answers this route exactly like any other node. The route waits on the sign
lock, which is the one read surface that does, and `SEC-20` owns the timing channel that
creates.

## `POST /channel`

**API-23** `/channel` is the peer transport of `06-node-channel.md`. Its body is the envelope of
`NCH-11`, its replies are `NCH-17`, and its bounds are `API-8`. This handler runs only after
the connection check in `NCH-44`, which requires that other connections "get no HTTP response
at all". A node that is locked down with
a poisoned critical lock answers HTTP 500 `{"error":"channel task failed unexpectedly"}` before
taking a concurrency permit, reading the body or parsing, as does a panicked job.

## Refusal fault lists

**API-25** An eligible refusal MUST carry `faults`; every other refusal MUST omit it.
Eligibility is exactly this inventory, applied to the first refusing check in the existing
validation order:

| Requirement owner | Items included | Entry code |
|---|---|---|
| `POL-7` | Inputs missing `witness_utxo`, only after its preceding emptiness and map-count rows pass | `PSBT_INCONSISTENT` |
| `POL-9` | Inputs failing vault ownership | `UNKNOWN_INPUT` |
| `POL-10` | Unrecognised outputs | That output's hint-selected `CHANGE_NOT_DERIVABLE` or `DEST_NOT_ALLOWED` |
| `SPN-25` | Confirmed prevout script/value mismatches | `PSBT_INCONSISTENT` |
| `SPN-43` | Inputs failing the replacement test | `UNKNOWN_INPUT` |
| `SPN-46` | Too-young or unconfirmed refresh inputs | `REFRESH_TOO_SOON` |

`S25.Faults.collect` is the executable list rule.

This complete synthetic fixture shows the member:

```json
{"refusal":{"code":"CHANGE_NOT_DERIVABLE","check":"verified_change","detail":"output 1 does not derive from the vault descriptor","faults":{"tx":"spend","entries":[{"output":1,"code":"CHANGE_NOT_DERIVABLE"},{"output":3,"code":"DEST_NOT_ALLOWED"}],"truncated":false}}}
```

`faults` is an object with required members: string `tx`, array `entries` and Boolean `truncated`.
`tx` MUST be `spend`, `escape` or `refresh`, naming the transaction whose indices are reported. It
is explicit because the coordinator does not use `check` to discover an Escape prefix. Each entry
MUST contain exactly one of `input` or `output`, holding a zero-based nonnegative integer index into
that transaction, and `code`, a closed refusal code from `API-13`. Entries MUST contain no other
fields: no `check` and no free text. All entries MUST name the same side and be strictly ascending
by index, with no duplicates.

The transmitted entries MUST be the first 32 failing items of the first refusing eligible check,
or all its failing items if fewer; `truncated` MUST be true exactly when more failing items
exist. An eligible refusal MUST have a first entry. No later check or other transaction may
contribute. The outer `code` MUST equal the first entry's code, and the outer `check` MUST name
the check corresponding to that entry, with the Escape prefix where applicable. Each destination
entry uses its own output hint; the outer verdict still comes from the earliest failing output.
The entry shape does not gain a `check` field.

Earlier structural rows, signature failures, classification, fees, budgets and capacity are outside
the inventory even when they use a code also used inside it. The prefix bound keeps diagnostics
bounded despite `POL-15`'s "no feerate, weight, size, dust, standardness, input or output count"
boundary, within the exchange cap owned by `OPR-50`.

Honest nodes given identical pure evaluation inputs MUST produce the same pure-check list.
Chain-dependent lists may differ at different tips, a useful diagnostic of disagreement; no
serialized byte identity across nodes is required. Within one node this member is covered by
`DUR-1`: normal-PIN and duress-PIN twins MUST have identical members. The listed checks on the
PIN-bearing Spend path run after the PIN gate; Refresh remains pin-less. No gate may move to make a
diagnostic reachable.
