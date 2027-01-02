# 09 — Manifest, configuration, and the ceremony

The immutable per-vault manifest and the preimage that seals it, the vault's configuration
schema and its load-time validation, the guardian process that holds the node's keys and PIN
digests, and the setup ceremony that produces all of it. The ceremony is the trust bootstrap: every state machine in
this set defends a vault whose shape the ceremony decided, and no state machine can compensate
for a setup that saw every signer secret.

## The manifest

**MAN-1** Every vault MUST have one **manifest**: the immutable record, written once at the
ceremony, hash-pinned, distributed to every node and backed up beside the descriptor, that pins
the canonical descriptor, the coordinator auth public key, every node's signing and channel
public keys with their endorsements and transport endpoints, and every federation-uniform
policy value. Any change to it is a new vault. The manifest is the root of both channel trust
and coordinator trust.

**MAN-2** The **manifest preimage** MUST be, with `WIR-18`'s little-endian encoder, exactly:

```
wallet_id                        32 bytes raw                      (CHN-6)
protocol_version                 u32                               = 5 (MAN-3)
coordinator_auth_pubkey          33 bytes raw, compressed
max_msg_bytes                    u64
hot_max_per_tx                   u64  sat
hot_max_per_window               u64  sat
hot_window_secs                  u64
hot_allowlist                    u32 count, then each descriptor as var
                                 — the node's allowlist MINUS the escape descriptor,
                                   each rendered by MAN-39, sorted, deduplicated
escape_descriptor                var, rendered by MAN-39
max_derivation_index             u32
escape_feerate_floor             u64  integer sat/vB
escape_coverage_pct              u8
network                          u8   1 = bitcoin, 2 = the default public signet, 3 = regtest
policy_version                   u32
refresh_min_interval_secs        u64
refresh_max_feerate              u64  sat/vB
nodes                            u32 count, then per node in node_id order:
    node_id                      u16
    signing_pubkey               33 bytes raw
    channel_pubkey               33 bytes raw
    endpoints                    u32 count, then each as var (UTF-8)
```

`manifest_hash` is the tagged hash `btc-policy/manifest/v0` over these bytes (`WIR-27` publishes the
vector). Not serialised separately, because `wallet_id` binds them transitively: the descriptor,
`t`, `n`, the recovery timelock. The six timing values of `MAN-7` are node-local and are not in the
preimage. Hashing the full allowlist, or the un-canonicalised descriptor strings, produces a
different hash and `WRONG_MANIFEST` at startup.

`policy_version` is in the preimage because `CHN-24` binds "the node's own `policy_version`
(never the request's)" into every commitment, which makes it a value the federation must agree on
byte-for-byte: two nodes configured differently compute different `commitment_id`s for identical
transaction bytes, each answers `Accepted`, and each one's partials then name a candidate the
other cannot find (`NCH-24` `UNKNOWN_CANDIDATE`, which `NCH-26` makes retriable until the sending
message's deadline lapses under `NCH-8`). Quorum forms only inside a group that happens to share a
value AND to reach `t`; across the divergence nothing completes. Arming is unaffected — not
because the Carrier identity is uniform, since `NCH-31` derives it through a memory-hard stretch
salted per boot and it is therefore node-local, but because a peer's relay is matched to a Carrier
by the coordinator nonce its memo is keyed on (`NCH-32`). So Lockdown still lands at `T` and the
failure is denial rather than theft — but it is silent and undetectable at runtime. Sealing it
makes the divergence a startup `WRONG_MANIFEST` instead.

The two **refresh bounds** are here for a different reason: not because divergence breaks
agreement — it does not, and `SPN-43` classes `REFRESH_TOO_SOON` as federation-uniform since
`ADR-0019` because the age it reads is chain state, not because the number is sealed — but
because they are shared security policy. `ADR-0006`'s correction states that the
refresh class is "pin-less AND has no Hold — so neither guard applies to it. The refresh class
therefore needs its own bounds: a **minimum refresh interval** and a **tight refresh-specific fee
cap**". They replace two missing guards, and every other burn bound in the set is already sealed
(`POL-17`). Unsealed they were not adjustable either — `OPS-1` states "Once a vault is
sealed, nothing an Operator can do reconfigures it", and `MAN-36` starts a node exactly once — so
leaving them out bought no tunability and only made the effective ceiling unreadable: a refresh
needs `t` signatures, so the operative cap was whichever value the `t`-th most permissive node
held, and under the per-node refresh log that `ADR-0019` has since withdrawn a coordinator
retrying downward could burn each node's acceptance latch without ever reaching `t`. Sealing the
number and reading the age from the chain are two separate decisions; the bound holds only with
both.

**MAN-3** `protocol_version` is the **manifest schema revision**, currently `5`. It is inside the
preimage, so a new revision is a new manifest and a new vault; the domain tags of `WIR-20` stay
`/v0` because they separate domains, not revisions. A node MUST refuse at startup a config whose
`protocol_version` is not the one it implements, as a version error before any other schema check,
and MUST send and require `5` in every channel envelope (`NCH-18`). The same revision is in the
endorsement (`MAN-6`) and coordinator-request (`WIR-21`) preimages.

**No vault was ever sealed at revision 1, 2 or 3.** Every one of them existed only inside this
specification's own history, so an implementation MUST refuse them outright rather than carry
encoders for them. A live vault sealed at revision `4` stays on its own sealed profile; there is no
in-place upgrade (`ADR-0030`). `OPS-31` states "A vault sealed under an older manifest revision is
NOT operable by a newer coordinator on the live path" and "Recovery from its cold artifacts MUST
keep working regardless of revision". `OPR-12` states "A manifest of an older revision from `4`
upward MUST still parse, syntax-tolerantly with every field defaulting, for the cold path".

**MAN-4** Every node's **endpoints** are pinned in the manifest and endorsed by that node, so nobody
— a compromised coordinator, a later config writer — can repoint one node's view of a peer. A
manifest MUST pin its endpoints in exactly one of two forms, and one that mixes them MUST be refused
wherever `MAN-41`'s validator runs:

- **Loopback.** Every endpoint is `127.0.0.1:<port>` with a nonzero port, no two nodes pin the same
  port, and a node's bind port is its own first endpoint's. This is the rollout stage-1 form, for
  one machine and for local testing only. It carries no transport security and none is claimed for
  it.
- **Routable.** Every endpoint is a static `host:port` with a nonzero port. The host is an IP
  address literal that is neither a loopback nor an unspecified address, which includes a WireGuard
  or tailnet address, or a host name pinned as written. No two nodes pin the same endpoint, and a
  node's bind port is its own first endpoint's. Every connection to such an endpoint runs under
  `NCH-44`.

The routable form replaces the loopback form rather than coexisting with it. Clearnet dynamic-IP
topologies are unsupported by design: an endpoint that changes is a different manifest. The
mechanism was decided in `ADR-0031`.

**MAN-5** The manifest is published as `manifest.json` (`MAN-33`) with its fields ordered so
that the file alone suffices to recompute `manifest_hash`. It carries `t`, `n` and
`recovery_timelock` as convenience fields read out of the descriptor, and each node's
`channel_endorsement`, which authenticates the manifest without appearing in its preimage
(`MAN-6`); every other field it carries is hash-bound.

**MAN-6** Each node's **channel endorsement** MUST be a strict-DER ECDSA signature by that node's
Bitcoin signing key over the tagged hash `btc-policy/channel-endorsement/v0` of:

```
wallet_id 32 raw ‖ manifest_hash 32 raw ‖ node_id u16 ‖ channel_pubkey 33 raw
‖ protocol_version u32 ‖ endpoints (u32 count, then each var)
```

It is produced in the ceremony's second round (`MAN-30`) because `manifest_hash` is not known
until every node's public key is in, and the only way to collapse the two rounds is to hand the
coordinator the node secrets. Every node verifies every member's endorsement at startup
(`MAN-11`); the wire never carries one.

## Node configuration

**MAN-7** A vault has one **configuration**: one TOML text, the same for all its nodes, which the
coordinator sends to each guardian at the setup (`MAN-30`). It is parsed with **unknown top-level keys
refused** as a fatal error. What differs between nodes is not in it: the endpoint, the local listening
address, and the address and credential of Bitcoin Core are the **host values** each guardian is started
with (`MAN-25`). The top level:

| key | type | required | default | sealed in `MAN-2` |
|---|---|---|---|---|
| `descriptor` | string | yes | | via `wallet_id` |
| `allowlist` | array of string | yes | | minus escape |
| `escape_descriptor` | string | yes | | yes |
| `max_derivation_index` | u32 | yes | | yes |
| `hold_secs` | u64 | yes | | no |
| `hot_max_per_tx` | u64 | yes | | yes |
| `hot_max_per_window` | u64 | yes | | yes |
| `hot_window_secs` | u64 | yes | | yes |
| `combine_slack_secs` | u64 | no | 180 | no |
| `max_commitment_age_secs` | u64 | yes | | no |
| `refresh_min_interval_secs` | u64 | no | 2 592 000 | yes |
| `refresh_max_feerate` | u64 sat/vB | no | 100 | yes |
| `duress_delay_secs` | u64 | yes; above 0 | | no |
| `epsilon_secs` | u64 | no | 60 | no |
| `delivery_horizon_secs` | u64 | no | 60 | no |
| `escape_coverage_pct` | u8 | no | 95 | yes |
| `escape_feerate_floor` | u64 sat/vB | no | 1 | yes |
| `protocol_version` | u32 | yes | | yes |
| `network` | `"bitcoin"` / `"signet"` / `"regtest"` | yes | | yes |
| `policy_version` | u32 | yes | | yes |
| `pin_attempt_budget` | table | no | `MAN-23` | no |
| `coordinator_auth_pubkey` | 66-hex compressed pubkey | yes | | yes |
| `channel` | table | yes | | partly |
| `escape_operator` | table | no | | no (`MAN-42`) |
| `read_auth` | boolean | no; routable form only | false | no (`MAN-46`) |

The fixed retained-history limits are owned by `STO-7` and have no configuration keys. The node's
keys and PIN digests have none either: they exist only in its guardian's memory (`MAN-15`), and
`MAN-44` refuses the keys that once carried them.

Six timing values are node-local, outside the manifest preimage: `hold_secs`, `duress_delay_secs`,
`epsilon_secs`, `combine_slack_secs`, `delivery_horizon_secs` and `max_commitment_age_secs`. Each
node checks its own against `MAN-9`'s ranges at startup.

At the defaults `delivery_horizon_secs` is 60 and `combine_slack_secs` is 180. `DUR-38` places an
export "at or before `T + combine_slack_secs` and strictly past `T + delivery_horizon_secs`",
giving `(T + 60, T + 180]`, which is 120 seconds long. `S25.Figures.defaultExportWindow` calculates
that length from the two defaults. `S25.Figures.defaultWindowOpen` proves their strict ordering.

There is no fee-cap field (`POL-12` is a constant) and no `duress_response` toggle (duress is one
mandatory mechanism). `duress_delay_secs` MUST be above zero (`MAN-9`): at 0 the
vault locks as soon as the holder decision arms the node, in front of the coercer.

A guardian has no default for `hold_secs` or `duress_delay_secs` and MUST refuse a configuration that lacks
either. The defaults are the setup's (`MAN-27`), which writes both values into the configuration, so a
guardian always shows the wait it runs with (`MAN-30`).
`refresh_min_interval_secs` and `refresh_max_feerate` are sealed (`MAN-2`, `ADR-0018`) and
ceremony-written (`MAN-35`); `pin_attempt_budget` is node-enforced, ceremony-written (`MAN-35`) and
outside the manifest by decision (`ADR-0018`). A value called node-local in this set is one the manifest
hash does not cover; every guardian of a vault gets the same one.

`policy_version` is sealed in `MAN-2`'s preimage, which owns why. A node whose configured value
differs from the federation's fails the `MAN-11` hash check at startup rather than serving and
silently agreeing on nothing.

**MAN-8** The **chain backend** is the guardian's own Bitcoin Core node: a socket address in the form `WIR-14`
fixes, and a `user:password` for HTTP Basic. Both are host values (`MAN-25`) and neither is in the
configuration. That link has no encryption: whoever can read it learns the password, and whoever can change it
decides what the guardian sees of the chain. So the address SHOULD be a loopback one. Any other MUST be reached
only through a network that the Operator keeps private or encrypts, and the guardian MUST print that warning at
its start before it sends the password there. `[channel]` is mandatory and has:

| key | type | required | default |
|---|---|---|---|
| `nodes` | array of `[[channel.nodes]]` | yes; all `n` members | |
| `expected_manifest_hash` | 64-hex | yes | |
| `max_msg_bytes` | usize | yes; the setup's default is 1 048 576 (sealed) | |

Six more limits of the channel are fixed and no key sets them: `max_active_candidates` is 1 024,
`max_candidate_store_bytes` 67 108 864, `per_peer_quota_per_min` 600, `max_concurrent_channel_requests` 64,
`max_response_bytes` 65 536 and `per_send_deadline_secs` 5.

Each `[[channel.nodes]]` entry has `node_id`, `signing_pubkey`, `channel_pubkey`,
`channel_endorsement` (hex DER, empty until the members have endorsed) and `endpoints` (non-empty array), all
mandatory. No key says which member a guardian is: it is the one whose `signing_pubkey` the guardian holds.

**MAN-9** Load-time validation MUST refuse, each with a distinct fatal error, at least: a retired key
(`MAN-44`); a coordinator pubkey that is not 66 hex characters or does not parse; a descriptor that does not
parse or fails `CHN-8`; `hold_secs ≥ max_commitment_age_secs`; `hot_window_secs < max_commitment_age_secs`;
either hot cap zero; `hot_max_per_tx > hot_max_per_window`; `combine_slack_secs < 20` (twice the vault cache
refresh interval); `refresh_min_interval_secs = 0`; `refresh_max_feerate = 0`, which would refuse every refresh
of even one satoshi and so silently strand the vault toward its recovery timelock; `epsilon_secs >
max_commitment_age_secs`; `duress_delay_secs = 0` or `> max_commitment_age_secs`; `[escape_operator]` when
`network` is `"bitcoin"` (`MAN-42`); with `[channel]`: `delivery_horizon_secs = 0` or `≥
max_commitment_age_secs`, or `max_msg_bytes < 511` (`NCH-43`); with `[escape_operator]`: `delivery_horizon_secs
≥ combine_slack_secs`, which leaves `DUR-38`'s export interval empty, or a table that does not carry exactly
what `MAN-42` lists; a listening address or `read_auth` under the loopback form; a listening address that
`MAN-45` refuses; a read credential that `MAN-46` refuses; `escape_coverage_pct` outside `51..=100` — at fifty
or below two input-disjoint Escapes delivering a half each can both cover one common denominator, and from 51 up
`S25.Figures.disjointCoverage` proves they cannot, given a positive denominator that the two deliveries together
do not exceed (where that applies is `DUR-28`'s); `escape_coverage_pct = 100` with a positive
`escape_feerate_floor`; `hold_secs + combine_slack_secs > max_commitment_age_secs`; an escape descriptor absent
from the allowlist; one that fails `MAN-51` on mainnet; a network flavour mismatch (`POL-8`); an invalid attempt budget (`MAN-23`); `t < 2` or `n ≠ 2t − 1`.

`S25.exportWindowOpen` proves that a configuration `S25.Policy.valid` accepts, and that provisions
an escape operator, has `delivery_horizon_secs < combine_slack_secs`; `S25.exportInstant` adds that
the second after `T + delivery_horizon_secs` is then inside the interval for every `T`. Both take
the configuration's validity and an escape-operator entry. A node with no `[escape_operator]`
is not refused merely for an empty interval.

**MAN-10** Role collision MUST be refused at load, comparing curve points: the coordinator auth
key equal to the user key, to any recovery key, to any node key, or to the channel key this node's
guardian holds. `DOM-12` states "The recovery keys MUST be distinct from every other role and from
each other".

**MAN-11** The guardian MUST verify, at the endorsement and again when it prepares to start (`MAN-36`), in
this order, the shared checks of `MAN-41` over the sealed values its configuration carries and then its local
checks.

The shared checks: the node count equals the descriptor's; canonical node order and ids form a
bijection with no gaps or duplicates (`CHN-7`); every `signing_pubkey` equals the canonical key at
its id; every `channel_pubkey` parses and differs from the coordinator key; every endpoint is a
canonical `host:port` whose round-trip rendering is byte-identical; the endpoints take exactly one
of `MAN-4`'s two forms; the recomputed `manifest_hash`
equals `expected_manifest_hash`; and, at the preparation, every member's endorsement verifies (`MAN-6`).

The local checks: exactly one member has the signing key the guardian holds (`MAN-18`), which is its node id;
that member's channel key is the one the guardian holds (`MAN-19`); and that member's endpoints are, in order,
the ones the guardian was started with (`MAN-25`), so its listener is at the port of its first endpoint. A
failure refuses the request. `MAN-30` and `MAN-36` own what the guardian keeps after a refusal.

**MAN-12** `max_msg_bytes` is the one `[channel]` value in the preimage. A node whose value
differs from the sealed one fails the hash check.

**MAN-14** `network` is sealed. It selects address encodings and identifies the backend chain
(`WTC-3`); it changes no key derivation and no scriptPubKey. Exactly `bitcoin`, `signet` (the
default public signet) and `regtest` are accepted; testnet3, testnet4, aliases and custom
signets are refused with the allowed set named.

A guardian MUST refuse to endorse or to prepare (`MAN-30`, `MAN-36`) a configuration whose `network`
is `bitcoin` unless it was itself started with an explicit pilot setting (`MAN-25`). The setting is an
argument typed on the guardian's own host. No message of the setup carries it, so the coordinator cannot
turn it on. `signet` and `regtest` need none. The setting changes nothing else.

## Keys on the node

**MAN-15** A node holds no signing key at rest. Each node runs as a **guardian**: one
operating-system process from its setup to its death, started once (`MAN-25`). Until it serves, the coordinator
reaches it over its setup interface (`MAN-43`). The node's signing key, channel key and PIN digests exist only in the
guardian's memory: none of them, and no material they could be derived from, is ever written to a
file, a RAM disk or an output stream, and none is ever read from one. A guardian writes no file at all. One that
stops, before or after its start and for any reason, is dead (`ADR-0007`, `ADR-0032`).

**MAN-16** The guardian MUST draw its **parent secret** at its start as 32 bytes (256 bits) from the
operating system's random generator, into memory locked against paging, and MUST draw again until
the bytes, read as an unsigned big-endian integer, lie in `[1, q − 1]`, where
`q = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141` is the secp256k1 group
order. The drawn bytes MUST NOT be reduced modulo `q` or hashed into another parent secret. The
guardian MUST disable core dumps of its process before the draw.

The **signing key** is the parent's `/0/0` child:
[BIP-32](https://github.com/bitcoin/bips/blob/master/bip-0032.mediawiki)'s private parent key to
private child key function, applied twice with child number 0, unhardened. The first step takes the
parent secret and the **guardian chain code**, one public constant; the second takes the first
step's child key and child chain code. The constant is the SHA-256 of the 33 ASCII bytes between
the quotation marks:

```
SHA-256("btc-policy/guardian-chain-code/v0")
  = c4fd894ebff0ae229bdcaa598b9c70f91e67e3c904e263f1664bdfd092025f7d
```

It is a plain hash of a text and not one of `WIR-20`'s tags. When BIP-32 declares either child
invalid, because the left half of the HMAC is at least `q` or the child key is zero, the guardian
MUST discard everything and draw a new parent secret; it MUST NOT take the next child number. A
public key is the compressed SEC encoding of its scalar times the secp256k1 generator.

Every guardian derives its key this way, whether or not its vault takes the option of `MAN-47`. The
guardian draws before it is paired, when nothing can say which. One
derivation has no mode to configure or to get wrong. Nothing about the key is configured: there is
no salt, cost, path or chain code to choose.

**MAN-17** The channel key is `NCH-4`'s derivation from the signing secret, computed in the
guardian's memory at its start and held in locked memory beside the signing key. The guardian
MUST wipe the parent secret and the first step's child key before it shows its pairing code, so that
only the signing key and the channel key remain. Its **public bundle** is the JSON
object of `WIR-13` with exactly `parent_pubkey`, `signing_pubkey` and `channel_pubkey`, and it is the
answer to the pairing (`MAN-49`). `parent_pubkey` is the parent
secret's public key. The bundle names no endpoint. A node's endpoints come from its pairing code, and its
endorsement covers them (`MAN-6`).

BIP-32 warns that a parent extended public key together with any unhardened private key below it is
"equivalent to knowing the parent extended private key". The parent public key and the chain code
are both public, so whoever takes a node's signing key can compute its parent secret as well.
Nothing more is lost by that: the parent secret has no other use, and the signing key is the only
key below it that any vault uses. The wipe leaves one copy of the node's authority instead of two;
it does not hide the parent secret from a holder of the signing key.

**MAN-18** A node MUST refuse to start if the signing public key its guardian holds is not one of
the descriptor's federation node keys: a node holding a key no descriptor names would validate and "sign" every
request while producing partials that can never combine.

**MAN-19** The channel public key held under `MAN-17` MUST equal the manifest's entry for this node's id.

## PINs

**MAN-20** The Operator types the two PINs at the coordinator, once for the whole vault, after every guardian
has endorsed (`MAN-24`). They are
each of 1 to 63 bytes, and each is typed twice, with
terminal echo suppressed when standard input is a terminal. The coordinator MUST refuse two
entries of one PIN that differ, and a Normal and a Duress PIN that are equal, before it sends either. It MUST
hold them in memory locked against paging, with its core dumps disabled before it reads them, MUST send them only in
the preparation of `MAN-36`, and MUST wipe them as soon as every guardian is ready or the setup fails. No PIN is an
argument, and none reaches a file, a log, an error text or an answer.

The guardian MUST check both lengths and refuse two equal PINs again. It MUST hold the received request in
memory locked against paging, as the coordinator holds what it sends, and MUST wipe it, or the part that
arrived, once it has the two digests or the request ends in any other way. What a TLS library buffers on the
way, at either end, is outside the two rules on locked memory and wiping, and a program's documents MUST say
what can remain there. The two MUST be deliberately distinct — never typo-neighbours — because a false duress
trigger costs a full Recovery ceremony (`ADR-0005`); the programs check only equality. There is no separate
enrolment step, and no PIN or PIN digest reaches any artifact. Request limits are cited in `WIR-16`.

**MAN-21** The guardian MUST hash each PIN into one **PIN digest**, a slot in its memory: a fresh
16-byte salt from the operating system's random generator, and Argon2id version `0x13` with
`t = 3` passes, `m = 65536` KiB, parallelism `p = 4` and a 32-byte output, over the PIN as password
with empty secret and associated data. It MUST refuse two equal salts, which refuses the preparation. A slot
keeps its parameters, its salt and a verifier derived from the salt and the Argon2id output; the
output itself is wiped. No stored field names a slot's role, and the two slots MUST be kept in an
order drawn from the random generator. Both MUST be held in locked memory and MUST NOT be written
anywhere. The evaluation of the two slots belongs to `SPN-16`. The digest premise belongs to `SEC-10`.

**MAN-22** The Carrier KDF (`NCH-31`) MUST use the stronger of the two slots' Argon2 versions, the
element-wise maximum of their `m`, `t` and `p`, a 32-byte output, and one 32-byte random salt
drawn at process start; it MUST share one node-wide work slot with PIN evaluation so that at most
one Argon2 memory matrix exists at a time.

**MAN-23** The **PIN attempt budget** is `[pin_attempt_budget]` with `max_attempts` (default 5,
range 1..=1 024), `window_secs` (default 3 600, ≥ 1), `backoff_schedule` (default `[0]`,
non-empty), and `lockout_secs` (default 900, ≥ 1). It is RAM-only, node-lifetime, and lives under
the sign lock so check-and-charge is atomic. Charging MUST be: first clear an expired lockout;
slide the window by dropping failures older than `window_secs`; then, for a WRONG verdict only
while not locked, record the failure, apply the backoff indexed by the pre-failure count and
clamped to the schedule's last entry, and if the failure count reaches `max_attempts` set
`locked_until = now + backoff + lockout_secs`. Every branch performs the same-shaped writes with
constant-time selection so a normal and a duress PIN take an identical path. A correct PIN does
not reset the count; a wrong PIN while locked does not extend the lockout. Lockout itself
produces denial (`SPN-18`). A valid duress PIN still records its intent while locked out, bound
at gate 12 to the pair an exact retained lookup names (`DUR-4`), so a later holder decision on that
pair inherits its mark. The limits of that binding are `DUR-34`'s.

## The ceremony

**MAN-24** The ceremony sets a vault up through the coordinator. No step writes a file by hand, copies one between
machines or fills one in.

| step | machine | what happens |
|---|---|---|
| 1 | each escape-key device, and the user and recovery devices | each key made on the device that holds it (`MAN-26`) |
| 2 | each node host | the guardian is started, and shows its pairing code (`MAN-25`, `MAN-49`) |
| 3 | the coordinator | `key new`, the coordinator auth key (`OPR-88`) |
| 4 | the coordinator | `setup` takes the pairing codes and the public values (`MAN-27`) |
| 5 | the coordinator, over the setup interface | pairing with every guardian (`MAN-49`) |
| 6 | the same | the whole configuration to every guardian, which endorses it and shows it (`MAN-30`) |
| 7 | the Operator, at the guardians' screens | the values read at one guardian, and the check code compared at all of them (`MAN-50`) |
| 8 | the coordinator | both PINs, typed twice (`MAN-20`) |
| 9 | the coordinator, over the setup interface | every guardian prepared (`MAN-36`) |
| 10 | the coordinator | the sealed set written (`MAN-31`, `MAN-32`, `MAN-33`) |
| 11 | the coordinator, over the setup interface | every guardian started, and seen to serve (`MAN-36`) |

The device rules are `DOM-13`: "No machine MAY ever hold two federation node secrets", and
`DOM-11`: "Each escape key MUST be generated independently on a device that holds no other
vault role."

Nothing is funded before step 11 has ended, so any failure may end the setup. A guardian that dies before then
takes its key with it: the Operator starts another one, and steps 4 to 11 run again for the whole vault. A
coordinator that stops before step 11 can run `setup` again with the same coordinator auth key and the same
living guardians, because each of them knows that key from its pairing. The new run takes every pairing code
again. A living guardian's is the one that it showed. Once some guardian has been started and no run has reached
its end (`MAN-36`), the Operator MUST stop every guardian and begin again at step 2: a guardian that serves has
no setup interface.

**MAN-25** **The guardian's start.** The Operator starts the guardian on its own host and gives it the host
values: as arguments, its endpoint or endpoints (`MAN-4`), the address of its Bitcoin Core, optionally a
listening address (`MAN-45`), the pilot setting of `MAN-14` and, for a vault with an escape operator, that a
second secret follows; and on standard input, with terminal echo suppressed when it is a terminal, one line with
the `user:password` of that Bitcoin Core and then, when announced, one with the 64 lowercase hex characters of
`MAN-42`'s credential. A line MUST be refused when it has more than 4096 bytes before its line feed. Neither
secret MAY be an argument, and neither goes to the coordinator: with the first, one machine would reach every
vault member's view of the chain, and `OPS-60` forbids the second there.

The guardian MUST make its keys on that host and in that process (`MAN-15`, `MAN-16`, `MAN-17`), bind its listener,
and then show its pairing code (`MAN-49`). It MUST check its Bitcoin Core (`WTC-3`) before it shows the code, except for
the network, which it learns from the configuration. Apart from the one-time secret in that code it prints no
secret, and it writes none. A failure at any of this ends the process, and the host starts a new one.

**MAN-26** The ceremony generates no user, recovery or escape key. Each is made on the device that
holds it, and the ceremony input carries only its public form (`MAN-27`): the user key and each
recovery key as one definite compressed public key, or under the option of `MAN-47` as an extended
public key with origin, and the escape wallet as a descriptor in `MAN-39`'s grammar. `setup`
MUST warn that a shared-seed escape turns duress
into theft, and that `DOM-11` forbids an escape wallet that one key can spend, or that can be spent
without waiting for its lock. It gives this warning for every descriptor, whatever `MAN-51` finds.

Every descriptor key MUST be a ranged extended public key with origin. The escape wallet's
**cosigners** are the distinct key expressions of its descriptor, as `MAN-39` renders them (origin,
extended key, path and wildcard), in first-occurrence order in its parsed tree, each with the eight
lowercase hex characters of its origin's master fingerprint; repeated uses of one expression name
one cosigner. The descriptor and the cosigners read from it are the escape wallet's **bundle** in
the ceremony input. A bundle that breaks the precondition MUST be refused. This is an
escape-ceremony precondition, not a restriction on the public descriptor grammar for other uses.
Subject to these bundle preconditions and all other ceremony validation requirements, including
`MAN-27`, `POL-8` and all of `MAN-28`, the ceremony MUST accept any escape descriptor in the public
grammar. On mainnet the two properties of `MAN-51` are required as well. Beyond these it MUST NOT require a
single numeric threshold, classify the spending policy, or add a policy-eligibility test. The Operator MAY construct this bundle using their own multisig tooling;
the ceremony adds no multisig construction command.

**MAN-51** **The escape wallet check.** It asks two questions about the descriptor of the escape wallet:

1. Can one cosigner alone spend from it?
2. Can it be spent without a relative lock of fourteen days?

On `network = "bitcoin"` a descriptor for which either answer is yes MUST be refused, with an error that says
which (`ADR-0041`). On a test network it is accepted, and `setup` warns (`MAN-29`).

Both answers come from one reading of the descriptor, as `MAN-39` renders it. It is **open** for a set of
cosigners and a set of met conditions by this table, where an alias stands for the form that `MAN-39` gives it:

| expression | is open when |
|---|---|
| a key in `pk`, `pkh`, `wpkh`, `pk_k` or `pk_h` | its cosigner is in the set |
| `multi`, `sortedmulti` or `multi_a` with the number `k` | at least `k` of its key positions have their cosigner in the set; a repeated key counts at each position |
| `older`, `after` or a hash | the condition is met |
| `1`; `0` | always; never |
| `and_v(X,Y)`, `and_b(X,Y)` | both are open |
| `or_b(X,Y)`, `or_c(X,Y)`, `or_d(X,Y)`, `or_i(X,Y)` | one of them is open |
| `andor(X,Y,Z)` | `X` and `Y` are open, or `Z` is |
| `thresh(k,X_1,…,X_n)` | at least `k` of them are open |
| a wrapper, `sh` or `wsh` | what it wraps is open |
| `tr(K)`, `tr(K,TREE)` | the cosigner of `K` is in the set, or a leaf of the tree is open |

- The first answer is yes when the descriptor is open for some single cosigner with every `older`, every
  `after` and every hash met.
- The second is yes when it is open for all cosigners with every `after` and every hash met, and of the
  `older` conditions only those that wait less than fourteen days. An `older(x)`, where Miniscript has `x` from
  1 through 2³¹ − 1, waits fourteen days or more when
  the low 16 bits of `x` are at least 2016 and its bit 22 is clear, or at least 2363 and its bit 22 is set, since that
  bit counts in steps of 512 seconds (BIP-68). Its other bits change nothing.

The reading takes a hash as known to everyone and an absolute time as past, because neither is a key or a
lock on each coin. It can answer yes for a way that nobody can use: where Bitcoin does not let two conditions be
met together or limits a script, or where nobody can sign for a key, such as a Taproot internal key made for
that. Such a wallet is refused on mainnet all the same. The reading does not answer no for a way that exists, as long as
two cosigners are two keys. `MAN-28` refuses two that share one, within the limits it states. It says nothing about who holds a key or where, nor
whether the wallet survives the loss of one (`DOM-11`, `OPS-60`).

Every `tr` is open for one cosigner. So is every wallet of a single key that can be spent at all, and every
such wallet without an `older` is open without a lock. A wallet that nobody can spend may pass, such as one that
needs a lock in blocks and a lock in time on the same coin. Neither this check nor the restoring of its keys
(`OPS-61`) shows that; only a spend from it does. `wsh(and_v(v:older(x),multi(2,A,B,C)))` passes when `x` is 2016.

**MAN-27** The setup takes the public key of the coordinator auth key that `key new` made (`OPR-88`). That key
stays in its own file, and no artifact of the setup holds its secret.

`setup` MUST take its input (`WIR-14`) by asking for each value in turn, showing the default of a value that has one,
or as one JSON text that states them all. Either way it is the network; the user key, the recovery keys and the recovery
timelock; the request for the option of `MAN-47`, whose changed members `MAN-47` lists; the
escape descriptor; the hot allowlist; the policy values (`MAN-7`'s
sealed set, `hold_secs` and the timing knobs, `policy_version`, `max_msg_bytes`); and one pairing code for each
guardian (`MAN-49`). It MAY carry the public part of an `[escape_operator]` table (`MAN-42`) and the request for
`read_auth` (`MAN-46`). Every value in it is public, except that a pairing code is a secret until its guardian is paired.
A member the input schema does not list MUST be refused at every depth.

`hold_secs` and `duress_delay_secs` are each optional in the input. For one that the input leaves out the
setup MUST take the **standard wait** of 21600 seconds, six hours, whatever the other one says
(`ADR-0039`). `max_commitment_age_secs` has no default, and `MAN-9` refuses one below 21780 seconds when the
Hold and `combine_slack_secs` are at their defaults.

It MUST ask for every value it seals rather than defaulting one silently: a sealed value the
Operator never chose is frozen for the vault's life by `OPS-1`, and the refresh bounds in particular
price a burn ceiling the Operator is the only party able to size. It SHOULD ask for
`pin_attempt_budget` on the same reasoning even though that one is unsealed (`F15`).
After the pairing it MUST: validate the escape descriptor against `MAN-26`; refuse any federation shape but
`t ≥ 2, n = 2t − 1`; sort the guardians into canonical order and assign ids (`CHN-7`); build and
parse the descriptor against the template (`CHN-8`); compute `wallet_id`; run the independence check
(`MAN-28`) and refuse on any violation; validate endpoints (`MAN-4`); check the key flavour
(`POL-8`); run the unsigned phase of `MAN-41`'s validator; compute `manifest_hash`; and render the configuration
(`MAN-35`). It MUST do all of this before it sends the configuration to any guardian.

**MAN-28** The **independence check** MUST cover every escape-wallet cosigner of `MAN-26`,
enforcing its precondition: "Every descriptor key MUST be a ranged extended
public key with origin." It MUST also refuse a key-less escape descriptor. One ranged key does
not excuse another definite or origin-less key. For each cosigner it MUST compare the derived
keys over the inclusive range
`0..=max_derivation_index`, on every branch of a multipath descriptor, and all available
ancestor public keys (including the supplied extended key's public key), against the user key,
every node key, every recovery key and the coordinator auth key. It MUST refuse any equality. It MUST also refuse:

- equality of the normalized escape and hot descriptor strings;
- any intersection of any escape cosigner's derived-plus-ancestor key set with the hot wallet's
  keys, derived over the same inclusive range and all multipath branches, including available
  ancestor keys and any definite keys;
- any escape cosigner's master fingerprint matching any master fingerprint in the hot
  descriptor's origins;
- two escape cosigners sharing a master fingerprint, even if their key expressions differ;
- any intersection of the derived-plus-ancestor key sets of two escape cosigners, over the same inclusive
  range and all multipath branches. An origin is supplied and not proof, so one key under two origins
  would otherwise count as two cosigners.

The ancestor public keys that are **available** for an expression are those of the extended key it supplies and of each
step of its own path before the derived key. They come from that expression alone: the check
compares the finished sets, and derives no key to link one expression with another.

Every comparison of public keys in this check is one of x coordinates, because whoever can sign for a key can sign for
its negation, and Taproot carries the x coordinate alone.

`independence.txt` MUST record every cosigner's key expression and master fingerprint, every
compared key and its role, the scanned range and branches, the per-cosigner verdict and the
overall verdict, and the residual limits of the check. Among the limits is a cosigner whose supplied extended
key is an unhardened child of an extended key that another cosigner shows, under another fingerprint: whoever
holds the parent's private key then holds both, and the sets need not meet. The evidence MUST NOT claim seed
independence or physical device separation: same-seed keys at unrelated paths are unlinkable,
origin metadata is supplied rather than proof, undisclosed ancestor keys cannot be recovered
from an extended public key, and device separation is unverifiable. Fingerprint comparison is
defence in depth, not proof of independent custody; a collision is still refused. The descriptor's
vault keys are definite (`CHN-3`: "one compressed secp256k1 public key"), so their lack of origin
cannot excuse omitting the public-key comparisons.

With the option of `MAN-47` every vault key has known ancestors and a fingerprint. Its **key set** is
its parent public key, the `/0` child and the `/0/0` child; its fingerprint is the one in its origin,
which for a guardian is the origin `MAN-47` makes. The ceremony MUST then also refuse:

- a public key that is in the key sets of two vault keys, or that is in one of them and is the
  coordinator auth key or a key of any escape cosigner's or the hot wallet's derived-plus-ancestor set;
- a fingerprint that two vault keys share, or that a vault key shares with an escape cosigner;
- a fingerprint that a recovery key shares with an origin of the hot descriptor.

Refusing a shared fingerprint takes away no supported case. `DOM-12` says "The recovery keys MUST be
distinct from every other role and from each other", `MAN-47` gives each of these keys its own device,
and a device looks for its key by the fingerprint, which a second key would make ambiguous. A guardian
whose four-byte fingerprint collides by chance is replaced by a new one. A fingerprint the user key
shares with the hot wallet MUST be recorded and not refused: `DOM-14` says "The hot wallet carries no
independence requirement", so one device may hold both in separate accounts. A fingerprint that a
guardian's key shares with the hot wallet is also recorded and not refused: the guardian draws its parent
itself, so only a false origin or chance gives that match.

**MAN-29** **What the Operator sees before the PINs.** Before it asks for a PIN, `setup` MUST print the
escape-custody warning of `MAN-26`; the recovery timelock in days; `hold_secs` and `duress_delay_secs`, whether
or not the input gave them; that `duress_delay_secs` is a ceiling (`DUR-14`), with `SEC-37`'s floor beside it
under every condition `SEC-37` attaches to the floor; and that contacts who watch the escape wallet (`OPS-60`)
learn only of coins that reach it, which no sweep sends before Lockdown, and learn nothing when the duress PIN
is used. For every `older` of the escape descriptor it MUST print the wait that consensus enforces for that
argument (BIP-68 reads its low 16 bits, and with bit 22 set counts in 512-second steps), and say so when that is
no wait at all: an argument of 65536 looks like a long lock and is none. On a test network it MUST also say which answer of
`MAN-51` is yes, where one is, and that mainnet refuses such a wallet. It MUST then show
the check code of `MAN-50`, tell the Operator to read the values at one guardian and compare the code at all of
them, and ask for no PIN before the Operator confirms with a typed `yes` that every guardian shows that code.

When `hold_secs` is below `duress_delay_secs`, a payment made with the duress PIN can end the quiet time before the whole
delay has run (`SEC-37`). On every network `setup` MUST then say so before it pairs with any guardian: both values, and the
quiet time that remains, which is `hold_secs − epsilon_secs` and zero if that is negative, in hours, minutes and seconds. It goes on only after a typed `yes`. It MUST NOT
refuse the two values for this, however short the Hold is (`ADR-0039`).

With the sealed set it writes its public records into `record/`, beside `sealed/` in its output folder
(`MAN-32`): `independence.txt` (`MAN-28`), and `timelock-confirmation.txt` when `OPR-78` requires a typed
confirmation. Nothing reads them back. They are for the Operator and an auditor, and hold no secret and no
pairing code.

**MAN-30** **The endorsement.** The coordinator sends each paired guardian the whole configuration (`MAN-35`),
with every `channel_endorsement` empty (`WIR-46`). It carries the sealed values, the values the manifest hash
leaves out and the expected manifest hash, and no secret. The guardian MUST refuse a retired key (`MAN-44`), run
the unsigned phase of `MAN-41`'s validator and the local checks of `MAN-11`, require the recomputed
`manifest_hash` to equal the configuration's `expected_manifest_hash` and its `coordinator_auth_pubkey` to equal
the key that paired the guardian (`MAN-49`), apply `MAN-14`'s pilot rule and `MAN-38`'s, check the ranges of
`MAN-9`, and sign the endorsement of `MAN-6` with the signing key it holds. The signature is its answer.

The signature covers the manifest hash and not the rest of the configuration. So the guardian MUST keep in
memory the last configuration it endorsed, which is the only one it can prepare (`MAN-36`), and MUST show it on
its screen (`MAN-50`). The coordinator may send another configuration before the start, after a refusal or a
mistake. Each one that reaches step 8 of `WIR-46` undoes the earlier endorsement and any preparation before it
is checked, so after a refused one the guardian has endorsed none.

The coordinator MUST verify each signature (`MAN-6`) before it goes on, and MUST NOT ask for a PIN before it has
all of them.

**MAN-31** When every guardian has answered that it is ready (`MAN-36`), and before it starts any, `setup` MUST
write the sealed set. Before writing it MUST run the endorsed phase of `MAN-41`'s validator against the set it is about to
write, verify every endorsement (`MAN-6`), and under the option of `MAN-47` run `MAN-48`'s check on `wallet-policy.json`.
A set that exists does not show that its guardians serve: the setup's own end does (`MAN-36`). When the setup fails
after the set is written, `setup` MUST say that the vault is not to be funded and name the set for removal.

**MAN-32** `setup` MUST render the entire artifact set in memory and stage it under a per-invocation directory
beside `sealed/` before ANY of it is published, check the staged set with the reader offline verification uses,
then publish the complete set with one same-filesystem rename to `sealed/`. An interrupted setup therefore
exposes either no set or one complete set. It MUST refuse an output folder that exists — never accept, merge or
overwrite, even byte-identical bytes — so an unsafe hand copy cannot be blessed. It checks this before it pairs,
and creates the folder only when it is about to write the set (`MAN-31`), so a setup that fails before that
leaves nothing. No run adopts or reclaims another run's folder. The rename is not synced to disk, so a host
power loss can leave an incomplete `sealed/`, and the Operator then begins again with new guardians. The parent
namespace is `MAN-40`.

On a filesystem with meaningful mode bits, `setup` MUST create each
directory with mode `0700` and each file with mode `0600`, regardless of the umask. Readers MUST
accept other modes on public artifacts and their copies. `MAN-40` governs filesystems without
meaningful mode bits.

**MAN-33** The sealed set MUST be these public files and nothing else: `manifest.json` (`MAN-5`);
`descriptor.txt`, `wallet-id.txt`, `manifest-hash.txt`, `coordinator-auth.pubkey`;
`descriptor-backup.json` (`OPS-23`), which pairs the sealed vault descriptor with the network in one
file; `configuration.toml`, the configuration with the members' endorsements (`MAN-35`); `wallet-policy.json` (`MAN-48`)
if the ceremony took the option of `MAN-47`, and only then; and `backup-index.json`, an object with
exactly two members: `generation`, which is `manifest_hash`, and `files`, an object that
maps the name of every other file of the set, each once, to the lowercase hex SHA-256 of its bytes.
Both objects are closed. A reader MUST refuse any unlisted member, including a `files` member that
names no other file of the set; `MAN-48` has the one exception. Duplicate member names are refused under
`WIR-1`. The set is its own backup (`OPS-24`). Every file is rendered from the verified
state, never from a sibling.

No secret is in the set, and no guardian reads it: a guardian's configuration is what the setup sent it.
Deliberately absent from every artifact: every guardian's keys and PIN digests, which exist only in its memory
(`MAN-15`); each guardian's host values (`MAN-25`), except its endpoints, which the manifest pins; the
coordinator auth secret (`OPR-88`); the escape wallet secrets and the recovery keys; and the credentials of
`MAN-42` and `MAN-46`, but for the read credentials' own file (`MAN-46`).

The table limits the stored byte length of the listed artifacts, including any trailing newline.

| file | maximum, bytes |
|---|---|
| `manifest.json` | 131 072 |
| `configuration.toml` | 262 144 |
| `descriptor.txt`, `descriptor-backup.json`, `wallet-policy.json`, `backup-index.json` | 16 384 |
| `wallet-id.txt`, `manifest-hash.txt`, `coordinator-auth.pubkey` | 256 |

A file of exactly its maximum passes the size check. The setup MUST refuse to write a larger
one, and a reader MUST refuse a larger one before parsing it. Apply the limits to the listed files
wherever they are read for the live vault or backup verification, including
copies, and to the configuration a guardian receives. Cold Recovery keeps the artifact readers
of `OPR-12` and `OPR-74`.

**MAN-34** A secret file the ceremony or the program writes — the coordinator auth key of `key new`, the read
credential of `MAN-46`, the escape wallet's session credential and TLS seed — MUST be created owner-only from
birth, with mode `0600`, exclusively so that an existing file is never written, opened without following a
symbolic link, and written in full before the program reports it written.

**MAN-35** **The configuration** is public, and one text serves the whole vault. `WIR-15` owns its
text. `setup` MUST write into it all sealed values, `hold_secs`, `duress_delay_secs` and the whole `[pin_attempt_budget]`
block. For the attempt budget's defaults, see `WIR-14`.

**The configuration check.** `setup` MUST check the configuration it renders before it sends it and again before it
writes the sealed set, the guardian the one it receives, and `backup verify` the one of the set (`OPR-92`). It passes only
when all of these hold.

1. Its bytes are the canonical text `WIR-15` fixes for the values it carries. An empty text, another
   TOML spelling of the same values, and a comment or key of its own all fail.
2. Its descriptor, sealed values (`MAN-2`), `expected_manifest_hash` and member entries match the
   manifest for that phase, including endorsements once present. Its `allowlist` carries the
   manifest's `hot_allowlist` in order, followed by the escape descriptor.
3. Every check of `MAN-9` that needs no host value passes, and none judges a relation the manifest already binds
   differently.
4. It names no credential.

On `network = "bitcoin"` it MUST NOT carry `[escape_operator]` (`MAN-42`).

**MAN-36** **The start.** A guardian can complete at most one start in its life, and a vault's guardians start
together or not at all. The start has two steps over the setup interface (`WIR-46`). Both carry the **attempt**: 32
bytes the coordinator draws for each time it asks for the PINs.

*Preparing.* The coordinator sends each guardian the check digest of the configuration (`MAN-50`), the attempt,
every member's endorsement, both PINs and the read credential when the configuration asks for one (`MAN-46`).
The guardian MUST refuse a digest that is not that of the last configuration it endorsed, and refuse everything
when it has endorsed none. It MUST then put the endorsements in place, run the endorsed phase of `MAN-41`'s
validator, the checks of `MAN-9`, `MAN-11`, `MAN-14`, `MAN-18`, `MAN-19` and `MAN-38`, reach its chain backend
and check its network (`WTC-3`), check and hash the PINs (`MAN-20`, `MAN-21`), keep the attempt, and answer that
it is ready. Each request to prepare that reaches step 8 of `WIR-46` undoes the earlier preparation before it is
checked, so a guardian that refuses one there is prepared for no attempt. A request that is answered or closed
at an earlier step changes nothing. Every refusal MUST leave the guardian alive, holding its keys and the
configuration it endorsed, with its setup interface open.

*Starting.* Only when every guardian is ready, and the sealed set is written (`MAN-31`), MAY the coordinator
start them. A start carries the attempt alone. The guardian MUST refuse an attempt that is not the one it is
prepared for, and a coordinator whose start is refused with `attempt` has failed (`MAN-24`): another run
prepared that guardian. On the right attempt the guardian answers, closes its setup interface for good
(`MAN-43`) and serves, on the listener it has held since it began. The host is then sealed (`ADR-0005`). A
failure from then on ends the guardian.

*The end.* The coordinator MUST see every guardian serve under its own attempt: an answer of `/healthz` whose
`setup_attempt` is the one of that attempt (`API-19`), on a connection bound to that member's channel key under
the sealed manifest (`WIR-39`), or on a plain connection under the loopback form. It MUST repeat a start whose
answer it did not get until it has the answer or sees that guardian serve so; the second settles the first,
since a guardian that took the start has closed its setup interface. Only when it has seen all of them MAY
`setup` say that the vault is ready. It has 300 seconds for this from the first start that it sent, and 60 to
get a first start to any guardian at all. After either the setup has failed.

A guardian has one attempt in its life, so two runs at once cannot both succeed. Under the loopback form the
value finds a wrong process at the port and not a hostile one, which could repeat an answer it has read; that
form is for one machine and local testing (`MAN-4`).

*After a failure.* The end of either time is a failure, and so is an interruption that the program can handle,
`SIGINT` and `SIGTERM` at least. When a start was sent and the setup failed, `setup` MUST tell the Operator to
stop every guardian (`MAN-24`), and in the same message that this holds only if no other run has said that the
vault is ready. Without that condition a run that lost, or that was stopped before it knew, would have the
Operator stop a vault that works. When a guardian refused a start with `attempt`, or serves under another
attempt, `setup` MUST say first that another run reached that guardian, and then give the same advice with the
same condition, whether it sent a start itself or not. When it sent none and saw no other run, it MUST say that
it started no guardian.

No copy of a configuration starts anything: it holds no key, and a guardian takes one only from the coordinator it is
paired with. After a guardian dies, nothing can bring it back. These are the process-lifetime premises of the no-clone and
no-resurrection claims. No theorem carries these claims.

**MAN-37** The ceremony is **trusted**. The coordinator's "trusted until the wrench" applies to
the operating coordinator during ordinary spends; the ceremony is one-time, witnessed, and
precedes any funds. It is not useful to defend individual ceremony outputs against a hostile
ceremony tool: such a tool would seal a descriptor containing its own key, not forge a display. The guardians' screens
still show what they were given (`MAN-50`). For what a coordinator that is already infected gains, see `SEC-42`.
Before funding a mainnet vault an operator SHOULD nonetheless parse the sealed descriptor with
an implementation-diverse oracle — Bitcoin Core's `getdescriptorinfo`, not a second binary on
the same descriptor library (`OPR-57`, `OPR-81`) — and read the timelock back: a correctness
check against a buggy tool, not an adversarial one.

**MAN-38** One override exists for test harnesses: a weak PIN-digest cost, which changes only `MAN-21`'s
Argon2id parameters. It MUST be given explicitly to the guardian's start, as an argument and never through a
variable that the process inherits, MUST announce itself on the error stream, and a production vault MUST omit
it. A guardian started with it MUST refuse to endorse or prepare a configuration whose `network` is `bitcoin`,
with `MAN-14`'s pilot setting too. It writes no key and no PIN digest anywhere.

## Canonical descriptor rendering

**MAN-39** Descriptor text that enters a vault or manifest hash MUST use this rendering
profile. A parser's customary display format is not protocol authority. Input MAY omit a
checksum; a supplied checksum MUST verify against the supplied body before normalization.
The output MUST contain the normalized body followed by `#` and its eight-character
[BIP380 checksum](https://github.com/bitcoin/bips/blob/master/bip-0380.mediawiki#checksum).
There is no whitespace or final newline in the hashed string.

The public descriptor grammar is `pk`, `pkh`, `wpkh`, `sh`, `wsh`, `tr`, `multi`,
`sortedmulti`, and typed Miniscript in the contexts those descriptors permit. `sh` may contain
`wpkh`, `wsh`, `sortedmulti` or legacy Miniscript; `wsh` may contain `sortedmulti` or Segwit-v0
Miniscript; `tr` contains an internal key and an optional binary brace-delimited tree of
tapscript Miniscripts. Bare descriptors contain legacy Miniscript. The Miniscript fragment
vocabulary is `0`, `1`, `pk_k`, `pk_h`, `after`, `older`, `sha256`, `hash256`, `ripemd160`,
`hash160`, `and_v`, `and_b`, `andor`, `or_b`, `or_c`, `or_d`, `or_i`, `thresh`, `multi`,
`multi_a`, with wrappers `a`, `s`, `c`, `d`, `v`, `j`, `n` and the aliases below. Context and
type validity are required; a library extension outside this grammar is not admitted merely
because that library parses it. Key expressions are public keys (including x-only keys where
the context admits them) or public extended keys with optional origin, path and wildcard,
with BIP389 multipath permitted. Private keys, `addr`, `raw`, `combo` and private library
extensions are outside this profile.

A descriptor nested more than 32 deep is outside this grammar and MUST be refused. The depth is
counted on the rendering defined below: it is the number of expressions on the longest path from the
outermost descriptor expression to a leaf, both ends included. Each descriptor function, each
Miniscript fragment, each wrapper letter and each brace pair of a `tr` tree counts one; a key
expression, an integer and a hash count none. `wpkh(K)` is 1 deep, and
`wsh(and_v(v:pk(A),pk(B)))` is 4 deep through `wsh`, `and_v`, `v` and `pk`. Equivalent input spellings
have the depth of their one rendering: `v:c:pk_k(K)` counts as `v:pk(K)`, which is 2.

Rendering MUST apply these rules to the parsed tree:

- Emit fragment names in lowercase, parentheses and commas without spaces, integer arguments
  in unsigned decimal without leading zeros, and public-key, fingerprint and hash bytes in
  lowercase hex. Preserve a public key's compressed/uncompressed/x-only form and an extended
  key's Base58Check bytes; never derive a key or strip its origin to normalize it.
- Preserve child, key, tap-tree and multipath alternative order. In particular, do not sort
  `multi` or `sortedmulti` expressions while rendering: `sortedmulti` sorts derived keys when
  constructing a script, not the descriptor's textual key expressions.
- Render every numeric hardened path component with an apostrophe (`/0'`), both in origins
  and after extended keys, including components inside a multipath tuple. Accept the equivalent
  `h` spelling on input. Render an unhardened wildcard as `/*`, and a hardened wildcard as
  `/*h`, accepting `/*'` on input. Multipath stays `<a;b>` with its original alternative order.
  These input spellings follow [BIP380 key expressions](https://github.com/bitcoin/bips/blob/master/bip-0380.mediawiki#key-expressions)
  and [BIP389](https://github.com/bitcoin/bips/blob/master/bip-0389.mediawiki#specification).
- Recursively render `c:pk_k(K)` as `pk(K)`, `c:pk_h(K)` as `pkh(K)`, `and_v(X,1)` as
  `t:X`, `or_i(0,X)` as `l:X`, `or_i(X,0)` as `u:X`, and `andor(X,Y,0)` as `and_n(X,Y)`.
  Where both `or_i` children are zero, the `u` rewrite takes precedence. Concatenate consecutive
  wrapper letters in outermost-to-innermost order before one colon; `v:c:pk_k(K)` therefore
  renders as `v:pk(K)`. No other algebraic rewriting, branch reordering or policy compilation
  is part of normalization.

The hot allowlist's sorting and deduplication operate on the complete normalized strings,
including checksums, using ascending UTF-8 byte order. Escape exclusion uses equality of these
normalized strings. Semantically equivalent scripts whose descriptor trees differ beyond the
listed lexical/alias rewrites need not have equal strings or manifest hashes. This profile
reproduces the reference renderer while fixing the bytes independently of its language or
library version. The executable normalization fixtures are `WIR-34`.

**MAN-40** The ceremony MUST validate the directory that will CONTAIN the staging root and `sealed/` before
writing anything, and MUST refuse one that is writable by group or other or that does not belong to the user who
runs the ceremony (its effective user id), because the owner-only modes of `MAN-32` protect entries inside the
published set and not the namespace around it: a local group member with write and execute on the parent can
rename `sealed/` aside after a successful setup and drop in an attacker-authored set, or swap the staging root
mid-ceremony under a successful rename. The parent's owner can do the same, whatever its mode bits say. Creating
the parent with a tight mode closes nothing, since creation succeeds silently when it already exists. `setup`
checks the parent of its new folder, and the folder that will hold the read-credential file (`MAN-46`), for
which `--allow-shared-parent` admits nothing. The same check binds the device directories. On a filesystem that
reports no meaningful mode bits — removable vfat or exfat media in an air-gapped ceremony — the ceremony MUST
print one warning naming the risk and proceed only under an explicit `--allow-shared-parent` flag that it prints
in its output for the Operator's audit record (`OPS-35`). The owner such a filesystem reports decides nothing.
The flag admits nothing on any other filesystem. The ceremony MUST NOT chown, chmod or delete an
operator-created path.

**MAN-49** **The pairing code.** One line of text that a guardian shows when it starts and the Operator pastes
into the coordinator (`WIR-45`). It carries the guardian's endpoints, the public key of its TLS certificate, a
one-time secret of 16 random bytes, and a checksum against a copying mistake. The TLS key shows the coordinator
that it speaks to that guardian. The secret shows the guardian that its caller saw that screen.

Pairing sends the secret and the coordinator auth public key, and gets the public bundle of `MAN-17`. The
guardian MUST compare the secret over every byte. It MUST answer a repeated pairing by the same key, so that a
lost answer costs nothing, and refuse one by another key that has the right secret, naming the reason. The
secret opens nothing afterwards. Whoever reads the code before it is used can take the guardian for a vault of
their own. The Operator's own pairing is then refused, and the Operator starts a new guardian.

The code MUST reach the coordinator unaltered. Its checksum finds mistakes and no attack: anybody can write a
code for a guardian of their own, and a coordinator given that one would pair with it and send it both PINs. The
comparison of `MAN-50` before the PINs finds it, because the Operator's guardian then shows no check code.

The code is not written to a file by either program, and a guardian MUST refuse to start when the output that
would show it is a regular file. A coordinator MUST NOT print it or put it in an error text.

**MAN-50** **The check code.** The **check digest** of a configuration is a tagged hash of its bytes, and the
**check code** is a short text made from it (`WIR-45`). At each endorsement the guardian MUST show on its
screen, in words and units a person can compare: the network; its own node id and endpoints; every member's
endpoints; the user key, the recovery keys and the recovery timelock in days; the escape descriptor and the hot
allowlist; the spending limits; every other sealed value (`MAN-2`), the coordinator auth key among them; the six
timing values `MAN-7` lists as node-local; the PIN attempt budget; the escape operator and `read_auth` where
present; and the address of its own Bitcoin Core. Then it MUST show the check code. The coordinator shows the
same code, and asks for the comparison before the PINs (`MAN-29`).

The code has to be equal everywhere because every guardian gets the same text. A guardian that shows another
code, or none, is not part of this vault as the others know it, and the Operator MUST NOT type a PIN. Whoever
finds this only after typing them MUST take both PINs as known to somebody else, stop every guardian and begin
again with two new ones. The guardian asks for no confirmation. The code is for mistakes and for a coordinator
that changes something it did not plan: a coordinator that prepares for it can make two configurations with one
code at a cost of about 2^40 hashes, since the code has 80 bits. No screen can show that a PIN was changed
(`SEC-42`).

**MAN-41** **One ceremony-phase validator.** One deterministic validator of the sealed public values
MUST run in every phase, so that no phase seals or serves what another refuses.

- The unsigned phase, `setup` before it sends the configuration (`MAN-27`) and each guardian before it endorses
  (`MAN-30`), applies the descriptor, policy, network, identity, endpoint and preimage checks over the values of
  the configuration: `CHN-1` to `CHN-8`, the sealed ranges of `MAN-9`, the integer bound of `WIR-1`, `MAN-4`,
  `MAN-10`, `NCH-6`, `MAN-11`'s node and key checks, `MAN-14`, `MAN-28`, `MAN-39` and `MAN-51`. No endorsement exists yet.
  The part of `MAN-28` that needs the extended keys of `MAN-47` runs in `setup` and wherever
  `wallet-policy.json` is checked (`MAN-48`), and not in a guardian, which has neither.
- The endorsed phases, `setup` before it writes the sealed set (`MAN-31`), offline verification, live-vault
  construction (`OPR-13`) and each guardian's preparation (`MAN-36`), apply the same checks plus every channel
  endorsement (`MAN-6`) and the recomputed manifest hash (`MAN-2`), before any local check.

A guardian's local checks are a separate closed list and do not change the sealed verdict: the
retired keys (`MAN-44`), the attempt budget (`MAN-23`), the timing ranges of `MAN-7`'s six values (`MAN-9`), the
`[escape_operator]` table and `read_auth` where configured (`MAN-42`, `MAN-46`, `MAN-9`),
the checks of its host values (`MAN-8`, `MAN-25`, `MAN-45`), the match of the
signing and channel keys it holds (`MAN-18`, `MAN-19`), the match of the last configuration it endorsed
(`MAN-36`), `MAN-14`'s pilot rule, `MAN-38`'s refusal of a test override, the local items of `MAN-11`, and
chain-backend access (`WTC-3`). A
sealed set that offline verification accepts MUST pass the shared checks at every guardian.

For the checks of node-local values at the coordinator, see `MAN-35`'s configuration check. `wallet-policy.json`
is outside the shared checks, because no node receives it; `MAN-48` names who checks it.

**MAN-42** **`[escape_operator]`.** The optional top-level table of `MAN-7` that provisions the escape-operator
session of `DUR-38`. It carries exactly two things: the **recipient**, the identifier the node binds into every
session and records with every export; and the **link**, which is either loopback on the node's own machine or
one static endpoint together with the TLS identity pinned for it. A guardian MUST refuse a table that lacks one
of the two or carries anything else (`MAN-9`). The third thing a session needs is the **credential**, 32 bytes,
the secret that keys the session's proofs (`WIR-41`). It is a host value (`MAN-25`) and never in the table.

The table takes exactly these keys; an unknown key and a missing one are each refused (`MAN-9`):

| key | value |
|---|---|
| `recipient` | integer from 0 through 2³² − 1, the recipient bound into every proof |
| `endpoint` | `127.0.0.1:<port>`, or one `host:port` of the manifest's routable form (`MAN-4`) |
| `tls_pubkey_hex` | 64 lowercase hex characters: the Ed25519 key of the escape operator's TLS certificate; required with a routable `endpoint` and refused with a loopback one |

The table is node-local. No part of it is in `MAN-2`'s preimage, so adding, replacing or leaving it out changes
neither `manifest_hash` nor `wallet_id`. No artifact carries the credential, and the coordinator never has it. A
guardian MUST refuse, at the endorsement and at the preparation, a configuration with the table when it was
started without a credential, and one without the table when it was started with one. `MAN-36` says "A guardian
can complete at most one start in its life". `OPS-60` governs custody and `DUR-38` governs how the table is used
for an export.

**Not on mainnet.** A node whose `network` is `"bitcoin"` MUST NOT have this table (`MAN-9`), and the
setup MUST refuse to write its public part there (`MAN-35`). The child of `OPR-86` has to be signed
within minutes, so its wallet needs enough escape keys online to spend. `DOM-11` forbids exactly that.
On a test network the table, the session and the commands of `OPR-91` stay as specified (`ADR-0037`).

**MAN-43** **The setup interface.** From its start until it serves, a guardian's listener carries the setup
interface and nothing else: the four requests of `WIR-46`, over TLS 1.3 under `WIR-38`, also when its endpoint is a
loopback one. No other route answers. It has no ceremony folder, no socket on the host and no lock file.

- *Who the guardian hears.* A `pair` request is heard from a caller that has the one-time secret of the pairing
  code and a certificate bound to the coordinator auth key it names (`WIR-45`). The first one fixes that key for
  the life of the process. After that the guardian MUST hear only a caller whose certificate is bound to that
  key, except that a `pair` with the right secret still gets its answer, and changes nothing. `WIR-46`
  has the order of these checks, and what a refused caller gets.
- *Who the coordinator speaks to.* The coordinator MUST complete a handshake only with the TLS key that the pairing
  code names, before it sends a byte.
- *Its bounds.* The connection bounds of `API-26` apply, without a members' share, since no member is known yet.
  The guardian answers one request at a time.
- *Its end.* The guardian MUST close the interface for good when it starts (`MAN-36`). A serving guardian has no setup
  interface, and nothing opens one again.

Somebody who can reach the port can fill the connections during these minutes and so delay a setup. They can do nothing
else without the code's secret.

**MAN-44** **Retired keys.** A configuration that carries a top-level `node_key_salt`,
`node_key_ops`, `node_key_mem_kib`, `pin_normal_hash` or `pin_duress_hash`, or a `[[pin_slots]]`
table, MUST be refused at endorsement, with an error naming the key, before `MAN-7`'s
unknown-key refusal can report it. They are the fields of the derived-key scheme `ADR-0032`
replaced, and a configuration that carries one was written for it.

**MAN-45** **The listening address.** An optional host value (`MAN-25`) names the local address the routable
listener binds in place of its own first endpoint's host (`API-1`), written `<host>:<port>`. The
host MUST be `0.0.0.0`, `[::]` or an IP literal of `MAN-4`'s routable form, never a host name, and
the port MUST equal the first endpoint's; `[::]` takes IPv4 connections too. Whatever it binds, `API-1`
serves only the connections that arrive at one of the node's own pinned endpoints. It is
refused under the loopback form (`MAN-9`).

**MAN-46** **`read_auth`.** The optional key that provisions `API-27`'s read credential. When the configuration
sets it to `true`, the coordinator MUST draw one credential for each guardian, 32 bytes from a cryptographic
random source, send it in that guardian's preparation (`MAN-36`) as 64 lowercase hex characters, and write all
of them into a new owner-only file that the Operator names (`MAN-34`), in the form `OPR-52` reads. The file MUST
lie outside the folder of the public set, which `setup` checks before it pairs any guardian. It MUST write that
file when every guardian is ready and before it starts any. When the setup fails after that, it MUST name the
file for removal. A guardian MUST refuse a preparation that carries one without `read_auth = true` or the
reverse. `WIR-40` fixes how a request carries it. Without it only the coordinator's certificate reads a node.
The key is refused under the loopback form, where the read routes stay unauthenticated (`API-1`), and the
guardian MUST refuse a credential whose bytes equal the x coordinate of the coordinator auth key, equal the
escape-operator credential of `MAN-42`, or are a secret whose public key is the coordinator auth key (`MAN-9`).
`API-27` says the credential "MUST NOT be the coordinator auth key, a PIN, a PIN digest or any value that
authorizes a request"; a PIN cannot equal its 64-character text, since `MAN-20` has a PIN of 1 to 63 bytes, and
a PIN digest never leaves the guardian's memory (`MAN-21`).

## Hardware signers

**MAN-47** **The hardware-signer option.** A new vault MAY be sealed with a wallet policy file
(`MAN-48`), so that devices that implement
[BIP-388](https://github.com/bitcoin/bips/blob/master/bip-0388.mediawiki) wallet policies can register
the vault and sign for it. The ceremony input asks for it with `wallet_policy` set to `true`
(`WIR-14`), and a program MUST NOT infer it from any other member. The descriptor keeps its definite
keys (`CHN-3`), and neither `MAN-2`'s nor `MAN-6`'s preimage carries anything of the option: the same
definite keys give the same script and the same `wallet_id` with it and without it.

With the option, each of the vault's `n + 4` descriptor keys is the `/0/0` child of an extended public
key: BIP-32's public parent key to public child key function, applied twice with child number 0.

- **The user key and the recovery keys.** `user_xpub` stands in place of `user_pubkey`, and
  `recovery_xpubs`, three in the order of the descriptor's recovery keys, in place of
  `recovery_pubkeys`. Each is one text `[<fingerprint>/<path>]<extended public key>` with nothing after
  it, and its `/0/0` child is the definite key.
- **The guardians.** Nothing in the input changes. The guardian's public bundle carries `parent_pubkey`
  (`MAN-17`), and the guardian's extended public key is made from it and never supplied: the version bytes of
  the network, depth 0, parent fingerprint `00000000`, child number 0, `MAN-16`'s guardian chain code and the
  parent public key. Its `/0/0` child MUST equal the bundle's `signing_pubkey`, with the option or without. Its
  origin is `[<fingerprint>/0]`, the fingerprint being the first four bytes of RIPEMD-160 over SHA-256 of the
  parent public key, in lowercase hex. The `/0` is a label, there because some devices refuse a key without an
  origin or an origin without a path; nothing is derived from it.

The option is all or nothing. With it, a missing one of these members, or a `user_pubkey` or
`recovery_pubkeys` beside them, MUST be refused. Without it, `wallet_policy` being absent or `false`,
any of the added members MUST be refused, and the option changes nothing in the input, the sealed set,
the script or `wallet_id`. An implementation MAY leave the option out;
it then refuses all these members as ones its schema does not list. `MAN-16` and `MAN-17` still bind
its guardians.

A `user_xpub` or `recovery_xpubs` text is admitted only when all of these hold:

1. The key is a Base58Check extended public key whose version is `0x0488b21e` (`xpub`) on `bitcoin` and
   `0x043587cf` (`tpub`) on `signet` and `regtest`, as `POL-8` has it. A private extended key and every
   other version are refused.
2. The origin has a fingerprint and at least one path component. The key's depth equals the number of
   components, and its child number is the last of them.
3. The last component is hardened.
4. BIP-32 declares both children valid. An account that fails this is replaced by another.

`MAN-39` fixes the rendering of the origin and of the key. Rule 3 bounds a leak: the fact `MAN-17`
quotes holds for these keys too, so a leaked `/0/0` private key gives its account's private key, but
not the keys above a hardened step.

The user key and each recovery key MUST be made on a device of their own, and an account given here MUST
be used for nothing else, neither another vault nor another wallet. `MAN-28` refuses what it can detect
of both.

The option is taken at the ceremony or not at all. A sealed set is never added to, and a vault whose
guardians drew their signing keys directly could not be converted in any case: nobody can find an
extended key with a given `/0/0` child. A vault sealed without the option gets hardware signers by
rotating to a new one (`OPS-30`), and nothing here obliges it to.

**MAN-48** **`wallet-policy.json`.** The wallet policy file is the vault in BIP-388's terms: a
**descriptor template** and the **keys** that fill it. It is public. It is one JSON object of exactly two
members, and its bytes are canonical: ASCII, the members in this order, no whitespace, no escape
sequence and no final newline.

```
{"descriptor_template":"<template>","keys":["<key 0>","<key 1>",…,"<key n+3>"]}
```

For a vault of threshold `t`, `n` nodes and recovery timelock `N`, both rendered as in the descriptor,
the template is

```
wsh(or_i(and_v(v:pk(@0/**),multi(t,@1/**,…,@n/**)),and_v(v:older(N),multi(2,@{n+1}/**,@{n+2}/**,@{n+3}/**))))
```

with every index in decimal and nothing left out. `keys` holds each key's origin and extended public key
as `MAN-47` admits or makes it, in the order of the sealed descriptor: the user key, the guardians in
canonical node order (`CHN-7`), the recovery keys. `/**` is BIP-388's shorthand for `/<0;1>/*`, so the
vault is index 0 of the first branch. BIP-388 gives every policy a second branch and further indexes; for
what follows from them see `SEC-55`. A name a device asks for, and any token it returns at registration,
are not
part of the file.

**The check.** A wallet policy file passes only when all of these hold, against the sealed descriptor:

1. It is within `MAN-33`'s limit, is JSON under `WIR-1`, and has exactly the two members.
2. `keys` has `n + 4` items. The user's and the recovery keys' are admitted by `MAN-47`, in `MAN-39`'s
   rendering. Each guardian's is byte for byte the text `MAN-47` makes from the public key inside it.
3. The `/0/0` child of each item is the descriptor's key at the same position.
4. The file's bytes are the canonical form of the descriptor's own `t`, `n` and `N` with these keys.

Any difference is a refusal. `setup` MUST run this check before it sends the configuration and again on the file it
seals; offline verification and `backup verify` (`OPR-92`) MUST run it
with `MAN-28`'s comparisons for the option; and a command that reads the file for its keys MUST run it
first (`OPR-94`). No other command reads what is in it.

Offline verification also reads `backup-index.json`, whether or not the file is there, and MUST refuse a
set that has only one of the two: the file, or its entry in the index. Of the rest of the
index it judges only that it is JSON whose `files` maps names to strings: `MAN-33`'s closed form, the
hashes and the generation are for `backup verify` (`OPR-92`). A folder without an index names no file.

**What binds it.** No endorsement covers the extended keys, and none is needed: rule 3 lets anyone check
each against the descriptor that `wallet_id` binds, and a second extended key with the same `/0/0` child
could be found only by breaking HMAC-SHA512 or the curve. Bound by nothing are the origins of the user
key and the recovery keys and the parent fingerprint inside those keys; rule 2 holds depth and child
number to the origin's path, not to the truth. A false value there changes no address and moves no coin.
It stops a device from finding its own key, which registration shows before the first deposit
(`OPR-57`). No theorem carries `MAN-47` or this requirement.
