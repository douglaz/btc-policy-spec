# 08 — Wire contract

Everything here is normative and byte-exact. Where a shape disagrees with prose elsewhere, this
document wins and the disagreement is a defect to record. The vectors at the end are executed
by `tools/check_vectors.py` on every push: each block's digest is recomputed from its published
preimage, so an encoder in any language that reproduces these blocks interoperates with the
reference, and one that does not is a different protocol.

## JSON conventions

**WIR-1** Every nonempty HTTP body is JSON; empty routing-error responses follow `API-2`. The
profile is I-JSON with bounded numbers: a JSON body MUST be valid UTF-8, every JSON number MUST be
an integer within ±(2⁵³ − 1) with no exponent or fraction — satoshi amounts, unix timestamps,
counts, versions, node ids — except that a request's `expiry` (`WIR-7`) and an envelope's
`timestamp` (`NCH-11`) admit any `u64`. A reader MUST validate numbers before any conversion that
would round them, and refuse one spelled `-0`. Unix timestamps are integer seconds. There are no floats anywhere on the wire.

The UTF-8 and number rules above also bind the setup's input (`WIR-14`) and every JSON artifact of the sealed
set. Neither `u64` exception applies to an artifact. An
artifact reader MUST refuse repeated object member names at any depth. The same integer bound applies to every
sealed integer in all phases of `MAN-41`, including values read from the configuration's TOML. The cold
path retains the older artifact readers of `OPR-12` and `OPR-74`.

A JSON example in this set fixes decoded member names, types and values. For `/healthz`,
`API-19` states "The JSON bodies here and in `WIR-9` are decoder fixtures with fixed decoded
values; live values follow the field definitions below." Its insignificant
whitespace is NOT normative, and no requirement may depend on a RESPONSE's raw bytes: a receiver
classifies on the HTTP status and the decoded members (`NCH-17`, `API-16`). Object-member order is
likewise not normative on a response; on a request it follows `API-10`, which states "Field order
on the wire is as listed; a receiver MUST accept any order" — a sender's convention that no
receiver may rely on. Explicit fixed string values stay exact. This freedom is scoped to
serialisation and takes nothing from the PIN-uniform response-byte requirements within one
implementation (`DUR-1`, `API-20`, `API-21`), which compare one node against itself. The one
place JSON bytes are load-bearing is the channel: an envelope and its payload MUST have the canonical
bytes and exact lengths of `NCH-43`, over the request form of `WIR-7`.

**WIR-2** Identifiers are strings of lowercase hex: `wallet_id`, `manifest_hash`,
`commitment_id`, `user_sig_hash` and `txid` are 64 characters (32 bytes); `signing_pubkey`,
`channel_pubkey` and `coordinator_auth_pubkey` are 66 characters (a 33-byte compressed point,
first byte `02` or `03`); a channel `nonce` is 32 characters (16 bytes); a coordinator `nonce`
is 1–64 BYTES of any encoding. A `txid` on the wire is in DISPLAY order (reversed from internal
byte order); inside a commitment preimage it is internal order (`CHN-25`). A coordinator nonce's
1–64-byte bound is over the UTF-8 bytes of the JSON string, which are also the bytes `WIR-21`
writes as `var(nonce)`; "any encoding" means the coordinator chooses what those bytes spell, not
that they are decoded before measuring. A nonce over 64 bytes fails decode (`API-5`); an empty
one is `SPN-5` gate 5's. A channel `nonce` is the opposite: it is 32 hex
characters on the wire and its preimage carries the 16 DECODED bytes (`NCH-11`, `WIR-29`).

**WIR-3** Every JSON example in this set is a test input, not an illustration: it parses under
`WIR-1` with real-shaped values, and a `...` placeholder inside an object is prohibited. An
implementation SHOULD load these fixtures directly into its decoder tests.

**WIR-4** A node MUST refuse a request body carrying an unknown or duplicate member (`API-5`), and
MUST NOT emit members beyond those specified; a client MUST ignore unknown members in a response.
The channel envelope is closed the same way: every member of `NCH-11` is required and none may be
added, because the signature covers the fields positionally and an unsigned extra member is a
smuggling channel. Fault-list entries are also closed for diagnostic usability under `API-25`:
"Entries MUST contain no other fields: no `check` and no free text." An extra entry field discards
the diagnostic member under `API-16`, without invalidating the outer refusal.

**WIR-5** A PSBT on the wire is its BIP174 binary serialisation encoded as standard padded base64,
as one JSON string. The encoding is canonical: no whitespace, no JSON escapes and zero unused bits, and every
length, count and field type of the serialisation is a CompactSize in its shortest form, in a field that the node does
not use too. What is inside the value of such a field is not read.
A node MUST refuse any other spelling. In every signed preimage a PSBT is bound as its exact base64
ASCII, un-decoded, so both sides commit to the identical string without a re-serialisation round
trip.

**WIR-6** A signature on the wire — `coord_sig`, `channel_sig`, `channel_endorsement`,
`partial_sig` — is strict-DER secp256k1 ECDSA as lowercase hex, at most 144 characters. A
receiver MUST decode hex then DER and MUST refuse anything else. On `/sign` a `coord_sig` longer
than 144 characters fails decode with HTTP 400, before the nonce (`API-5`); one within the bound
that is not hex, not DER or does not verify is `COORD_AUTH_INVALID` / `coord_sig` (`SPN-7`).
All protocol ECDSA signers MUST emit low-S signatures, where `1 ≤ S ≤ floor(q / 2)` and `q`
is the secp256k1 group order. Receivers MUST reject high-S signatures, without normalizing
them into accepted signatures before verification, replay matching or signature hashing.
This acceptance profile also applies to the DER portion of PSBT user and federation signatures.
High-S uses the existing invalid-signature outcome for its boundary: `COORD_AUTH_INVALID` /
`coord_sig`, `BAD_CHANNEL_SIG`, `BAD_PARTIAL_SIG`, `USER_SIG_INVALID`, or fatal endorsement
validation failure. The distinction between verification and normalization is also documented
by the [libsecp256k1 signature API](https://github.com/bitcoin-core/secp256k1/blob/master/include/secp256k1.h).

## Request and response fixtures

**WIR-7** The tagged request body of `API-9`, for each kind. The PSBT strings below are
complete BIP174 v0 containers with an unsigned transaction and empty input/output maps.
They exercise structural decoding; they carry no user signatures or prevout evidence and therefore
are not policy-accepted requests. Nothing is elided.

```json
{"spend": {"spend": "cHNidP8BAFICAAAAAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAAAAAAD/////AQDh9QUAAAAAFgAUAgICAgICAgICAgICAgICAgICAgIAAAAAAAAA", "escape": "cHNidP8BAFICAAAAAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAAAAAAD/////AQDh9QUAAAAAFgAUAwMDAwMDAwMDAwMDAwMDAwMDAwMAAAAAAAAA", "pin": "246802", "nonce": "9f1c2b3a4d5e6f708192a3b4c5d6e7f80112233445566778899aabbccddeeff0", "expiry": 1757460000, "policy_version": 1, "coord_sig": "3045022100b7f9e3d1c2a4f6e8d0b2a4c6e8f0a2c4e6f8a0b2c4d6e8f0a2b4c6d8e0f2a4c602203c1e5f7a9b0d2e4f6a8c0e2f4b6d8a0c2e4f6a8b0d2e4f6a8c0e2f4a6b8d0e2f"}}
```

```json
{"refresh": {"refresh": "cHNidP8BAF4CAAAAAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAAAAAAD/////AQDh9QUAAAAAIgAgpPH8j3LzZDPkhIYtdI4WyzC+FZwGNYU3IacLIn5Cc1EAAAAAAAAA", "nonce": "1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d5e6f708192a3b4c5d6e7f809", "expiry": 1757460000, "policy_version": 1, "coord_sig": "304402207d3e5f1a9c0b2d4e6f8a0c2e4f6b8d0a2c4e6f8a0b2d4e6f8a0c2e4f6a8b0d2e02204f6a8c0e2f4b6d8a0c2e4f6a8b0d2e4f6a8c0e2f4a6b8d0e2f4a6c8e0f2a4b6d"}}
```

The **canonical form** of a request is compact JSON: no insignificant whitespace, the outer tag
`spend` or `refresh`, and every member present in this order.

| kind | member order |
|---|---|
| Spend | `spend`, `escape`, `pin`, `nonce`, `expiry`, `policy_version`, `coord_sig` |
| Refresh | `refresh`, `nonce`, `expiry`, `policy_version`, `coord_sig` |

A member `API-10` or `API-11` lets a body omit is written with the value its absence reads as. PSBTs
follow `WIR-5`, hex is lowercase, and integers are shortest unsigned decimal, `expiry` a `u64` and
`policy_version` a `u32`. A string is UTF-8: `"` and `\` are escaped with a backslash, `U+0000` to
`U+001F` are written as lowercase `\u00xx`, and every other scalar is its raw bytes.

A direct `/sign` body MAY use any member order and insignificant whitespace. The node computes the
canonical form from the decoded values for authentication (`WIR-21`) and for the fit of `NCH-43`; the
received order and whitespace carry no authority. A request payload on `/channel` MUST be the
canonical form itself, padded (`NCH-43`).

**WIR-8** The two response bodies of `API-12`:

```json
{"accepted": {"commitment_id": "c6b4a2e0f8d6c4b2a0e8f6d4c2b0a8e6f4d2c0b8a6e4f2d0c8b6a4e2f0d8c6b4", "first_seen": 1757456400, "remaining_secs": 86400}}
```

```json
{"refusal": {"code": "HOT_VELOCITY_EXCEEDED", "check": "hot_budget_velocity", "detail": "hot charge 40000000 sat would put this node's 172800-second rolling hot charge at 120000000 sat, past the Hot budget of 100000000 sat"}}
```

The diagnostic member is owned by `API-25`: "An eligible refusal MUST carry `faults`; every
other refusal MUST omit it." A complete synthetic refusal with that member:

```json
{"refusal":{"code":"CHANGE_NOT_DERIVABLE","check":"verified_change","detail":"output 1 does not derive from the vault descriptor","faults":{"tx":"spend","entries":[{"output":1,"code":"CHANGE_NOT_DERIVABLE"},{"output":3,"code":"DEST_NOT_ALLOWED"}],"truncated":false}}}
```

**WIR-9** The generic error-body shape (`API-3`), followed by the `/events`, `/healthz` and
`/pending` bodies. Routing-error responses are owned by `API-2`; tagged channel replies by `NCH-17`.

```json
{"error": "request body is too large"}
```

```json
{"alerts": [{"kind": "UNRECOGNIZED_SPEND", "spend_txid": "7a1e5c3d9b8f6e4d2c0a1b3d5f7e9c8b6a4d2e0f1c3b5a7d9e8f6c4b2a0d1e3f", "outpoint": "925d90816847313b28865b47847603635729eef69e36b654526385a69d36aa7f:1", "script": "0020a3f1c9e7b5d3f1a9c7e5b3d1f9a7c5e3b1d9f7a5c3e1b9d7f5a3c1e9b7d5f3a1"}, {"kind": "CHANNEL_FRESHNESS_REJECT", "peer_node_id": 3, "reject_count": 12, "skew_secs": -412}], "cursor": 17}
```

```json
{"serving": true, "locked_down": true, "last_deadline_tick": 1757456400, "setup_attempt": "ea0092a24c0a9e9940082122aa2bd91b1b46d683838fbaea3d8c230b5c56a34b", "vault_wallet_serving": true, "vault_chain_sync": {"state": "ready", "percent": null, "automatic_escape_chain_ready": true}, "history_used": 0}
```

```json
{"pending": ["1e2f3a4b5c6d7e8f9a0b1c2d3e4f5a6b7c8d9e0f1a2b3c4d5e6f7a8b9c0d1e2f", "c6b4a2e0f8d6c4b2a0e8f6d4c2b0a8e6f4d2c0b8a6e4f2d0c8b6a4e2f0d8c6b4"]}
```

**WIR-10** Independent structural fixtures for the channel envelope (`NCH-11`) and partial
payload (`NCH-23`). The envelope reuses the hash-vector fields of `WIR-29`; its `payload_b64`
decodes to the ASCII text `partial`, not the JSON object below. It is not a valid end-to-end
channel request: the decoded payload fails the partial JSON decoder. The signature is also a
shape placeholder. The separate partial object fixes its decoder's field names and types.

```json
{"msg_type": "partial", "protocol_version": 5, "wallet_id": "2222222222222222222222222222222222222222222222222222222222222222", "manifest_hash": "3333333333333333333333333333333333333333333333333333333333333333", "sender_node_id": 1, "recipient_node_id": 2, "payload_b64": "cGFydGlhbA==", "nonce": "44444444444444444444444444444444", "timestamp": 1752000000, "channel_sig": "3044022012a4b6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a20220a6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a2b4c6d8"}
```

```json
{"commitment_id": "c6b4a2e0f8d6c4b2a0e8f6d4c2b0a8e6f4d2c0b8a6e4f2d0c8b6a4e2f0d8c6b4", "wallet_id": "2222222222222222222222222222222222222222222222222222222222222222", "txid": "7a1e5c3d9b8f6e4d2c0a1b3d5f7e9c8b6a4d2e0f1c3b5a7d9e8f6c4b2a0d1e3f", "input": 0, "signer_node_id": 1, "sighash_type": 1, "spend_purpose": "spend", "user_sig_hash": "23a1d6d547854d3b3729083060a4f454fd21ab87a3b1784ffd541bd076cba457", "partial_sig": "3044022012a4b6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a20220a6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a2b4c6d8"}
```

**WIR-11** The four channel replies of `NCH-17`, as decoded JSON values. Their member names and
values are exact; their insignificant whitespace is not. `NCH-17` requires a client to classify on
the HTTP status and the decoded `status` member, never on the response bytes.

```json
{"status": "ACCEPTED"}
```

```json
{"status": "REJECTED", "reason": "STALE_TIMESTAMP"}
```

```json
{"status": "UNKNOWN_CANDIDATE"}
```

```json
{"status": "RATE_LIMITED", "retry_after_secs": 30}
```

## Ceremony artifact fixtures

**WIR-12** `manifest.json` (`MAN-5`), for the two-node membership of `WIR-27`'s vector:

```json
{"wallet_id": "2222222222222222222222222222222222222222222222222222222222222222", "vault_descriptor": "wsh(or_i(and_v(v:pk(031913e5eeec873b214dd4ee297115d67591d044e081c202f513db049810188b9c),multi(2,02531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337,031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f,03b8039cfb1e7998e2bcc12b50abffbbadffe815486af0b82c118d0f62e35863ed)),and_v(v:older(4224679),multi(2,03c6e0d5cd979a9e0fbb4220e7bcdee8e2607ee1641efc519e02ecf126530f6303,028a25b84d7e5b30f466f44063bea9f590f52cca8299cced623db5a2573748d81e,03ed2bed77edb656ac3860859b2378dd5eba700309ad9b4c6d1fca4515f8b91301))))#6rzn6n8d", "manifest_hash": "2b08029ab38efa8839c7302a727861d742fd513950250def274f18a7dbe22feb", "coordinator_auth_pubkey": "038a3ba5c99568d26602f4cf8038371da3c86057a96eb1b6a8de1b4f1be723c236", "protocol_version": 5, "t": 2, "n": 3, "recovery_timelock": 4224679, "policy_version": 1, "max_msg_bytes": 1048576, "hot_max_per_tx": 286331153, "hot_max_per_window": 572662306, "hot_window_secs": 858993459, "hot_allowlist": ["wpkh(hot)"], "escape_descriptor": "wpkh(escape)", "max_derivation_index": 5, "escape_feerate_floor": 1, "escape_coverage_pct": 95, "network": "bitcoin", "refresh_min_interval_secs": 2592000, "refresh_max_feerate": 100, "nodes": [{"node_id": 0, "signing_pubkey": "031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f", "channel_pubkey": "024d4b6cd1361032ca9bd2aeb9d900aa4d45d9ead80ac9423374c451a7254d0766", "transport_endpoints": ["127.0.0.1:9000"], "channel_endorsement": "3044022012a4b6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a20220a6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a2b4c6d8"}, {"node_id": 1, "signing_pubkey": "02531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337", "channel_pubkey": "03462779ad4aad39514614751a71085f2f10e1c7a593e4e030efb5b8721ce55b0b", "transport_endpoints": ["127.0.0.1:9001"], "channel_endorsement": "3044022012a4b6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a20220a6c8e0f2a4b6c8d0e2f4a6b8c0d2e4f6a8b0c2d4e6f8a0b2c4d6e8f0a2b4c6d8"}]}
```

**This fixture fixes field names and types; it is not a loadable manifest.** Precisely what does
and does not hold, so an implementer's decoder tests assert the right things:

- every key in `vault_descriptor` is a distinct on-curve compressed point, its Normal-branch keys
  are in `CHN-7` canonical order, and its BIP380 checksum verifies (`MAN-39`), so the string
  parses and `CHN-8` admits it;
- `wallet_id` is the placeholder `0x22 × 32` shared with `WIR-27`, **not** the SHA-256 of this
  descriptor, so `CHN-6` does not hold over this file;
- `nodes` carries the two-member membership of `WIR-27`'s encoder vector, which is why
  `manifest_hash` reproduces from these fields; it is neither `n` nor a legal federation shape
  (`CHN-2` requires `n = 2t − 1`), and its `node_id` assignment is `WIR-27`'s two-member one, not
  a position in canonical order over this descriptor's three node keys;
- `channel_endorsement` values are shape-valid DER placeholders, not signatures over `MAN-6`.

A node handed this file would be refused at `MAN-11`. The end-to-end artifact whose descriptor,
checksum, `wallet_id`, canonical node order and manifest digest all reproduce together is the
`descriptor_manifest` object of `WIR-34`, which the gate executes. `hot_allowlist` is the
allowlist minus the escape descriptor and its members are canonicalised strings (`MAN-2`).

**WIR-13** A guardian's public bundle (`MAN-17`), its answer to the pairing (`WIR-46`). `MAN-17` owns it. This
one is the bundle of `WIR-33`'s guardian.

```json
{"parent_pubkey": "0324ad215a4f29dc89510cb2c3a161802fbb37ea1d0bd656dae6facb0dce6e01da", "signing_pubkey": "03f08b56dc360334574144ab2d439e34e02e4674f226ac27667710b59afa16eea5", "channel_pubkey": "026873ca82f10c22807fbb08ffa06234cff3223d40653c1f83b2ebc9c6d3782c5d"}
```

**WIR-14** The setup's input of `MAN-27`, as one JSON text. Every value is public except the pairing codes,
which are secret until their guardians are paired. Each item of `guardians` is one guardian's pairing code
(`WIR-45`), and the guardian's keys come from its answer. `escape_operator` carries only the public part of
`MAN-42`'s table. The optional boolean `read_auth` sets `MAN-46`'s key when true. False or omission leaves the
key out. In `policy`, `hold_secs` and `duress_delay_secs` are each optional, and the setup takes the standard
wait of `MAN-27` for one that is left out. `combine_slack_secs`, `epsilon_secs` and `delivery_horizon_secs` are
optional as `WIR-15` has it, and every other member of `policy` is required, `max_msg_bytes` too: the default of
`MAN-8` is what a program offers that asks for the values. The optional `pin_attempt_budget` carries `MAN-23`'s
four keys, each optional, and the setup writes `MAN-23`'s default for any key it omits. A member this schema
does not list is refused at every depth.

The optional boolean `wallet_policy` asks for the option of `MAN-47` when true, and changes these
members of the input below and no other: `user_xpub`, a string, replaces `user_pubkey`, and
`recovery_xpubs`, an array of three strings, replaces `recovery_pubkeys`. `MAN-47` fixes their values, and `WIR-44`
publishes two sets.

The address of a guardian's Bitcoin Core, which is a host value (`MAN-25`) and not in this input, is one
canonical socket address, `<IPv4>:<port>` or `[<IPv6>]:<port>`, and the guardian MUST refuse any other text.
Write IPv4 in dotted decimal and IPv6 according to RFC 5952 §4, except that an IPv4-mapped IPv6 address uses
`::ffff:` followed by its dotted quad. Zone identifiers and host names are outside this form. Write IPv4 octets
and the port in decimal without leading zeros. The port ranges from 1 to 65 535. The text MUST equal its
canonical rendering byte for byte. See `WTC-3` for the separate reachability check.

```json
{
  "network": "signet",
  "user_pubkey": "03fc5e2fff5b575098ed1cceaced54879c37e1c34e9b32ac8fe47dbba044c1d255",
  "recovery_pubkeys": [
    "039fc64f0580c29f0d71d350d1cb845b1478af03184d14b35c14f8e1c125e17b14",
    "02ad8a0509ed7b295d649a607650bff9791e45c8a9be0d2848f648dac2ff844003",
    "02c54ca1b4cefe53acff165b3885cf0fdca6874d82cd99a3e0622c56d7b2cac377"
  ],
  "recovery_timelock": 4224679,
  "coordinator_auth_pubkey": "036039ccc1a8f9196c5d43d8459d6a51cdaf0a2b9ddf0e8654d4f47241d47c9f1a",
  "escape_descriptor": "wsh(sortedmulti(2,[e8b5f0dc]tpubD6NzVbkrYhZ4XJYvY7znb2ZM7E5sLwXakaaFuk978bpKv1mvo9CNy8Bbe4tuZZ7GY3pe1kYzaqm3U8yZG6r4Fo8VSWzdKHZHdapvakz6nka/*,[02e62151]tpubD6NzVbkrYhZ4WX2qCbbbsgAGXBpEUERfD7MchX3d5cRfaMkhAP9iLUpUjmd3tGypNgMAz47Zuxs2cpSere9yGCNFBwKWvwBfPyjRdQp6X2y/*,[2bd696e5]tpubD6NzVbkrYhZ4XMnY1ZSrrq16wjStWngtVQ1nbqv6nc2TmahuUts5n18tCwrJyGf8m8F6syY6ypWbAJwgbNLeS9KiN9G2YGhd1sCYtqHszd7/*))",
  "hot_allowlist": [
    "wpkh([1a2b3c4d]tpubD8THQQqNN2prHGuUY7SvJNtYhe4tpvS4ugBTMhnatHWJxod8MVTnPqnAX7xvFZdzKUkzxXLxVbNqgTj2TnmL8uiXi7DBnt8FNqtxzeYmeaR/*)"
  ],
  "policy": {
    "max_derivation_index": 1000,
    "hold_secs": 86400,
    "duress_delay_secs": 43200,
    "epsilon_secs": 60,
    "combine_slack_secs": 3600,
    "delivery_horizon_secs": 60,
    "max_commitment_age_secs": 172800,
    "policy_version": 1,
    "escape_feerate_floor": 20,
    "escape_coverage_pct": 95,
    "hot_max_per_tx": 50000000,
    "hot_max_per_window": 100000000,
    "hot_window_secs": 172800,
    "max_msg_bytes": 1048576,
    "refresh_min_interval_secs": 2592000,
    "refresh_max_feerate": 100
  },
  "pin_attempt_budget": {
    "max_attempts": 5,
    "window_secs": 3600,
    "backoff_schedule": [0],
    "lockout_secs": 900
  },
  "guardians": [
    "btcpolicy1/guardian-0.example:9000/f086d4edcc80697eb2bebb5c3c46bb2053ac000290dec1ad77a530a684401d33/05fe258a16cc6212661294b36dc3f7d6/a29b5913",
    "btcpolicy1/guardian-1.example:9000/b9ce063c13856b5917ff7323d17c1a1c09b501dbe05c6085b002cd94e7451a31/b7b73d3417ca27835067f7624aa15db1/aefc201a",
    "btcpolicy1/guardian-2.example:9000/b823ea046deedb44eea55f6fefa22e4043176bdfd3394505acc6f29c6e232a38/12618e511adb4f1cc45a411bd388d31c/afdc0131",
    "btcpolicy1/guardian-3.example:9000/d34d5cccf78354dcee13baf5b701d87d59df4db9a25672087bc671444948651d/79e19c9a566ffb9767e889cbe2426b8c/df68749f",
    "btcpolicy1/guardian-4.example:9000/6a6774302798b7cd628d95dbd21c3cba6b1e78cf358e57ea831e975836e98796/f2ed198abba0a415640ab8f110ffb9f7/94cd3ec2"
  ],
  "escape_operator": {
    "endpoint": "escape-wallet.example:9100",
    "recipient": 7,
    "tls_pubkey_hex": "86c329d533c54843354039bb4806ed65d9ba29b4378b2601758e34ea61c634f9"
  },
  "read_auth": true
}
```

**WIR-15** **Canonical configuration.** A configuration (`MAN-35`) has exactly one text for the
values it carries. The block below is the whole text that `setup` sends for `WIR-14`'s input and the bundles of
`WIR-47`, and it fixes that text:

- UTF-8 without a byte-order mark, LF line endings, one final LF, and the comment line shown as
  the only comment;
- the keys and tables shown, each once and in this order, with one empty line before each table
  header and no other empty line; `[[channel.nodes]]` repeats once per member, in node order;
- `key = value` with one space on each side of the `=`; an integer in unsigned decimal without
  leading zeros; a boolean as `true`; a string between double quotes; an array on one line, its elements separated by a
  comma and one space.

These are left out, and nothing moves, when the input omits them: `combine_slack_secs`,
`epsilon_secs`, `delivery_horizon_secs`, `read_auth`,
`[escape_operator]` and that table's `tls_pubkey_hex`. No value a configuration admits needs a TOML
escape, and a text that uses one is not canonical. In the configuration a guardian endorses every
`channel_endorsement` is the empty string; the sealed `configuration.toml` differs in those values only.
`tools/check_vectors.py` rebuilds the block from that input and those bundles and compares every byte.

```toml
# btc-policy vault configuration. It holds no secret.
protocol_version = 5
network = "signet"
policy_version = 1
descriptor = "wsh(or_i(and_v(v:pk(03fc5e2fff5b575098ed1cceaced54879c37e1c34e9b32ac8fe47dbba044c1d255),multi(3,023c7dbf77631cf250ed5fae3113a5ee3a79e95507d736a3ccb1c2194d2ec75830,02cb1ba3ff4915265d2ed6b27f332e75a172b92255e7bd46ccd8c80787640b9080,02ce998299cb69f66f255d0c3dcb3e16b3404cc7c5a3d9b551b5bf0c9ba981e2c2,02e80b7ac9ea5010f077850165a3feefc519d6655523cef85a99807dfba4d21841,030f869f944861cb3cc98c849f08874409fed142e559cfb14ac9fec14495877984)),and_v(v:older(4224679),multi(2,039fc64f0580c29f0d71d350d1cb845b1478af03184d14b35c14f8e1c125e17b14,02ad8a0509ed7b295d649a607650bff9791e45c8a9be0d2848f648dac2ff844003,02c54ca1b4cefe53acff165b3885cf0fdca6874d82cd99a3e0622c56d7b2cac377))))#78wylxyj"
escape_descriptor = "wsh(sortedmulti(2,[e8b5f0dc]tpubD6NzVbkrYhZ4XJYvY7znb2ZM7E5sLwXakaaFuk978bpKv1mvo9CNy8Bbe4tuZZ7GY3pe1kYzaqm3U8yZG6r4Fo8VSWzdKHZHdapvakz6nka/*,[02e62151]tpubD6NzVbkrYhZ4WX2qCbbbsgAGXBpEUERfD7MchX3d5cRfaMkhAP9iLUpUjmd3tGypNgMAz47Zuxs2cpSere9yGCNFBwKWvwBfPyjRdQp6X2y/*,[2bd696e5]tpubD6NzVbkrYhZ4XMnY1ZSrrq16wjStWngtVQ1nbqv6nc2TmahuUts5n18tCwrJyGf8m8F6syY6ypWbAJwgbNLeS9KiN9G2YGhd1sCYtqHszd7/*))#jhatdms6"
allowlist = ["wpkh([1a2b3c4d]tpubD8THQQqNN2prHGuUY7SvJNtYhe4tpvS4ugBTMhnatHWJxod8MVTnPqnAX7xvFZdzKUkzxXLxVbNqgTj2TnmL8uiXi7DBnt8FNqtxzeYmeaR/*)#40h8d79h", "wsh(sortedmulti(2,[e8b5f0dc]tpubD6NzVbkrYhZ4XJYvY7znb2ZM7E5sLwXakaaFuk978bpKv1mvo9CNy8Bbe4tuZZ7GY3pe1kYzaqm3U8yZG6r4Fo8VSWzdKHZHdapvakz6nka/*,[02e62151]tpubD6NzVbkrYhZ4WX2qCbbbsgAGXBpEUERfD7MchX3d5cRfaMkhAP9iLUpUjmd3tGypNgMAz47Zuxs2cpSere9yGCNFBwKWvwBfPyjRdQp6X2y/*,[2bd696e5]tpubD6NzVbkrYhZ4XMnY1ZSrrq16wjStWngtVQ1nbqv6nc2TmahuUts5n18tCwrJyGf8m8F6syY6ypWbAJwgbNLeS9KiN9G2YGhd1sCYtqHszd7/*))#jhatdms6"]
coordinator_auth_pubkey = "036039ccc1a8f9196c5d43d8459d6a51cdaf0a2b9ddf0e8654d4f47241d47c9f1a"
max_derivation_index = 1000
hot_max_per_tx = 50000000
hot_max_per_window = 100000000
hot_window_secs = 172800
refresh_min_interval_secs = 2592000
refresh_max_feerate = 100
escape_coverage_pct = 95
escape_feerate_floor = 20
hold_secs = 86400
max_commitment_age_secs = 172800
combine_slack_secs = 3600
duress_delay_secs = 43200
epsilon_secs = 60
delivery_horizon_secs = 60
read_auth = true

[pin_attempt_budget]
max_attempts = 5
window_secs = 3600
backoff_schedule = [0]
lockout_secs = 900

[escape_operator]
recipient = 7
endpoint = "escape-wallet.example:9100"
tls_pubkey_hex = "86c329d533c54843354039bb4806ed65d9ba29b4378b2601758e34ea61c634f9"

[channel]
expected_manifest_hash = "efd63542a807a0abfd1279cb6f9702cfb9d6d4546f4f8a40fdfbafa80a72f4a4"
max_msg_bytes = 1048576

[[channel.nodes]]
node_id = 0
signing_pubkey = "023c7dbf77631cf250ed5fae3113a5ee3a79e95507d736a3ccb1c2194d2ec75830"
channel_pubkey = "02d5ca1dd015e2378894f6259d7a9798b3aff8baa96eb9b5232b6d8d6df580c8e8"
channel_endorsement = ""
endpoints = ["guardian-3.example:9000"]

[[channel.nodes]]
node_id = 1
signing_pubkey = "02cb1ba3ff4915265d2ed6b27f332e75a172b92255e7bd46ccd8c80787640b9080"
channel_pubkey = "02a36b5bd33d56925d3911bad0f7bb38bf363f135c648f0835f16a0e263a68c10a"
channel_endorsement = ""
endpoints = ["guardian-2.example:9000"]

[[channel.nodes]]
node_id = 2
signing_pubkey = "02ce998299cb69f66f255d0c3dcb3e16b3404cc7c5a3d9b551b5bf0c9ba981e2c2"
channel_pubkey = "02ed1874d203e1c201cd1b32769a9d2a82ca828c60fb7a52a3645307d9b5634b96"
channel_endorsement = ""
endpoints = ["guardian-0.example:9000"]

[[channel.nodes]]
node_id = 3
signing_pubkey = "02e80b7ac9ea5010f077850165a3feefc519d6655523cef85a99807dfba4d21841"
channel_pubkey = "035b9e7746eb8e4cb6fac193aac40d007767b10da69ba901562f961cdbc7a8a7c3"
channel_endorsement = ""
endpoints = ["guardian-4.example:9000"]

[[channel.nodes]]
node_id = 4
signing_pubkey = "030f869f944861cb3cc98c849f08874409fed142e559cfb14ac9fec14495877984"
channel_pubkey = "03bc498186e5a3f0ac2462b205320083c917f98db24aef2bf9342fa18fe38ef4cb"
channel_endorsement = ""
endpoints = ["guardian-1.example:9000"]
```

**WIR-43** Example `descriptor-backup.json` for the sealed set (`MAN-33`). `OPS-23` owns its shape: "one
JSON object containing `vault_descriptor` (the full canonical descriptor, `CHN-6`) and `network`
(`MAN-14`)". This fixture takes its vault descriptor and network from `WIR-34`'s
`descriptor_manifest` vector. The vector uses network byte `1`. For this value, `MAN-2` says
"network u8 1 = bitcoin". The fixture gate holds the object to exactly these two members, checks the
network name against `MAN-14`, and matches both values to the vector.

```json
{"vault_descriptor": "wsh(or_i(and_v(v:pk(03a0434d9e47f3c86235477c7b1ae6ae5d3442d49b1943c2b752a68e2a47e247c7),multi(2,0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5,02f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9)),and_v(v:older(4224679),multi(2,03774ae7f858a9411e5ef4246b70c65aac5649980be5c17891bbec17895da008cb,03d01115d548e7561b15c38f004d734633687cf4419620095bc5b0f47070afe85a,03f28773c2d975288bc7d1d205c3748651b075fbc6610e58cddeeddf8f19405aa8))))#tmgp6ygh", "network": "bitcoin"}
```

## Lengths and limits

**WIR-16** The wire bounds, in one place:

| quantity | bound |
|---|---|
| `/sign` body | 1 048 576 bytes |
| `/channel` body | `max_msg_bytes`, default 1 048 576, sealed |
| setup request bodies | 4 096 bytes for `pair` and `start`, 16 384 for `prepare`, 1 048 576 for `endorse` (`WIR-46`) |
| padded request payload | `3 × ⌊(max_msg_bytes − 511) / 4⌋`, 786 048 at the default (`NCH-43`) |
| partial payload and its envelope | exactly 562 and 1 263 bytes (`NCH-43`) |
| request headers | 16 KiB, received within 5 seconds (`API-26`) |
| concurrent TCP connections | 128, of which 32 are kept for the other members under the routable form (`API-26`) |
| channel response read | `max_response_bytes`, 65 536 |
| coordinator nonce | 1–64 bytes; over 64 fails decode (`API-5`) |
| channel nonce | exactly 16 bytes |
| PIN in a SpendRequest, relayed or not | at most 64 bytes, else fails decode (`API-5`); empty is refused |
| DER signature | at most 72 bytes, 144 hex; a longer `coord_sig` fails decode (`API-5`) |
| freshness window | `[now − 300, now + 60]` seconds |
| per-peer quota | 600 per 60 seconds |
| coordinator nonce log | 4 096 live entries |
| Hot-budget ledger | 4 096 reservations |
| candidate registry | 1 024 candidates, 64 MiB |
| alert queue | 1 024 events |
| outbound effect queue | 64 MiB, of which a relay may reach 56 MiB (`STO-16`) |

**WIR-17** Padding (`NCH-21`, `NCH-22`) fixes one length for every protocol-valid request
payload — independent of PIN length — and one length for every envelope independent of
signature length. `NCH-43` owns the lengths. Padding bytes are ASCII spaces after the JSON; a channel
receiver MUST refuse any other padding or length.

## Canonical encodings

**WIR-18** Every signed or hashed byte string except the commitment (`CHN-25`) is built with one
encoder of five moves, **little-endian** throughout:

| move | encoding |
|---|---|
| `fixed(bytes)` | the bytes, no prefix — 32-byte ids, 33-byte compressed points |
| `u8(v)` | one byte |
| `u16(v)` / `u32(v)` / `u64(v)` | little-endian, 2 / 4 / 8 bytes |
| `var(bytes)` | `u32` little-endian length prefix, then the bytes |
| `list(items)` | `u32` little-endian count, then each item as `var` |

Every variable-length field is length-prefixed, so no concatenation ambiguity exists.

**WIR-19** Every digest is the BIP340-style tagged hash
`tagged_hash(tag, msg) = SHA256(SHA256(tag) ‖ SHA256(tag) ‖ msg)`, with `tag` the ASCII tag
string without a trailing NUL. An implementation that skips the doubled tag hash is a different
protocol that happens to interoperate until it does not.

**WIR-20** The domain tags:

| domain | tag |
|---|---|
| channel key derivation | `btc-policy/channel-key/v0` |
| manifest | `btc-policy/manifest/v0` |
| channel endorsement | `btc-policy/channel-endorsement/v0` |
| channel envelope | `btc-policy/channel-envelope/v0` |
| user-signature hash | `btc-policy/user-sig-hash/v0` |
| coordinator request | `btc-policy/coord-request/v0` |
| Carrier identity | `btc-policy/vault-node/arm-carrier/v0` |
| Carrier signature tag | `btc-policy/vault-node/arm-signature/v0` |
| outer-stale claim | `btc-policy/outer-stale-claim/v0` |
| TLS binding by a member's channel key | `btc-policy/tls-channel-binding/v0` |
| TLS binding by the coordinator auth key | `btc-policy/tls-coordinator-binding/v0` |
| TLS binding by the coordinator auth key at the setup | `btc-policy/tls-setup-binding/v0` |
| check digest of a configuration | `btc-policy/setup-check/v0` |
| a setup attempt in `/healthz` | `btc-policy/setup-attempt/v0` |

The `/v0` separates domains, not revisions; the manifest schema revision is `protocol_version`
inside the manifest preimage (`MAN-3`), and retagging would invalidate every digest for no gain.

**WIR-21** The **coordinator request** preimage is the tag byte then the fields of `WIR-7`'s
canonical form, and the digest the coordinator signs is
`tagged_hash("btc-policy/coord-request/v0", wallet_id ‖ u32(5) ‖ preimage)` with the 32-byte
`wallet_id` prepended and **never transmitted** — each side supplies its own vault's, so a signature
is valid at exactly one vault (`CHN-28`) — and `u32(5)` the revision of `MAN-3`:

```
Spend   : 0x01 ‖ var(spend base64) ‖ var(escape base64) ‖ var(pin) ‖ var(nonce)
          ‖ u64(expiry) ‖ u32(policy_version)
Refresh : 0x02 ‖ var(refresh base64) ‖ var(nonce) ‖ u64(expiry) ‖ u32(policy_version)
```

`var(pin)` and `var(nonce)` carry the decoded string's UTF-8 bytes, never its JSON escapes.
`coord_sig` is excluded from its own preimage. The buffer holds the plaintext PIN and MUST be
allocated at full size before any field is written and zeroized after.

**WIR-22** The **manifest** preimage is `MAN-2`. The **endorsement** preimage is `MAN-6`. The
**envelope** preimage is `NCH-11`'s fields in table order. The **channel key** is `NCH-4`.

**WIR-23** The **user-signature hash** preimage is, for each input in order, `var(DER user
signature)` followed by `u8(sighash type)` — `0x01` for `SIGHASH_ALL` — concatenated; the digest
is under `btc-policy/user-sig-hash/v0` (`CHN-29`).

**WIR-24** The **commitment** is the one big-endian encoding (`CHN-25`), and its id is a plain
untagged SHA-256 (`CHN-26`). Do not apply `WIR-18`'s encoder or `WIR-19`'s hash to it.

## Routable transport and session profiles

`ADR-0031` decided the mechanisms of the routable form and `ADR-0033` their encodings. Every value
below is part of the interoperation contract: two implementations that differ in one of them do not
connect.

**WIR-38** **TLS profile.** Under the routable form of `MAN-4`, every TLS connection to or from a node, every
connection of the setup interface under either form (`MAN-43`), and every connection to an escape operator's
routable endpoint (`WIR-41`), MUST use exactly these settings:

| setting | value |
|---|---|
| protocol | TLS 1.3 only |
| cipher suites | `TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256` |
| key exchange group | X25519 |
| signature algorithm | Ed25519, for server and client certificates |
| resumption | none: no session tickets or session cache. Each handshake proves possession of the key for each certificate presented |
| record compression, certificate compression and renegotiation | disabled |
| connection use | one request and response on a node listener, the setup interface included. The escape operator uses the session in `WIR-41` |

A listener MUST ask every caller for a certificate and MUST let a caller that presents none finish
the handshake as a caller bound to no sealed key. A Certificate message that presents a certificate
MUST carry exactly one, the leaf. An endpoint MUST fail the handshake when its peer's certificate
list holds a second entry, or any byte after the leaf's entry whether or not it parses as one. A
caller that presents no certificate sends an empty list. No certificate chain is validated, nothing
is read from a trust store and no name is compared: `WIR-39`'s binding check replaces chain
validation, and `WIR-45`'s at the setup. A certificate whose key is not Ed25519 fails the handshake under this profile.
A plaintext connection reaches `127.0.0.1` only.

**WIR-39** **Certificate and binding.** Each node or coordinator process that presents a sealed-key binding MUST
create a fresh Ed25519 key and one certificate for it at startup, keep both for the life of the process, and
store both only in memory. The setup has certificates of its own (`WIR-45`). For an escape operator's pinned
identity, see `WIR-41`. A bound certificate MUST be X.509 v3 in DER, self-signed with that key, with: serial
number 1; subject and issuer both `CN=btc-policy-node`; validity from UTCTime `700101000000Z` to GeneralizedTime
`99991231235959Z`; the 32-byte Ed25519 key as a subject public key with no algorithm parameters; and exactly one
extension, not critical, with OID `2.25.270205548249704595419336065827323936178` and the 64-byte binding proof
as its value. The bound certificate is 324 bytes and carries no subject alternative name (SAN) extension.

The **binding proof** is a secp256k1 ECDSA signature, `r` then `s`, each 32 bytes big-endian,
with low `s` as `WIR-6` defines it, by a key `MAN-2` seals, over
`tagged_hash(tag, manifest_hash ‖ tls_public_key)` (`WIR-19`). `manifest_hash` is the 32 raw bytes
of the sealed manifest hash and `tls_public_key` the certificate's 32-byte Ed25519 key. A member's
channel key signs under `btc-policy/tls-channel-binding/v0` and the coordinator auth key under
`btc-policy/tls-coordinator-binding/v0` (`WIR-20`). The tags differ from the envelope's and the
endorsement's, so a binding proof is never a valid signature of either kind. A sealed key is a
secp256k1 key and TLS 1.3 has no signature scheme that lets one authenticate a certificate, so the
sealed key signs the TLS key and the handshake proves possession of the TLS key.

A verifier needs only the manifest. It MUST class a peer certificate in this order. The names,
serial number and certificate's own signature play no part in the class.

1. A leaf that cannot be decoded as one DER certificate with a parameter-free Ed25519 public
   key fails the handshake. Decoding covers the two validity fields: `notBefore` and `notAfter` MUST
   each be a `UTCTime` of exactly the form `YYMMDDHHMMSSZ` or a `GeneralizedTime` of exactly the form
   `YYYYMMDDHHMMSSZ`, naming a real Gregorian date in a year from `0001` and a time from `00:00:00` to
   `23:59:59`. In `UTCTime`, `YY` below 50 means `20YY` and other values mean `19YY`. `GeneralizedTime`
   admits the full four-digit year range from `0001`, including years representable as `UTCTime`.
   The verifier compares neither date with a clock or with the other.
2. Otherwise, a certificate that is not 324 bytes, is not version 3, or does not carry exactly
   one non-critical extension with the binding OID whose value is 64 bytes is bound to no sealed key.
3. Otherwise it is bound to the first member, in node order, whose sealed channel key verifies the
   proof under the channel tag.
4. Otherwise it is bound to the coordinator if the coordinator auth key verifies the proof under the
   coordinator tag.
5. Otherwise it is bound to no sealed key.

A high-`s` proof, a proof in DER, a proof over another manifest hash or another TLS key, and a
sealed key signing under the other role's tag all bind nothing. What a binding admits is `NCH-44`'s
for `/channel`, `API-1`'s for `/sign` and `API-27`'s for the read routes.

**WIR-40** **Read credential on the wire.** A request carries the read credential of `API-27` in
exactly one header:

```text
Authorization: Bearer <64 lowercase hex characters>
```

The 64 characters are the credential `MAN-46` provisions. Count `Authorization` header names
without regard to ASCII case. The credential authenticates only when exactly one such header is
present, and its value after removing leading and trailing space or horizontal tab equals the
case-sensitive text shown. A node MUST compare a value of the right length over every byte,
whatever the first difference is. The unauthenticated answer of `API-27` is exactly these lines,
each terminated with CRLF, followed by an empty CRLF line and no body:

```text
HTTP/1.1 401 Unauthorized
Content-Type: application/json
Content-Length: 0
Connection: close
```

**WIR-41** **Escape-operator exchange.** The session of `DUR-38` is one HTTP/1.1 connection to the
endpoint `[escape_operator]` pins (`MAN-42`). To a `127.0.0.1` endpoint it is plaintext. To a
routable endpoint it is TLS under `WIR-38`, and the node MUST complete the handshake only when the
escape operator's certificate carries the Ed25519 key pinned as `tls_pubkey_hex`; that certificate
needs no binding extension. The node MUST present its own channel-bound certificate (`WIR-39`), and
the escape operator MUST refuse a node whose certificate is not bound to a channel key the manifest
seals for a member, because `DUR-38` makes the link "TLS 1.3 with both ends authenticated". The
connection carries `POST /session` and, when the release decision calls for export, `POST /export`
on that same connection. Each request names the pinned endpoint in `Host`. Requests and replies
carry `Content-Type: application/json` and exactly one `Content-Length` giving the JSON body's
size in bytes. The session request sends `Connection: keep-alive` and the export request sends
`Connection: close`. The session reply leaves the connection open. These are the successful frames:

```text
POST /session  {"wallet_id": W, "recipient": R, "txid": X, "challenge": C}
  200          {"answer": A, "proof": P_listener}
POST /export   {"wallet_id": W, "recipient": R, "txid": X, "challenge": C, "answer": A,
                "proof": P_node, "vsize": V, "fee": F, "outputs": [[index, amount], ...], "hex": H}
  200          {"receipt": P_receipt}
```

`W` is the vault's `wallet_id` as 64 lowercase hex characters (`WIR-2`). `R` is the provisioned
recipient (`MAN-42`). `X` is the parent's txid as 64 lowercase hex characters in display order. `C` and `A` are each
32 fresh bytes from a cryptographic random source, written as 64 lowercase hex characters: `C` is
drawn by the node and `A` by the escape operator, each for this connection. `V` and `F` are the
parent's vsize and fee, `outputs` lists each parent output the escape operator may spend with its
index and its amount in satoshis, and `H` is the exact finalized parent as lowercase hex.

Each proof is the HMAC-SHA-512, keyed by the 32-byte credential, of seven values joined by a line
feed (`0x0a`), with none after the last, written as 128 lowercase hex characters:

```text
btc-policy-node escape operator v1
<role>
<W>
<R in decimal>
<X>
<C>
<A>
```

The role is `DUR-38`'s direction label: `listener` for the escape operator's session proof, `node`
for the node's export proof and `receipt` for the escape operator's receipt. No value can hold a
line feed, so the message has one reading.

The node MUST verify `P_listener` over its own `C` and the received `A`, comparing over every byte,
before it sends any byte of `/export`. It MUST refuse the session when the reply is not HTTP 200
with exactly the members `answer` and `proof`, when `A` is not 64 lowercase hex characters, or when
the proof does not match. It counts the parent delivered only on HTTP 200 carrying exactly the
`receipt` member with the expected `P_receipt`; another status is a refusal, and any other answer
is unknown. On refusal or unknown delivery the next release pass inside the interval opens a new
session with fresh values. The node bounds the session request, connect and handshake included,
to 2 seconds, the export to 5 seconds, and each reply body to 4 096 bytes. The escape operator MUST
check `W`, `R`, the hex form of `X` and `C`, and `P_node`
before it acts on the parent, MUST require `H` to be the transaction whose txid is `X`, and SHOULD
accept each `A` once.

## Vectors

**WIR-25** Every block below is executed by `tools/check_vectors.py`: `digest` MUST equal the
tagged hash of `preimage` under `tag`. An independent implementation reproduces every digest
from the field descriptions alone; if it cannot, one of the two is wrong, and the vector, not
the prose, is normative. The reference implementation pins the same values in its own tests.

**WIR-26** Vector 1 — channel key. The message is a node signing secret of all `0x11` bytes; the
digest, read as a big-endian scalar, is its channel secret.

```vector
tag = "btc-policy/channel-key/v0"
preimage =
1111111111111111111111111111111111111111111111111111111111111111
digest = 39d6dee9b0db353e509ef6daa3885eccb21dc01b4b471369b98cd6f3253f20c7
```

**WIR-27** Vector 2 — manifest. `wallet_id = 0x22 × 32`, `protocol_version = 5`, the coordinator
pubkey shown, `max_msg_bytes = 1048576`, hot budget `(0x11111111, 0x22222222, 0x33333333)`,
allowlist `["wpkh(hot)"]`, escape `"wpkh(escape)"`, `max_derivation_index = 5`,
`escape_feerate_floor = 1`, `escape_coverage_pct = 95`, `network = bitcoin`, two nodes at
`127.0.0.1:9000` and `127.0.0.1:9001`. Field boundaries are shown as line breaks; the preimage is
one contiguous byte string.

```vector
tag = "btc-policy/manifest/v0"
preimage =
2222222222222222222222222222222222222222222222222222222222222222   # wallet_id
05000000                                                            # protocol_version
038a3ba5c99568d26602f4cf8038371da3c86057a96eb1b6a8de1b4f1be723c236 # coordinator_auth_pubkey
0000100000000000                                                    # max_msg_bytes
1111111100000000 2222222200000000 3333333300000000                  # hot budget triple
01000000 09000000 77706b6828686f7429                                # hot_allowlist: 1 × "wpkh(hot)"
0c000000 77706b682865736361706529                                   # escape_descriptor
05000000                                                            # max_derivation_index
0100000000000000                                                    # escape_feerate_floor
5f                                                                  # escape_coverage_pct
01                                                                  # network = bitcoin
01000000                                                            # policy_version
008d270000000000                                                    # refresh_min_interval_secs
6400000000000000                                                    # refresh_max_feerate
02000000                                                            # node count
0000 031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f
     024d4b6cd1361032ca9bd2aeb9d900aa4d45d9ead80ac9423374c451a7254d0766
     01000000 0e000000 3132372e302e302e313a39303030
0100 02531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337
     03462779ad4aad39514614751a71085f2f10e1c7a593e4e030efb5b8721ce55b0b
     01000000 0e000000 3132372e302e302e313a39303031
digest = 2b08029ab38efa8839c7302a727861d742fd513950250def274f18a7dbe22feb
```

The same membership sealed to signet (network byte `02`) and to regtest (`03`) — two more values
than one vector needs, deliberately: one vector cannot distinguish an encoder that writes the
sealed network from one that writes a constant.

```vector
tag = "btc-policy/manifest/v0"
preimage =
222222222222222222222222222222222222222222222222222222222222222205000000
038a3ba5c99568d26602f4cf8038371da3c86057a96eb1b6a8de1b4f1be723c236
0000100000000000111111110000000022222222000000003333333300000000
010000000900000077706b6828686f74290c00000077706b682865736361706529
0500000001000000000000005f
02                                                                  # network = signet
01000000                                                            # policy_version
008d270000000000 6400000000000000                                   # refresh bounds
02000000
0000031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f
024d4b6cd1361032ca9bd2aeb9d900aa4d45d9ead80ac9423374c451a7254d0766
010000000e0000003132372e302e302e313a39303030
010002531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337
03462779ad4aad39514614751a71085f2f10e1c7a593e4e030efb5b8721ce55b0b
010000000e0000003132372e302e302e313a39303031
digest = 674e8e9df11524cf39b0ad14e7ee1d789d0683b7455f434683c2c1ee5784c6cd
```

```vector
tag = "btc-policy/manifest/v0"
preimage =
222222222222222222222222222222222222222222222222222222222222222205000000
038a3ba5c99568d26602f4cf8038371da3c86057a96eb1b6a8de1b4f1be723c236
0000100000000000111111110000000022222222000000003333333300000000
010000000900000077706b6828686f74290c00000077706b682865736361706529
0500000001000000000000005f
03                                                                  # network = regtest
01000000                                                            # policy_version
008d270000000000 6400000000000000                                   # refresh bounds
02000000
0000031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f
024d4b6cd1361032ca9bd2aeb9d900aa4d45d9ead80ac9423374c451a7254d0766
010000000e0000003132372e302e302e313a39303030
010002531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337
03462779ad4aad39514614751a71085f2f10e1c7a593e4e030efb5b8721ce55b0b
010000000e0000003132372e302e302e313a39303031
digest = e7e1906ece91d2198b41e38fb86201d51bbb5a2a0da1d7279162b5d3ca8e7964
```

The network codes are written by hand — `1`, `2`, `3` — and are NOT a library enum's ordinal;
a dependency that inserted a new network between two existing ones would otherwise silently
renumber every sealed vault.

**WIR-28** Vector 3 — channel endorsement. `wallet_id = 0x22 × 32`, `manifest_hash = 0x33 ×
32`, `node_id = 1`, the channel pubkey shown, `protocol_version = 5`, one endpoint
`127.0.0.1:9001`.

```vector
tag = "btc-policy/channel-endorsement/v0"
preimage =
2222222222222222222222222222222222222222222222222222222222222222   # wallet_id
3333333333333333333333333333333333333333333333333333333333333333   # manifest_hash
0100                                                                # node_id
03462779ad4aad39514614751a71085f2f10e1c7a593e4e030efb5b8721ce55b0b # channel_pubkey
05000000                                                            # protocol_version
01000000 0e000000 3132372e302e302e313a39303031                      # endpoints
digest = d37eabd71cf3fb223a35694d4a94eb4f2975b1c922dcc7fe6954944813d03312
```

**WIR-29** Vector 4 — channel envelope. `msg_type = "partial"`, `protocol_version = 5`,
`wallet_id = 0x22 × 32`, `manifest_hash = 0x33 × 32`, sender 1, recipient 2, payload the base64
text `cGFydGlhbA==`, nonce `0x44 × 16`, timestamp `1752000000`.

```vector
tag = "btc-policy/channel-envelope/v0"
preimage =
07000000 7061727469616c                                             # msg_type
05000000                                                            # protocol_version
2222222222222222222222222222222222222222222222222222222222222222   # wallet_id
3333333333333333333333333333333333333333333333333333333333333333   # manifest_hash
0100 0200                                                           # sender, recipient
0c000000 6347467964476c6862413d3d                                   # payload_b64 as text
10000000 44444444444444444444444444444444                           # nonce
00666d6800000000                                                    # timestamp
digest = 362d8741275468c15e8ab3e522cf9e4f1fd132c87814f92066885716fabaead8
```

**WIR-30** Vector 5 — user-signature hash. One input whose DER signature is the eight bytes
`30 06 02 01 01 02 01 01`, sighash type 1.

```vector
tag = "btc-policy/user-sig-hash/v0"
preimage =
08000000 3006020101020101   # var(DER)
01                          # sighash type
digest = 23a1d6d547854d3b3729083060a4f454fd21ab87a3b1784ffd541bd076cba457
```

**WIR-31** Vector 6 — coordinator request, under `wallet_id = 0x11 × 32`. The hashed message is the
wallet id, the revision `u32(5)` and the request preimage of `WIR-21`. Spend:
`spend = "cHNidP8BSPEND"`, `escape = "cHNidP8BESCAPE"`, `pin = "246802"`, `nonce = "nonce-vector"`,
`expiry = 1752500000`, `policy_version = 1`. Refresh: `refresh = "cHNidP8BREFRESH"`,
`nonce = "r-1"`, same expiry and version. The tag byte precedes the fields, so a signature over one
kind never verifies as the other.

```vector
tag = "btc-policy/coord-request/v0"
preimage =
1111111111111111111111111111111111111111111111111111111111111111   # wallet_id, never transmitted
05000000                                                            # revision, never transmitted
01                                                                  # Spend tag
0d000000 63484e69645038425350454e44                                 # spend
0e000000 63484e6964503842455343415045                               # escape
06000000 323436383032                                               # pin
0c000000 6e6f6e63652d766563746f72                                   # nonce
2007756800000000                                                    # expiry
01000000                                                            # policy_version
digest = a3e5f85d76ae8b001e50f034d699a0b33d4ecb9ea1bb6de9b1073674aa0774fa
```

```vector
tag = "btc-policy/coord-request/v0"
preimage =
1111111111111111111111111111111111111111111111111111111111111111   # wallet_id
05000000                                                            # revision
02                                                                  # Refresh tag
0f000000 63484e696450384252454652455348                             # refresh
03000000 722d31                                                     # nonce
2007756800000000                                                    # expiry
01000000                                                            # policy_version
digest = 371d32bbd3e5081ec0b13d8633482a879721fab25f97e17b9d8de24966dc43ac
```

**WIR-32** To verify: `python3 tools/check_vectors.py` here. An implementation, the reference one
included, SHOULD pin the same blocks in its own tests, and a vector that changes is a new protocol
revision.

**WIR-33** The `node_key` object in [the executable protocol vectors](tools/protocol-vectors.json)
is the node-key vector. It publishes a parent secret of `MAN-16`'s form and its public key, the
guardian chain code, the signing secret and public key `MAN-16` derives from them, and the channel
secret and public key `NCH-4` derives from the signing secret. These are public test secrets,
never keys for a funded vault. An independent implementation MUST reproduce every expected output
from the parent secret. `tools/check_vectors.py` computes them with an independent secp256k1
library pinned by `flake.nix`.

**WIR-34** The `descriptor_manifest` object in [the executable protocol vectors](tools/protocol-vectors.json)
fixes equivalent descriptor spellings, their exact canonical strings, a complete manifest
preimage and its tagged digest. Within each descriptor group, every `inputs` spelling MUST
render to `canonical` under `MAN-39`. The final group is the escape descriptor; the preceding
groups are the hot allowlist. Reordering that allowlist, adding duplicate entries or adding
the escape descriptor MUST leave the published preimage and digest unchanged. The manifest
uses real public keys, extended keys and a checksummed vault descriptor; it is a hash vector,
not an endorsed ceremony artifact. The gate reconstructs all manifest bytes from the fields
and checks the vault descriptor's checksum and `wallet_id`. Its descriptor parser deliberately
covers only the `wpkh` key-origin and multipath cases in these fixtures; it does not certify
the rest of the grammar or the Miniscript alias rules.

**WIR-35** The `commitment` object in [the executable protocol vectors](tools/protocol-vectors.json)
publishes the transaction fields, the complete big-endian preimage and its single-SHA256
commitment id. Input `txid` strings in the fields are in display order; serialization reverses
them. Every field MUST reproduce the preimage and the digest under `CHN-25` and `CHN-26`.
The asymmetric txid bytes distinguish display order from internal order, and the gate compares
the reconstructed preimage as well as its hash. Double-SHA256 is not this protocol's
commitment hash.

**WIR-36** The `witness_weight` object in [the executable protocol
vectors](tools/protocol-vectors.json) is the maximum-satisfaction-size vector for `CHN-34`. It
publishes the vault descriptor, the serialized witness script and its length, the maximum DER
signature and stack-item sizes, the witness item count, `W_N`, a worked unsigned transaction with
its legacy byte length and the maximum weight and vsize that follow, and the `W_N` of every
production shape from 2-of-3 to 8-of-15, and the gate MUST refuse a table that lacks, duplicates or
adds a shape, and MUST measure each shape at both ends of `CHN-4`'s field as well as at the default
lock, so that `CHN-34`'s invariance claim is executed rather than trusted. `tools/check_vectors.py`
MUST derive each published length by **serializing** the script and a maximum-length witness from
the descriptor's own keys and measuring the bytes, never by re-evaluating `CHN-34`'s formula: a gate
that restated the formula would agree with a framing error rather than catch it. In the same way it
MUST measure, at every shape, the smallest Normal witness and the largest Recovery witness, and
refuse a `CHN-34` whose `L` or `W_R` says another number. An independent implementation MUST
reproduce every published length.

**WIR-37** The `wire` and `recovery_locks` objects in [the executable protocol
vectors](tools/protocol-vectors.json) fix the request and channel bytes and `CHN-4`'s parser. Every
key and signature in them is public test material.

`wire` publishes one Spend and one Refresh, each with its fields in canonical order, its canonical
JSON, its request digest, a verifying low-S `coord_sig`, and its unpadded, padded and emitted sizes;
one Partial; and the three envelopes that carry them, each with its `channel_sig`, its wire length
and the SHA-256 of the emitted bytes. The strings need escaping and the two `u64` members sit at
their maximum, so an encoder that escapes or bounds them differently fails. From the fields alone an
implementation MUST reproduce every canonical text, digest, size and envelope hash under `WIR-7`,
`WIR-21`, `NCH-11`, `NCH-23` and `NCH-43`, and every signature MUST verify over the recomputed
digest. The gate reads `NCH-43`'s published sizes and also checks that they agree with each other.

`recovery_locks` publishes `CHN-1`'s template with one lock position, the raw locks a parser MUST
accept in it and the raw locks it MUST refuse under `CHN-4`. The refused list covers a lock with no
units, a height-based lock, and locks with another bit set.

**WIR-42** The `tls_binding` and `escape_operator` objects in [the executable protocol
vectors](tools/protocol-vectors.json) fix `WIR-39` and `WIR-41`. Every key and credential in them
is public test material.

`tls_binding` publishes the binding OID and the two tags, a manifest hash, the sealed public keys
of three members and a coordinator, and certificates of every class `WIR-39` names, each with the
class a verifier holding that manifest MUST give it: bound to member *i*, bound to the coordinator,
bound to no sealed key, or failing the handshake. Among them are a certificate signed under each
tag by the matching key, a key that is not sealed, each key under the other role's tag, another
manifest hash, a high-`s` proof, a proof for one TLS key carried by a certificate for another, a
proof in DER, a P-256 key, a certificate cut short or followed by a byte, a validity field that names
no real date, and a bound certificate whose valid dates are long past and in reverse order. The gate
parses each certificate with an independent X.509 library, verifies each proof over the recomputed digest, and
requires every published class. The digest of the first certificate:

```vector
tag = "btc-policy/tls-channel-binding/v0"
preimage =
f1c3f7a7075f83131dc31d69cb6d75c819c4114d81446c751d3769d231fedd9c  # manifest_hash
86c329d533c54843354039bb4806ed65d9ba29b4378b2601758e34ea61c634f9  # tls_public_key
digest = c9c529c8fb10392d0dec279715ec4ec82316c6bf427a8f5eb627f1150ed7d3b7
```

`escape_operator` publishes a credential, `W`, `R`, `X`, `C` and `A`, and the three proofs of
`WIR-41`. From those values an implementation MUST reproduce every proof byte for byte.

**WIR-44** The `wallet_policy` array in [the executable protocol vectors](tools/protocol-vectors.json)
holds two whole vaults sealed with the option of `MAN-47`: a 2-of-3 for `bitcoin` and a 3-of-5 for
`signet`. Every secret in them is a published constant, never a key for a funded vault: the four device
seeds are those of BIP-32's own test vectors 1 to 4, and the guardians' parent secrets are the integers
from 1 up.

Each vault publishes, for the user key and each recovery key, the seed, the account path, the extended
public key with origin (`xpub`, the input's `user_xpub` or `recovery_xpubs` text), the definite key and
the value of `OPR-94`'s derivation field; for each guardian, in ceremony order, its parent secret, parent
public key and signing public key; and then the exact bytes of `wallet-policy.json`, the vault
descriptor, its witness script, its address and `wallet_id`. An implementation MUST reproduce every
public value from the secrets, and the wallet policy file and everything after it from the public keys,
the threshold, the timelock and the network alone. The guardians' ceremony order differs from canonical
node order in both, so a file that keeps
the ceremony's order does not reproduce.

**WIR-45** **Pairing code, setup binding and check code.** The pairing code of `MAN-49` is one line of ASCII without
spaces:

```text
btcpolicy1/<endpoints>/<TLS key>/<secret>/<checksum>
```

`<endpoints>` is the guardian's endpoints in order, each as `MAN-4` writes it, separated by a comma. `<TLS key>` is the
32-byte Ed25519 public key of the guardian's certificate as 64 lowercase hex characters, `<secret>` the 16-byte
one-time secret as 32, and `<checksum>` the first 8 hex characters of the SHA-256 of everything before the last `/`. A
reader removes white space around the line, MUST refuse any other difference from this form, and MUST check the
checksum before it uses a part.

*The setup binding.* Before a manifest exists, no sealed key can bind a certificate. The guardian presents a
certificate that step 1 of `WIR-39` decodes, and the coordinator compares its key with `<TLS key>` and nothing
else. For each guardian the coordinator presents a certificate of `WIR-39`'s exact form whose binding proof is
the coordinator auth key's signature over `tagged_hash("btc-policy/tls-setup-binding/v0", guardian_tls_key ‖
coordinator_tls_key)`, each key as its 32 bytes. The guardian's own TLS key takes the place of the manifest
hash, so a proof for one guardian binds nothing at another. The tag differs from the two of `WIR-39`, so neither
kind of proof passes for the other. After the setup the guardian presents the certificate of `WIR-39`, under a
new TLS key.

*The check digest* is `tagged_hash("btc-policy/setup-check/v0", configuration)` over the bytes of the
configuration with every `channel_endorsement` empty. *The check code* is its first 10 bytes in the base32 of
RFC 4648, upper case and without padding, in four groups of four characters joined by `-`.

**WIR-46** **The setup requests.** Each is one HTTP/1.1 `POST` with a JSON body under `WIR-1`, on a connection
of its own, and each object is closed. `Content-Type: application/json` and exactly one `Content-Length` are
required. Hex is lowercase.

```text
POST /setup/pair     {"protocol_version": V, "secret": S, "coordinator_auth_pubkey": K}
  200                the public bundle of WIR-13
POST /setup/endorse  {"configuration": T}
  200                {"endorsement": E}
POST /setup/prepare  {"check": D, "attempt": A, "endorsements": [E_0, …, E_(n−1)], "normal_pin": P, "duress_pin": Q,
                      "read_credential": R}
  200                {"ready": A}
POST /setup/start    {"attempt": A}
  200                {"started": A}
```

`V` is the protocol version (`MAN-3`), `S` the 32 hex characters of the secret, and `K` the coordinator auth
public key as 66. A guardian compares `K` and the configuration's `coordinator_auth_pubkey` as text. `T` is the
text of `WIR-15`. `E` and each `E_i`, in node order, is an endorsement as the DER hex of `MAN-6`. `D` is the
check digest and `A` the attempt, each as 64 hex characters. `P` and `Q` are the PINs as `API-10` writes one.
`R` is this guardian's read credential as 64 hex characters, present exactly when the configuration has
`read_auth = true`.

The guardian takes a request in this order, which for the setup replaces the order of `API-2` and the rule of
`API-3` on request headers, and the first failure decides:

1. The header bounds of `API-26`, with its answers and its silent closes.
2. An unknown path answers 404 and a wrong method 405, as `API-2` has it.
3. For every request but `pair`, a connection whose certificate is not bound (`WIR-45`) to the key of the
   pairing is closed with no response, before the body is read. So is every one before a pairing.
4. A `Content-Type` that is missing, repeated or another, or a `Content-Length` that is missing, repeated or no decimal
   number, answers 400. A length over the bound of `WIR-16` answers 413.
5. A body that is not complete 30 seconds after the connection arrived answers 408. One whose sender ends its
   input before it is complete, and one that does not decode, answer 400, as far as the connection still takes
   an answer.
6. For `pair`, a secret that is not the one of the code closes the connection with no response.
7. A guardian that is still at work on another request answers 503. Work on a request begins after this step, so
   a caller that has not shown the secret or the key never keeps the guardian busy.
8. Every other refusal answers 422.

A body decodes when it is JSON under `WIR-1`, has exactly the members of its request, each of its JSON type, where
`read_credential` MAY be absent, and
`S`, `K`, `D`, `A`, `R` and the member `T` keep the lengths, the hex and the bounds that this item and `WIR-16`
give them. Whatever else is wrong in `T`, in an `E_i`, in `P` or in `Q` is a refusal of step 8, a PIN of any
length included. Only a request that reaches step 8 changes what the guardian holds.

The guardian closes the connection after its answer. The body of a 400, 408, 413, 422 or 503 is the error body
of `API-3`. Its text is exactly one of the words below, and never a detail of the request. The guardian prints
on its own screen which check failed, with the value (`MAN-9`) but never a credential, a PIN or the secret.

| status | word | when |
|---|---|---|
| 400 | `malformed` | step 1, 4 or 5 |
| 408 | `timeout` | step 1 or 5 |
| 413 | `too-large` | step 4 |
| 503 | `busy` | step 7 |
| 422 | `protocol-version` | `pair`: not the guardian's |
| 422 | `certificate` | `pair`: not bound to `K`, or `K` is no key |
| 422 | `paired` | `pair`: the guardian is paired with another key |
| 422 | `configuration` | `endorse`: a check of `MAN-33`, `MAN-35`, `MAN-41`, `MAN-9` or `MAN-44` that has no word of its own below |
| 422 | `coordinator-key` | `endorse`: the configuration names another coordinator key than the one of the pairing |
| 422 | `member` | `endorse`: the guardian's keys or endpoints are not those of one member (`MAN-11`) |
| 422 | `network` | `endorse`: `MAN-14`'s pilot rule or `MAN-38`'s refusal |
| 422 | `escape-credential` | `endorse`: the table without the credential or the reverse (`MAN-42`) |
| 422 | `check` | `prepare`: not the digest of the last endorsed configuration, or none was endorsed |
| 422 | `endorsement` | `prepare`: one is not the hex of a signature, one does not verify, or their number is wrong |
| 422 | `read-credential` | `prepare`: `MAN-46`, one that is absent or unasked included |
| 422 | `backend` | `prepare`: `WTC-3`, or the host fails to give the guardian the memory, the randomness or the thread that it needs to serve |
| 422 | `pins` | `prepare`: `MAN-20`, and two equal salts of `MAN-21` |
| 422 | `attempt` | `start`: not prepared for this attempt |

A request with two faults of step 8 gets the word of either. The coordinator waits 60 seconds for an answer, and
300 for that of `prepare`; a guardian MUST end a preparation within 240 seconds, and refuses it with `backend`
when its Bitcoin Core has not answered by then. After a wait that ended without an answer, and after a 503, the
coordinator MAY send the same request again.

**WIR-47** The `setup` object in [the executable protocol vectors](tools/protocol-vectors.json) fixes `WIR-45`.
Every key and secret in it is public test material. `parent_secrets` are the parent secrets (`MAN-16`) of the
five guardians of `WIR-14`'s input, in the input's order, and `bundles` the public bundles they answer. With the
bundles the input gives the text of `WIR-15`, whose check digest and check code are published. `attempt` is an
attempt and `setup_attempt` its hash (`API-19`). `codes` has pairing codes with their parts, and texts that MUST
be refused, each with a name for its one fault; where the fault is not the checksum, the checksum is right.
`binding` has a coordinator auth public key, another key, the TLS keys of two guardians, a certificate that
`WIR-45` binds to that coordinator key for that guardian, and certificates that bind nothing there: one made for
another guardian, one under each tag of `WIR-39`, and one by another key.

