# Routable profiles, a public sealed ceremony, and the operator kit's command surface

Status: accepted 2026-12-22 by the specification owner (`bps-w6sr`). It closes `F74` and decides
`bps-yl8q`. It records the byte-level profiles `ADR-0031` left open and leaves every `ADR-0031`
decision as it was. It moves `ADR-0029`'s artifact from `backup/descriptor-backup.json` to the sealed
set's `descriptor-backup.json`; `ADR-0029`'s decision is unchanged. It leaves every `ADR-0032`
decision as it was; the duty `OPS-35` keeps for ceremony residue now names the filled node
configurations copied off a guardian host instead of a ceremony state file. It amends `API-1`, `API-5`, `API-10`, `API-19`,
`API-20`, `API-27`, `CHN-30`, `SPN-5`, `SPN-7`, `SPN-16`, `NCH-21`, `NCH-44`, `DUR-38`, `WIR-2`,
`WIR-6`, `WIR-13`–`WIR-16`, `WIR-20`, `MAN-7`, `MAN-9`, `MAN-11`, `MAN-24`–`MAN-36`, `MAN-40`–`MAN-43`,
`OPS-24`, `OPS-35`, `OPS-74`, `OPS-75` and `17-operator-program.md`, and adds `WIR-38`–`WIR-42`,
`MAN-45`, `MAN-46` and `OPR-87`–`OPR-93`. The schema revision stays `5`: `MAN-2`'s manifest
preimage and `MAN-6`'s endorsement preimage are unchanged, and no published digest changes.

**Decision 7 amended by [ADR-0036](0036-hardware-signers-through-wallet-policies.md) (2026-12-30).** A
ceremony that takes the hardware-signer option seals one more public file, `wallet-policy.json`
(`MAN-48`). The set still holds no secret, and every other decision below is unchanged.

**Decisions 2, 3, 4, 7, 10 and 11 amended by [ADR-0040](0040-setup-through-the-coordinator.md) (2027-01-01).**
One command, `setup`, replaces the two ceremony commands. The sealed set holds one public configuration for the
whole vault, without placeholders, in place of one template per guardian; the secrets a guardian needs reach it
over the setup interface or are given on its own host. Decision 10's folder lock goes with the folder. In
decision 11 the ceremony is `key new` and `setup`. Decision 4's `listen_addr`, decision 2's `bearer_hex` and
decision 3's `credential_hex` are no longer configuration keys: the first and the last are given on the
guardian's host, and the second comes with the preparation. The set is public as before, and every other
decision below is unchanged.

`ADR-0031` decided the mechanisms of the routable form and left their encodings open as `F74`: "Two
implementations cannot interoperate across hosts until they are." The verified implementation fixed
those encodings, and its operator kit sealed a ceremony whose artifacts are all public. This record
takes both into the set, with the residual tensions the comparison found.

## Decisions

**1. One TLS profile and one certificate binding** (`WIR-38`, `WIR-39`, `WIR-42`; `NCH-44`). TLS 1.3
only, two cipher suites, X25519, Ed25519 certificates and no resumption. A node listener serves one
request per connection. The escape-operator connection carries the session in decision 3.
Each process makes a fresh Ed25519 key at start and a fixed-layout self-signed certificate whose
one extension carries a 64-byte low-`s` secp256k1 signature by a sealed key over a tagged hash of the
manifest hash and the TLS key. A member's channel key and the coordinator auth key sign under two
distinct tags (`WIR-20`). No chain, trust store or name is read: the binding check replaces chain
validation, and the manifest is the only input it needs. The vectors of `WIR-42` fix a bound
certificate's bytes and each class of the verifier's order.

**2. A read credential in one bearer header** (`WIR-40`, `MAN-46`, `API-27`). The read credential
is 32 bytes provisioned node-locally in `[read_auth]` as `bearer_hex`, carried as exactly one
`Authorization: Bearer` header and compared over every byte. The unauthenticated answer is a fixed
401 with an empty body. The credential is refused at start when it equals a value that authorizes
anything else.

**3. The escape-operator session's keys and bytes** (`MAN-42`, `WIR-41`; `DUR-38`). `[escape_operator]`
carries `credential_hex`, `endpoint`, `recipient` and, for a routable endpoint, `tls_pubkey_hex`. The
session opens with a `POST` request and can carry one export `POST` on the same connection, each proof an HMAC-SHA-512 over seven
line-feed-joined values with a direction label, under fixed deadlines and reply bounds. On a
routable link both ends present certificates: the node a channel-bound one, the escape operator one
carrying the pinned key.

**4. A bind address separate from the pinned endpoint** (`MAN-45`, `API-1`). `listen_addr` lets a
routable node bind an unspecified or local address while it serves only connections that arrive
at one of its own pinned endpoints. Under either endpoint form the node's own first endpoint carries
`listen_port` (`MAN-11`), which removes the reading in which a later endpoint satisfied the check.

**5. The peer-delivery report is `peers` on `/healthz`** (`API-19`, `API-20`, `OPS-75`). Under the
routable form only, `/healthz` carries one row per other member saying whether a delivery to that
peer has been given up unanswered since its last reply, and since which second. The Operator alerts on every
row whose `failing_since` is not `null` (`OPR-87`).

**6. Who is served is decided by the handshake** (`API-1`). A member's certificate reaches
`/channel`, and the read routes only as `API-27` allows; the coordinator's reaches `/sign` and the
read routes; anything else reaches the read routes only as `API-27` allows. A connection to a route its caller may not use is dropped at
the request line, and a write route carrying the read credential is dropped before its body.

**7. The ceremony seals public files only** (`MAN-24`–`MAN-36`, `MAN-42`, `WIR-13`–`WIR-15`;
decides `bps-yl8q`). The coordinator auth key is drawn by its own command, `key new`, and only its
public key enters the ceremony input. The ceremony input carries every public key inline. `ceremony
assemble` and `ceremony seal` open no key. The sealed set is the public files `MAN-33` lists, among them one
node template per guardian and a `backup-index.json` of their hashes. Each template marks every
node-local secret with an explicit placeholder that is filled in only on that guardian's host, in an
owner-only file on its RAM disk. The set therefore needs no secret folder, and the backup set is the
sealed set (`OPS-24`).

**8. Bounded fields fail at decode** (`API-5`, `SPN-5`, `SPN-7`, `SPN-16`, `NCH-21`, `WIR-2`, `WIR-6`).
A PIN or a nonce over 64 bytes, or a coordinator signature over 144 characters, is malformed: HTTP
400 at the decode gate, before any state is read or any nonce is consumed. Every PIN that reaches
evaluation is one `NCH-21`'s fixed pad budget carries, so the constant-order evaluation of `SPN-16`
covers every PIN that reaches it, and the refusal of an over-long one reads its length only.

**9. A mixed or unrecognized output refuses at its first failing check** (`CHN-30`, `POL-10`,
`SPN-5`). Verification runs before classification (`SPN-5` gates 22 and 23, `SPN-27`, `SPN-44`), so
an output that derives from nothing is refused by `POL-10`, and `CHN-30` answers `transaction_class` only for a transaction whose
outputs all derive and mix the escape and the hot class.

**10. The ceremony folder lock lives through the ceremony** (`MAN-43`). The guardian takes the lock
before it opens its ceremony socket, which it opens before it reads a PIN, and releases it only when
it removes the socket: when it starts serving, or at a handled exit during the ceremony.

**11. The operator program's command surface is the kit's** (`17-operator-program.md`). Spend is
`spend plan` and `spend submit`; the ceremony is `ceremony assemble` and `ceremony seal`; `key new`,
`freeze`, `watch`, `escape-wallet init` and `serve`, `backup challenge` and `verify`, and `retire plan`
are their own commands (`OPR-87`–`OPR-93`). Exit status `3` is added for an unhealthy `status`,
`watch` or `backup verify` and never ends a command that sends a write request to a guardian, writes a ceremony artifact or
broadcasts (`OPR-4`). `test-sign` refuses a vault sealed for `bitcoin` with no override (`OPR-30`).
Where `17` is stricter than the kit, the rule stands and the implementation is to meet it.

## What is proved and what is not

The premises stand beside each claim where the claim is made; this section only places them.

- No theorem carries decisions 1–7, 10 or 11. The model does not contain TLS, certificates, bearer
  headers, HMAC, caller identity or files: that a handshake yields the identity it claims, and that a
  proof verifies only for its inputs, are premises. `S25.ObservationBody` does not contain `peers`,
  so law 1 of `docs/research/proof-boundaries.md` says nothing about it (`API-20`).
- Decision 8 adds no premise to a silence theorem and changes no theorem. The model abstracts
  decode as the request's framing. `S25.NodeState.admitNonce` still refuses a nonce over 64 bytes
  at the nonce gate; under `API-5` no decoded request reaches that arm, which `SPN-14` records.
- Decision 9 is the order `S25Core` already had: the destination refusal is raised before the
  class refusal.

## Consequences

- `F74` moves to the withdrawn list of `16-open-findings.md`.
- Two implementations can interoperate across hosts when both meet `WIR-38`–`WIR-42`, `MAN-45`
  and `MAN-46`.
- A sealed set and its copies hold no secret, so moving the backup set off the coordinator moves no
  secret. The coordinator auth secret is its own backup (`OPS-24`).
- `OPS-35` no longer names a ceremony state file; the residue to destroy is every filled node
  configuration copied off a guardian host. The output of an aborted or repeated ceremony run is
  public.
- The operator kit has gaps against `17` that this record does not excuse; they are the
  implementation's to close.

## Alternatives rejected

- **Validate certificates against a certificate authority.** It adds an issuer every node must
  trust beyond the manifest, which `NCH-44` makes the only trust anchor.
- **Sign the TLS key with the endorsement or envelope tag.** A binding proof would then be a valid
  signature of another kind.
- **Carry the read credential in a query parameter or a custom header.** Query strings reach logs,
  and a second header name is a second parser.
- **Keep owner-only node configurations in the sealed set.** Every copy of a sealed set would be a
  copy of each host's credentials, and the backup set would need a secret half.
- **Have the ceremony draw the coordinator auth key.** The ceremony commands would then open a
  secret, and a sealed set made on a host that once held the key would be indistinguishable from one
  that never did.
- **Truncate an over-long PIN to the pad budget.** Two distinct PINs would then evaluate as one.
- **Evaluate an over-long PIN at the budget's cost.** It cannot be done in a fixed pad budget, and the
  length alone is not a secret of the enrolled PIN, which `MAN-20` bounds below 64 bytes.
