# Multi-host transport over mutual TLS, authenticated read surfaces, and a default export window

Status: accepted 2026-12-18 by the specification owner. It closes `F37`, `F38`, `F39`, `F72` and
`F73`, defers `F71`, and amends `MAN-4`, `MAN-7`, `MAN-9`, `MAN-11`, `NCH-2`, `API-1`, `API-3`,
`SEC-20`, `SEC-34`, `SEC-38`, `DUR-35`, `DUR-38`, `OPS-30`, `OPS-51`, `OPS-60` and `OPR-86`. No
earlier ADR decision changes. The schema revision stays `5`: no manifest, request, endorsement or
envelope field changes.

`ADR-0030` left two things between a vault and independent hosts. Its last paragraph says "This
decision does not open the multi-host transport that `OPS-51` holds (`F37`), the rollout to signet,
or any use of real funds", and its consequences record that "At `MAN-7`'s default timings the
interval in which a parent may be exported is empty". Nodes could talk only over plaintext loopback,
which is one machine, and a vault left at its defaults could never hand a CPFP Escape to the wallet
that pays for its child. This record decides the transport, who may read a node, what is accepted
about a partitioned link, the default timings, and who holds the escape-operator session.

## Decisions

**1. Mutual TLS 1.3 over manifest-pinned static endpoints** (closes `F37`; `OPS-51`, `MAN-4`,
`NCH-44`). From rollout stage 2 every node-to-node connection is TLS 1.3 with both ends
authenticated. A manifest pins its endpoints in one of two forms, never mixed (`MAN-4`): the
loopback form of stage 1, or static routable endpoints, each a static IP address, a WireGuard or
tailnet address, or a pinned `host:port`. A peer's certificate is bound to the channel key that
`MAN-2` seals for that peer and `NCH-5`'s endorsement vouches for. Nothing outside the manifest is
trusted: no certificate authority, no trust store, no name lookup result. A node answers no request
on a connection whose handshake the manifest does not admit, and refuses an envelope whose `sender`
is not the member the certificate is bound to (`NCH-44`). The envelope signature of `NCH-5` stays;
the transport adds confidentiality and a second, independent check of the same sealed key.

Clearnet dynamic-IP topologies stay unsupported by design. Plaintext loopback stays, for the
one-machine stage 1 and local testing only, and carries no transport claim; the laboratory status of
stages 2–5 is `OPS-40`'s and does not change.

**2. Authenticated read surfaces** (closes `F38`; `SEC-20`, `API-27`). On every listener that is not
loopback, `/pending`, `/events` and `/healthz` answer only an authenticated caller: one that
completed the mutually authenticated handshake with a certificate the deployment provisioned for
reading, or one that presents the vault's read credential. The three-way record `OPS-51` used to ask
for per route is gone; the answer is "authenticated" for all three. `OPS-2`'s poll of every node
continues, with the coordinator's or the Operator's credential. The read credential authorizes
reading and nothing else: it is not the coordinator credential and signs no request.

**3. Per-link partition stays accepted, and is made visible** (closes `F39`; `DUR-35`, `DUR-15`,
`OPS-75`). The set adds no agreement round and no new consensus layer between nodes. An adversary
who controls delivery per link between hosts can still arm a proper subset of honest nodes while
the rest keep signing. That is accepted on real links with the argument written at `DUR-35`: mutual
TLS removes the unauthenticated network observer from that adversary but not whoever controls the
links; what such an adversary gains is bounded as before, and the exit that remains is `SEC-54`'s
cold Recovery. The acceptance is paired with visibility: each node reports the health of its
delivery to every peer, persistently, and the Operator alerts on it (`OPS-75`).

**4. A default export window of 120 seconds** (closes `F72`; `MAN-7`, `MAN-9`, `DUR-38`). `MAN-7`'s
default `combine_slack_secs` rises from 60 to 180. `delivery_horizon_secs` keeps its default of 60,
so nothing changes before the horizon, and the interval `DUR-38` allows an export in becomes `(T +
60, T + 180]` on a vault left at its defaults. A node configured with `[escape_operator]` whose
`delivery_horizon_secs` is not strictly below its `combine_slack_secs` refuses to start (`MAN-9`):
it would hold a session it can never use.

**5. The escape-wallet custodian holds the escape-operator session** (closes `F73`; `DUR-38`,
`MAN-42`, `OPR-86`). The session's credential is provisioned node-locally in `[escape_operator]`.
It is not sealed in `MAN-2`, so replacing it changes neither `manifest_hash` nor `wallet_id`. Its
other holder is the custodian of the escape wallet and never the coordinator, whose hostility at
the wrench `SEC-21` assumes. The session is one connection. On it the node and the escape operator
authenticate each other by a mutual HMAC-SHA-512 challenge-response keyed by the credential, each
proof bound to the vault's `wallet_id`, the recipient, the parent's txid, a nonce from the node and
a nonce from the operator. The connection is loopback on one machine and mutual TLS 1.3 anywhere
else. The node sends the parent only on the connection that carried the operator's valid proof.

**6. Non-terminal whole-vault rotation is deferred** (`F71` stays open; `OPS-30`). The three routes
of `OPS-30` stay the only ones: Hot spends within the sealed budget, the terminal Escape of a
Duress-PIN spend, and cold Recovery. A fourth route would need its own authority and its own races
against a pending Hold, and no run on independent hosts has yet shown an Operator need the three
routes do not meet. The question is reopened by such evidence, not by this record.

## What is proved and what is not

The premises stand beside each claim where the claim is made; this section only places them.

- `S25.Figures.defaultWindowOpen` evaluates decision 4's figures from the two defaults.
  `S25.defaultExportLive` and `S25.exportLive` carry the interval, and `S25.exportedInWindow` and
  `S25.exportBound` the session binding; their premises are written at `DUR-38`. They feed system
  law 4 (`docs/research/proof-boundaries.md`).
- `S25.channelAdmissionBound`, `S25.unadmittedChannelInert` and `S25.linkRefusedInert` carry
  decision 1 for the receiving node, over a link the model takes as given; their premises are
  written at `NCH-44`. They feed none of the six system laws. The model does not contain TLS,
  certificates or HMAC: that a handshake yields the identity it claims, and that a proof verifies
  only for its inputs, are premises.
- No theorem carries decision 2, decision 3 or the sending side of decision 1.

## Consequences

- A vault can run on independent hosts once an implementation builds `NCH-44`. This record does not
  approve the rollout to signet or any use of real funds; each still needs its own approval.
- A vault left at its defaults now has a fire window of 180 seconds where it had 60. Every rule that
  reads `combine_slack_secs` reads the new default: the hot fire window (`SPN-30`), the selected
  Escape's window (`DUR-20`) and `MAN-9`'s `hold_secs + combine_slack_secs` refusal. A configuration
  that sets the key keeps its value.
- A CPFP Escape still needs the escape operator present inside the window (`SEC-34`), and a node
  with no `[escape_operator]` never exports. Both are denial, not theft.
- The escape-wallet custodian now holds a second secret beside the escape keys. Losing or leaking
  the credential costs the export, never the coins: the exported parent is fully signed and pays the
  escape wallet.
- The byte-level profiles these decisions need are not decided here and are open as `F74`: the
  certificate profile and how its binding to the channel key is encoded, how the read credential is
  carried and configured, the key names of `[escape_operator]` and the bytes of its exchange, and
  the schema of the peer-delivery report. Two implementations cannot interoperate across hosts
  until they are.
- `F37`, `F38`, `F39`, `F72` and `F73` move to the withdrawn list of `16-open-findings.md`.

## Alternatives rejected

- **Tor v3 onion services derived from node key material.** They traverse NAT and hide addresses
  without configuration. They also add an external daemon to package, start and supervise on every
  node host, and circuit round-trip times vary by seconds, which eats the margins that
  `combine_slack_secs`, `delivery_horizon_secs` and the timing measurement of `F22` depend on.
- **Leave each read route's exposure to the deployment.** `SEC-20` records what an unauthenticated
  `/pending` gives any observer. A deployment record does not stop a reachable route from answering.
- **A consensus round between nodes before a holder decision.** It would close the per-link split
  and would add a protocol whose liveness belongs to the same party that partitions delivery. The
  holder decision of `DUR-5` would then wait on a round that party can stall.
- **Lower `delivery_horizon_secs` below 60.** That opens the window by shortening the concealment
  horizon. Widening the slack opens it and leaves the horizon alone.
- **Refuse `delivery_horizon_secs ≥ combine_slack_secs` on every node.** A node with no escape
  operator exports nothing whatever its window, so the refusal would only reject configurations
  that work today.
- **Seal the escape-operator credential in the manifest.** Rotating a session secret would then be a
  new vault.
- **Let the coordinator hold the session.** The export pays only the escape wallet, so the
  coordinator could not steal with it. It could withhold the child, and `SEC-21` already assumes it
  hostile at the moment the export matters.
- **Add a whole-vault route now.** See decision 6.
