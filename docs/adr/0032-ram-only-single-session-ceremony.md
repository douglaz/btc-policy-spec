# A guardian is one process, from its ceremony to its death

Status: accepted 2026-12-20 by the specification owner (`bps-mwwj`). It amends `ADR-0007`: the
2026-07-25 strengthening that put the public derivation parameters in the configuration and read
an operator preimage on standard input is replaced, and the rest of `ADR-0007` stands. It amends
`MAN-7`, `MAN-9`, `MAN-10`, `MAN-11`, `MAN-14`, `MAN-15`–`MAN-38`, `NCH-4`, `SEC-1`, `SEC-10`,
`SEC-22`, `SEC-31`, `SEC-54`, `STO-1`, `STO-3`, `STO-11`, `OPS-32`, `OPS-35`, `OPS-41`, `OPR-6`,
`WIR-13`–`WIR-16` and `WIR-33`, and adds `MAN-43` and `MAN-44`. The schema revision stays `5`: `MAN-2`'s manifest preimage and `MAN-6`'s
endorsement preimage are unchanged, and no published digest changes.

**Ceremony artifacts amended by [ADR-0033](0033-routable-profiles-and-public-sealed-ceremony.md)
(2026-12-22).** The sealed set is public, each node configuration is a template filled in on its
guardian host, and the residue `OPS-35` names is the filled configurations copied off a guardian
host, not a ceremony state file. Every decision below is unchanged.

**Decision 2 amended by [ADR-0036](0036-hardware-signers-through-wallet-policies.md) (2026-12-30).** The
32 drawn bytes are a parent secret, and the signing key is its `/0/0` child under a public constant chain
code (`MAN-16`). The public bundle also carries the parent public key (`MAN-17`), and `WIR-33`'s vector
starts from the parent secret. Every other decision below is unchanged.

**Decisions 1, 3, 4 and 5 amended by [ADR-0040](0040-setup-through-the-coordinator.md) (2027-01-01).** The
Operator types the two PINs once, at the coordinator, and not at every guardian. A guardian is still one process
from its start to its death, but it is not started on a folder of its host's RAM disk. It has no ceremony folder
and no socket on its host: it hears the coordinator over its own listener until it serves. A start claims no
file's generation, because there is no file. A guardian still completes at most one start, a refused one is
still not a death, and decisions 2, 6 and 7 stand, with the pilot setting given at the guardian's start.

`ADR-0007` already holds that "A dead node never rejoins the old vault", and its 2026-07-25
strengthening said why reprovisioning with the same key could not happen: "the material to do it
does not exist on the machine". It still existed off the machine. The node key was derived from a
62-bit preimage the operator kept on paper until the node started, and the configuration on the
node's RAM disk carried both PIN digests. `MAN-36` once said "the operator MUST destroy the paper
preimage".

`OPS-35` likewise required every copy of either digest off a node host to be destroyed before
funding. Both duties are human, and nothing can check that either was done. The
verified implementation removes the material instead: no key, no preimage and no PIN digest exists
anywhere outside the one process that drew it.

## Decisions

**1. One process per guardian** (`MAN-15`). A guardian is one operating-system process from its
ceremony to its death. It is started once, in ceremony mode, on a folder of its host's RAM disk. It
accepts endorsement and start requests over its ceremony socket. Each request carries no secret.
The guardian never reloads its keys or PIN digests: a guardian that stops, at any point and for any reason, is dead.

**2. The key is drawn, not derived** (`MAN-16`, `MAN-17`). The guardian draws its 256-bit signing
key from the operating system's random generator into locked memory, drawing again until the bytes
are a valid secp256k1 scalar, and derives its channel key from it in memory under `NCH-4`. Neither
is written to a file, a RAM disk or an output stream. The public bundle it publishes carries the
two public keys and nothing else. Endpoints are the coordinator's to assign in the ceremony input
(`MAN-27`), and the guardian endorses the ones the manifest gives it (`MAN-6`).

**3. The PINs are read once, at the ceremony, into memory** (`MAN-20`, `MAN-21`). The guardian reads
the Normal and the Duress PIN once, refuses two equal PINs, and hashes each into an Argon2id PIN slot
with its own random salt. The two slots carry no role label and are kept in a random order. They
are held in locked memory and never written. There is no separate enrolment step and no PIN digest
in any file, so the ceremony input, the sealed set and every node configuration hold none.

**4. The ceremony socket is owner-only and goes away** (`MAN-43`). The ceremony folder is an
owner-only (`0700`) directory on tmpfs or ramfs. The socket in it is owner-only (`0600`), and both
ends refuse a peer of another user id. The guardian removes the socket when it starts serving, so
a serving guardian has no ceremony interface left.

**5. One start per configuration generation, and a failed start is not a death** (`MAN-36`,
`STO-4`). A start checks everything before it claims the configuration it was given: the sealed
manifest, the local settings, the guardian's own keys, the backend, and a bound listener. Only then
does it claim that configuration's generation, once, on the file's inode on the RAM disk. A start
refused at any step up to and including the claim leaves the guardian alive and holding its keys,
so a corrected start can follow. The listener bound by the start is the one that serves. A
configuration copy binds the same keys as the original. Before serving, only the guardian that
drew those keys can use either copy for its one start. After it starts, no copy can start a
second guardian with those keys. After it dies, no copy can bring it back. See `MAN-36` for
the start procedure.

**6. A configuration that names the old scheme is refused** (`MAN-44`). `node_key_salt`,
`node_key_ops`, `node_key_mem_kib`, `pin_normal_hash`, `pin_duress_hash` and a `[[pin_slots]]` table
are refused by name, so a configuration written for the derived-key scheme cannot be mistaken for
one written for this one.

**7. Mainnet needs an explicit pilot setting** (`MAN-14`, `OPS-41`). A guardian refuses to endorse
or start a manifest sealed for `network = "bitcoin"` unless that endorsement or start carries an
explicit pilot setting. The setting is typed with each invocation. It is not a configuration value,
so no sealed or copied file can carry it.

## What was rejected

- **Keep the preimage.** A paper preimage is a durable copy of the key. Its only use after start
  was the resurrection `ADR-0007` rejects, which is why `MAN-36` required it destroyed.
- **Keep the PIN digests in the configuration.** A digest is an offline test of a PIN against its
  role (`SEC-10`). Every copy outside a guardian was a duty to destroy, and `OPS-35`'s list of them
  grew with every artifact that held one.
- **Draw the key in one process and serve from another.** Any hand-over between the two is a file,
  a pipe or a socket carrying the key, and so a copy.

## Consequences

- There is no paper preimage and no PIN digest to destroy. `OPS-35` keeps its duty for the
  ceremony state and the residue of aborted runs.
- A guardian that dies before its start, its host's reboot included, takes its key with it. Its
  bundle and any endorsement name a key nobody holds, so the ceremony assembles again with a new
  guardian (`MAN-24`).
- Each guardian's ceremony asks for the same two PINs (until `ADR-0040`).
- `WIR-33`'s vector keeps every published output. Its preimage, salt and cost inputs are dropped,
  because no implementation derives a signing key from them; the signing secret is now its input.
