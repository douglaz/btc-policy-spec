# The decisions this specification is built on

They live in `docs/adr/`, and each records what was rejected. `0001`–`0017` are numbered as the
reference project numbered them; the first eleven are short decision records from July 2026, and
`0012` consolidates and supersedes earlier design decisions and is the one to read for their
rationale. From `0018` the numbering continues here, for decisions this specification set made on
its own. The numbered
requirements own the current implementation contract; ADRs preserve decisions and rejected
alternatives. An imported ADR's historical implementation instructions do not override those
requirements. For wire-shape precedence, see the introduction to `08-wire-contract.md`.

| ADR | Decision |
|---|---|
| `0001` | Vault nodes are the watchtower; recognition is by validation, not co-signing (revised by `0012`) |
| `0002` | Alerts are pulled by the coordinator, never pushed |
| `0003` | The key-independence matrix; escape ⊥ user is load-bearing for the entire duress guarantee |
| `0004` | The Hold: an off-chain unvault period; the escape sweep is the implicit cancel (signing shape revised by `0012`) |
| `0005` | Nodes are sealed after setup: no admin path, no reset, no upgrade in place |
| `0006` | The 10% fee cap is a bug guard, not a security control (refresh excepted) |
| `0007` | A rebooted node is a dead node; everything runs from tmpfs |
| `0008` | Duress PINs and Lockdown (mechanism consolidated into `0012`) |
| `0009` | No correlation class may reach quorum (waived for rollout stages 2–5 by `0015`) |
| `0010` | The coordinator is a relay; nodes assemble and broadcast (consolidated into `0012`) |
| `0011` | The node-to-node channel carries signatures and assembly, never policy |
| `0012` | **Model B**: node-assembled spends, the two-track duress machine, Carrier clock authority, the accepted residuals and their design rationale (silence scope amended by `0030`) |
| `0013` | Schema decisions and links to the current owners: descriptor template, requests, transaction classes, manifest, config, refresh bounds, the PIN budget |
| `0014` | The Hot budget: a per-transaction cap and a rolling-window velocity cap, manifest-sealed |
| `0015` | Rollout funding caps, and a test-only waiver of `0009` for stages 2–5 |
| `0016` | The escape fee ladder is sealed per vault and opt-in, default zero (ladder removed by `0030`) |
| `0017` | One external human review, at rollout stage 9, gating the lift of the dust caps |
| `0018` | The refresh bounds are sealed at schema revision 4; the PIN attempt budget is not |
| `0019` | Refresh age is read from the chain by median-time-past. A node keeps no refresh-age log. |
| `0020` | Every confirmed duress Escape is selected and gated on its own; the sweep never picks one |
| `0021` | The compromise-and-loss matrix (`SEC-54`): five outcome words, and the cases the set does not defend |
| `0022` | The escape class is pin-less: the claw-back is one request, no vault change, and the two-leg shape goes (claw-back removed by `0030`) |
| `0023` | A formalized clause lives in Lean under `tools/formal/`, the Markdown renders it, and a proof is never conformance; the copies gate compares every inline figure to what the declaration emits |
| `0024` | The wallet import settles ten blocks below the cold scan, a cost setting and not a finality assumption; the scan and the walk above it are one result |
| `0025` | A claim gets a Lean model when it ranges over executions, its failure costs something, it is about this set's own rules, and it has a control that fails |
| `0026` | A time ratchet, a clamped `T`, a one-way release and a HotClock Hold close the clock family |
| `0027` | `SPN-41`'s removal runs on an armed node only, and the pending log keeps its entry |
| `0028` | Only duress-bit records start `T`, and only hot spends still in play cap it |
| `0029` | The descriptor backup carries the network; readers without a manifest take it from there and check the backend's chain identity |
| `0030` | **Protocol v2**, schema revision 5: one Escape with CPFP and no fee ladder, no claw-back, two-tier silence, a canonical recovery lock, and one formal layer |
| `0031` | Multi-host transport over mutual TLS 1.3, authenticated read surfaces, a default export window, and the escape-wallet custodian's session |
| `0032` | A guardian is one process from its ceremony to its death: a drawn key and PINs held in memory only |
| `0033` | The routable TLS, read-credential and escape-operator profiles (`F74`), a ceremony that seals public files only, and the operator kit's command surface |
| [`0034`](adr/0034-supervise-long-chain-scans.md) | Long scan supervision, wallet history checkpoints, Automatic Escape chain readiness, and an Operator scan carried forward to the tip |
| [`0035`](adr/0035-large-network-chain-observations.md) | Named fire-time observations, bounded watchtower startup and cache disconnect |
| [`0036`](adr/0036-hardware-signers-through-wallet-policies.md) | Hardware signers for new vaults through BIP-388: a guardian signs with the child of a drawn parent, an optional wallet policy file joins the sealed set, and the screen shows outputs, not the pair |
| [`0037`](adr/0037-distributed-escape-custody.md) | The escape wallet is multisig in distributed custody that the Operator alone cannot complete; no escape operator on mainnet; a duress delay above zero |
| [`0038`](adr/0038-escape-lock-keys-and-alarm.md) | Every way to spend the escape wallet waits fourteen days; any two of three keys, in different places and none at home; an alarm outside the home that does not pass through the coordinator |
| [`0039`](adr/0039-one-standard-wait-of-six-hours.md) | The Hold and the duress delay are six hours each in a new vault, and its Operator can set each one; a Hold shorter than the delay is named and never refused |
| [`0040`](adr/0040-setup-through-the-coordinator.md) | A vault is set up over the guardians' own interface from the coordinator, which sends the configuration and both PINs; no file goes between machines |
| [`0041`](adr/0041-mainnet-refuses-a-weak-escape-wallet.md) | On mainnet the setup refuses an escape wallet that one key can spend or that has no wait of fourteen days; on a test network it warns |

**Read `ADR-0012` before `05-duress-and-lockdown.md`**, and read its "Accepted residuals" section
before treating any silence or theft claim as settled.
