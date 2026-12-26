# Supervise long chain scans

Status: accepted 2026-12-25. Decision recorded in `bps-ke584`.

A total RPC deadline repeatedly defeated operations whose work exceeded it. On a guardian,
Automatic Escape can be unavailable until the first inventory finishes. Serving and chain
readiness are separate observations in `API-19`. `ADR-0035` amends decision 2 for a
guardian's inactive scan anchor.

## Decision

1. Give long work its own supervisor and result connection. `WTC-4` requires "no total deadline,
   retaining the original connection until the complete reply or a transport failure". The stall
   timer measures observable advance. Its window grows across retries so a coarse percentage
   cannot impose a permanent limit.
2. Keep completed work. `WTC-6` requires publication "at the scan's own `(height, hash)`"
   and applies later blocks by delta walks. In `ADR-0024` decisions 4, 5 and 6, the marker remains
   tied to the settled block and the birthday can only move earlier. An active marker is one
   condition of wallet use. Registration and history are separate stages, with checked
   durable range progress before the marker, under `WTC-7` and `WTC-8`. Decision 9's retry
   trigger is amended. `WTC-9` requires the wallet job to "resume from the same scan and durable
   import progress while that evidence is valid".
3. Publish chain readiness from the cache refresher. `API-20` says that `vault_chain_sync`
   "uses only the cache refresher's own chain observations, clock and scan state". The fire-time
   authority remains `WTC-5`. No theorem carries the availability or status projection.
4. The Operator program follows the same rule. `OPR-82` keeps a complete scan "while that block is on
   the active chain" and walks the later blocks into it. The per-coin evidence stays in one short
   bracket at the tip the walk reached, so the inventory, the pending change and every coin read still
   share one tip, as `ADR-0012` requires when it says "at the scan's tip". The limit of three
   brackets now counts brackets at one tip. A total of three was reasonable while each bracket cost a
   scan. Once the scan is kept, it would only throw away that scan because blocks arrived. Counted
   per tip, it still stops a backend whose replies never agree. The budgets of `OPR-84` apply to
   each bracket for the same reason.
5. The Operator program is a command and holds no cache, so its scan has no use once nobody waits for
   it. An interrupted command ends (`OPR-50`). Core finishes the lost scan, and a later run waits for it.

## Rejected

- A larger fixed deadline. It moves the failure to larger wallets and slower backends.
- Closing the result connection after starting the scan. Core retains the operation and the
  original connection is where it returns the inventory.
- Treating descriptor presence or a progress percentage as completion. Core installs the
  descriptor before the rescan completes. History and the active chain must be proved.
- Reading walked blocks at `getblock` verbosity 3, as a node does. That reply can exceed the
  Operator's 16 MiB cap on a valid block, and one such block would end the run and lose its scan.
  Matching spends by outpoint needs no prevouts.
- An unlimited number of brackets. A backend that reports movement without a new tip would loop.
- Keeping the Operator's scan worker and connection alive after the person leaves.
- Retrying by aborting the scan reported by global status. Core does not identify its owner.
