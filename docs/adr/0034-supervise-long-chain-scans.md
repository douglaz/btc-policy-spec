# Supervise long chain scans

Status: accepted 2026-12-25. Decision recorded in `bps-ke584`.

A total RPC deadline repeatedly defeated operations whose work exceeded it. On a guardian,
Automatic Escape can be unavailable until the first inventory finishes. Serving and chain
readiness are separate observations in `API-19`.

## Decision

1. Give long work its own supervisor and result connection. `WTC-4` requires "no total deadline,
   retaining the original connection until the complete reply or a transport failure". The stall
   timer measures observable advance. Its window grows across retries so a coarse percentage
   cannot impose a permanent limit. `OPR-50` applies the same supervision within the Operator
   program's existing inventory checks.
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

## Rejected

- A larger fixed deadline. It moves the failure to larger wallets and slower backends.
- Closing the result connection after starting the scan. Core retains the operation and the
  original connection is where it returns the inventory.
- Treating descriptor presence or a progress percentage as completion. Core installs the
  descriptor before the rescan completes. History and the active chain must be proved.
- Retrying by aborting the scan reported by global status. Core does not identify its owner.
