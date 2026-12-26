# Bound the chain work of a guardian on a large network

Status: accepted 2026-12-26. Recorded in `bps-sfrx7`, `bps-5q1tk` and `bps-owt6t`.

A 3-of-5 regtest federation had 60 seconds from `T` to place an Escape in the mempool.
At about 50,000 residents and five unrelated arrivals a second, one implementation
took 51.4 seconds and the other missed the window. At about 150,000 both missed.
There was one run per condition and no retirement certificate in those runs.
At 150,000 residents, reading the entire pool with sequence took about 0.55 seconds.

## Decisions

1. Compare named observations. `WTC-10` requires "the tips and the complete keyed observations
   agree". It owns the sampling limit. `DUR-29` makes the comparison fresh at authority
   boundaries. `WTC-15` treats the standalone fee requirement as a fresh input to each check.
   A retirement certificate proves a chain prefix and can finish while that prefix is extended.
2. Start the watchtower near the captured startup tip. Amend `ADR-0024` decision 7's genesis
   reset. `WTC-13` owns the startup and reset heights and says "There is no earlier backfill."
   A guardian watches its one process lifetime. The trusted ceremony precedes funding.
3. Undo a bounded disconnected suffix using the blocks and their input prevouts. Amend
   `ADR-0024` decision 8's delta starting point and `ADR-0034` decision 2's handling of an
   inactive scan anchor. Reuse a recoverable scan for the cache and require an active cold
   scan for wallet work or a latch awaiting cold publication. Bitcoin Core 31.1 regtest
   returned a disconnected block by hash with its original input prevouts.

## Rejected

- A global mempool sequence or full pool read. An unrelated arrival could close the window,
  and each full read grows with the unrelated pool.
- Equality of standalone fee readings. Movement is grounds to evaluate the fee again.
- A linked retirement scan tied to a mempool reading or the latest tip throughout. Unrelated
  traffic or a new block would discard an otherwise usable chain prefix.
- A genesis watch scan. Alerting on a new theft would wait for the historical chain.
- Per-block inventory copies. Their space grows with inventory and they cannot recover a
  scan's own first block.
- Using a recovered scan as wallet import evidence. Wallet coverage needs the linked import
  range from its own settled block under `WTC-7`.
