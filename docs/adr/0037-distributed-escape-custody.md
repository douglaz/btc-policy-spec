# Distributed escape custody, no escape operator on mainnet, and a duress delay above zero

**The setup's part was decided afterwards, by [ADR-0041](0041-mainnet-refuses-a-weak-escape-wallet.md) (2027-01-02):** on
mainnet it refuses an escape wallet that one key can spend.

**Decision 1 amended by [ADR-0038](0038-escape-lock-keys-and-alarm.md) (2027-01-01).** A lock of fourteen days on
every way to spend replaces the demand that the Operator alone cannot collect two keys, and the number of
keys, their places and the alarm are decided there.

**Decision 3 amended by [ADR-0039](0039-one-standard-wait-of-six-hours.md) (2027-01-01).** The ceremony has a default
of six hours for the duress delay. It stays above zero, and a guardian still refuses a configuration without it.

Status: accepted 2027-01-01 by the specification owner (`bps-e7cu`). It amends the escape custody of
`ADR-0021` (the decision of 2026-10-05 and the row-10 decision), limits `ADR-0031` decision 5 to test
networks, and withdraws the sentence of `ADR-0012` that allows a `duress_delay_secs` of `0`. It changes no
other decision of the three. It amends `DOM-11`, `MAN-7`, `MAN-9`, `MAN-26`, `MAN-42`, `WIR-15`, `SEC-34`,
`SEC-38`, `SEC-54`, `OPS-33`, `OPS-60`, `OPR-38`, `OPR-92`, `CNF-131`, `CNF-157` and `CNF-171`, and opens `F78`. The schema revision stays
`5`: no manifest, request, endorsement or envelope field changes.

The duress PIN sends the coins to the escape wallet while the coercer may still hold the user. The set
asked only that the coercer cannot reach the keys of that wallet "within the sweep's window", which is
minutes, and it accepted a wallet with one key. A coercer who waits, or who takes the user to the key,
then gets everything. So the sweep protected the coins for as long as it ran, and no longer.

## Decisions

**1. Distributed multisig custody is required** (`DOM-11`, `OPS-60`, `OPS-33`; amends `ADR-0021`). No single
key can spend, and the Operator alone cannot bring together a set of keys that can, even over several days.
The user has to be unable to do it, because whatever the user can do, a coercer can have done.

**2. No escape operator on mainnet** (`MAN-42`, `MAN-9`; limits `ADR-0031` decision 5). The child of
`OPR-86` is signed within minutes of the export, by a program that reaches enough escape keys to spend.
That is the opposite of decision 1. The mechanism stays specified for test networks.

**3. The duress delay is set by hand and above zero** (`MAN-7`, `MAN-9`; amends `ADR-0012`). With the former
default of `0` the vault locked at the holder decision, a few seconds after the PIN, in front of the
coercer, and every observer could tell which PIN it had been. Above zero is a rule and not yet a
protection: the delay counts from the arrival of the PIN, so one that is shorter than the holder decision
takes is over when the node arms. How long it has to be is `F78`'s.

## What this costs

- The Escape's own fee is all that carries it. If the market rises above that fee, the vault locks as
  before and the coins wait for Recovery, unless the market falls again while the fire window is open or
  some mempool already holds the Escape (`SEC-38`). Only the sealed `escape_feerate_floor` prices an Escape above the quote of its day (`OPR-38`).
- On mainnet the composer makes no CPFP Escape, because nothing there would pay for its child (`OPR-38`).
- The coverage of `CHN-21` limits how much fee an Escape can carry, so a small vault cannot afford an Escape
  at high rates and cannot compose a request at all then. The helper transaction was the way around that.
- To use the coins after a sweep the Operator has to get enough sites to agree. That is the purpose, and it
  applies to every rotation that leaves through the duress PIN (`F71`).

## What is not decided

`F78` lists it: the number of sites and keys, the rule at a site, the length of the delay, and whether the
ceremony refuses a wallet from which one key can spend. The decision of 2026-10-06 that the ceremony judges
no descriptor stands until then, so the custody rule is the plan's to meet and no program checks it.

## What is proved and what is not

`S25.Policy.valid` refuses a zero delay, and an exhibit runs it at the boundary. No theorem carries that a
coercer fails to reach the keys: the formal layer has no person and no place. That the delay is long
enough for anything is not claimed.

## Alternatives rejected

- **Keep single-sig with a warning.** The warning was there, and the wallet still ends the protection.
- **Keys far apart as the only measure.** The coercer can wait for the journey.
- **Keep the escape operator with one online key that only raises fees.** An Escape "MUST pay
  every destination output to the escape descriptor" (`CHN-14`), so whoever can spend one of them to raise
  the fee can spend all.
