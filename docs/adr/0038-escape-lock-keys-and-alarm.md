# Fourteen days, any two of three keys, and an alarm outside the home

**Whether the ceremony refuses a wallet was decided afterwards, by
[ADR-0041](0041-mainnet-refuses-a-weak-escape-wallet.md) (2027-01-02):** on mainnet it refuses one that breaks the lock of
decision 1 or that one key can spend.

**The length of the duress delay was decided afterwards, by [ADR-0039](0039-one-standard-wait-of-six-hours.md)
(2027-01-01).** Its relation to the Hold is still open.

Status: accepted 2027-01-01 by the specification owner (`bps-e9tl`). It amends `ADR-0037` decision 1,
which left these points to `F78`, and changes none of its other decisions. It amends `DOM-11`, `MAN-26`'s warning,
`OPS-33`, `OPS-60`, `SEC-54` row 10, `CNF-131` and `F78`. The schema revision stays `5`: no manifest, request,
endorsement or envelope field changes.

`ADR-0037` asked that the Operator alone cannot bring together enough escape keys. The first way to get
that, a second person at each site who can refuse, was judged too hard for most users. Without that
person one user can visit two sites, and a coercer can go along. So the wait has to be in the coins and
not in the keys.

## Decisions

**1. Every way to spend the escape wallet waits fourteen days** (`DOM-11`). The lock is a relative one of
Bitcoin's own, in every spending condition of the descriptor, and counts for each coin from its own
confirmation: 2,016 blocks. That is about fourteen days, and a little less while blocks come faster than one in ten
minutes. Who wants the time itself takes BIP68's unit of time instead. No key and no set of keys shortens it.

**2. Any two of three keys spend, each key in a different place and none at the user's home** (`DOM-11`,
`OPS-60`). One key can be lost, and one stolen key moves nothing. A site should have controls of its own,
such as a bank's safe deposit box or a vault company that checks identity and has opening hours. A
relative's house is weaker.

**3. Somebody outside the home is alarmed when coins reach the escape wallet** (`OPS-60`). Two contacts,
or one contact and a monitoring company, who call the police without calling the user first. The
alarm does not pass through the coordinator, because whoever controls that machine can silence it.

With these, what protects the coins after a sweep is no longer that the user cannot reach the keys. It is
that nobody can move the coins before the lock ends, and that help is called in the meantime.

## What this costs

- Every planned move through the escape wallet takes two weeks as well, a rotation that leaves through
  the duress PIN included (`F71`).
- Nobody can raise the fee of a stuck Escape from the escape wallet: a coin under a relative lock cannot be
  spent before it confirms. The Escape's own fee carries it (`SEC-38`), as `ADR-0037` already has it.
- The alarm comes when the coins move, so a long `duress_delay_secs` delays the help too.
- The lock buys time. It keeps nobody safe by itself: a coercer may give up, or hold people longer.

## What is not decided

`F78` lists it: the length of the duress delay and its relation to the Hold, what the contacts do and how
a planned move is announced to them, and whether the ceremony refuses a wallet that breaks decisions 1
and 2. Until the last is decided the custody plan has to meet them and no program checks them.
No program of this set watches the escape wallet's addresses without the coordinator either.

## What is proved and what is not

No theorem covers these decisions. That the lock holds is Bitcoin's consensus rule for a relative lock.
Where the keys are and what the contacts do is outside every program.

## Alternatives rejected

- **A second person at each site who can refuse.** Too hard for most users.
- **Seven days.** The shortest that was considered. It leaves less time for help to arrive.
- **An absolute lock.** It ends on a date, so it gives no wait to coins that arrive after it.
