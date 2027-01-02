# On mainnet a vault is not set up with an escape wallet that one key can empty, or that has no wait

Status: accepted 2027-01-02 by the specification owner (`bps-e9rw`). It changes `ADR-0021`'s decision of 2026-10-06,
that the ceremony judges no escape descriptor, for these two properties on mainnet only. It amends `DOM-11`,
`MAN-9`, `MAN-26`, `MAN-28`, `MAN-29`, `MAN-41`, `OPS-60`, `CNF-78` and `F78`, and adds `MAN-51` and `CNF-196`. The
schema revision stays `5`: no manifest, request, endorsement or envelope field changes.

`DOM-11` asks for an escape wallet that no single key can spend and that always waits about fourteen days
(`ADR-0037`, `ADR-0038`). Until now the setup printed a warning, the same one for every wallet, and took any.
A user who made a mistake found out on the day of a coercion, when nothing could be changed any more: a
coercer who can reach the one key takes everything the vault held.

## Decisions

**1. On mainnet the setup refuses an escape wallet that one key can spend, or that can be spent without the lock
of `DOM-11`** (`MAN-51`).

**2. On a test network the setup warns, and says which of the two it is.** Tests need short waits and
simple wallets.

**3. Nothing else about the wallet is judged.** The grammar of `MAN-39` stays what it is, and the Operator chooses
the rest.

## How it is applied

These are choices of the specification, not of the owner:

- The check is one of `MAN-41`'s shared ones, so a guardian refuses such a configuration too, and offline verification and
  the commands that load a live vault refuse such a sealed set. A mainnet set sealed before this rule can fail there;
  none is known. Recovery from the cold keys does not depend on it (`OPR-12`).
- `MAN-28` now compares the keys of the escape cosigners with one another, since one key written with two
  origins would pass as two.

## What this costs

- A user who wants a simpler escape wallet on mainnet cannot set a vault up with it. That covers every wallet of a
  single key, every multisig without a lock, and every Taproot wallet: its internal key can spend alone, and the setup does
  not judge a claim that nobody holds that key.
- A wallet with a later way out for one key, such as an heir after a year, is refused as well: `DOM-11` has it for "any of its
  conditions".
- Two programs have to read a descriptor alike, so `MAN-51` fixes how.

## What is not decided

Whether a wallet that the loss of one key closes for good is refused, such as one that needs two of two keys. `DOM-11`
forbids it and the custody plan answers for it. What `F78` still lists is open too.

## What is proved and what is not

No theorem covers the check. It reads public text. It cannot see who holds a key, where it lies, or whether two
keys come from one seed (`MAN-28`).

## Alternatives rejected

- **The general warning alone.** It looks the same for a good wallet and a bad one, so it teaches the reader to skip it.
- **A list of accepted wallet shapes.** Simple to check, but it refuses sound wallets that nobody thought of.
