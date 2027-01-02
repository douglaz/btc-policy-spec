# One standard wait of six hours, which each vault can change

Status: accepted 2027-01-01 by the specification owner (`bps-e9sw`). It amends `ADR-0037` decision 3, which
asked for a duress delay above zero and left its length to `F78`, and it amends `MAN-7`, `MAN-27`, `MAN-29`,
`WIR-14`, `CNF-171` and `F78`. The schema revision stays `5`: no manifest, request, endorsement or
envelope field changes.

**Amended by [ADR-0040](0040-setup-through-the-coordinator.md) (2027-01-01).** `setup` writes both waits into
the vault's one configuration, where this record says every template. Nothing else changes.

Two waits protect a coerced user. The Hold gives the user time to stop a payment, and the duress delay keeps
the vault quiet after the duress PIN. Both were required and had no default, so each user had to find two
numbers. The ceremony gave no help, and the example showed 24 and 12 hours.

## Decisions

**1. A new vault waits six hours for both, unless its user says otherwise** (`MAN-27`). `hold_secs` and
`duress_delay_secs` are 21600 seconds each when the ceremony input leaves them out. One number is easy to remember
and to explain: it is the standard wait.

**2. Each can be set to its own value, per vault** (`MAN-7`). They stay two settings, node-local and outside the
manifest.

**3. The guardian still takes both from its configuration and refuses one without them** (`MAN-7`). The
ceremony writes both into every template, so a guardian shows the value that it runs with, and a file that
lost one of them does not start with a wait nobody chose.

**4. A Hold shorter than the duress delay is named, and never refused** (decided 2027-01-02, `bps-e9hd`; `MAN-29`).
`setup` shows the quiet time that is left and goes on after a typed `yes`. The floor of `SEC-37` is the smaller of the
delay and `hold_secs − epsilon_secs`: with a Hold of 120 seconds and the margin at 60 it is one minute, however long
the delay. A refusal would take a short Hold from a user who wants one and knows what it costs.

## What this costs

- The contacts of `OPS-60` learn of coins that reach the escape wallet. If the sweep goes through, help is
  called about six hours after the duress PIN, or sooner when an earlier payment shortens the quiet time. The
  owner accepted this for the default. If it does not go through, they learn nothing.
- A stolen payment can go through after six hours unless the user stops it, so it can pass while the user
  sleeps. The allowlist and the Hot caps bound it (`SEC-54`).
- A payment that the duress PIN itself submitted, if it is accepted, can bring Lockdown to its fire time less
  `epsilon_secs`, one minute under six hours at the defaults. A payment that was accepted earlier and can
  still bring Lockdown forward shortens the quiet time more (`SEC-37`, `DUR-14`).
- `max_commitment_age_secs` has to cover the Hold and `combine_slack_secs` (`MAN-9`). It has no default.

## What is not decided

Whether an alarm leaves as soon as the duress PIN is used (`F78`).

## What is proved and what is not

`S25.Figures.standardFloor` and `S25.Figures.standardAge` calculate, from the defaults of `MAN-7` and `MAN-27`, a
floor of 21540 seconds and a commitment age of at least 21780. That six hours is long enough is a judgement.

## Alternatives rejected

- **A delay of one hour with a Hold of 24.** Help comes earlier, and the user has two numbers to remember.
- **No default.** The user has to choose without a reason at hand.
