# A vault is set up through the coordinator, without files

Status: accepted 2027-01-01 by the specification owner (`bps-s4pc`). It amends `ADR-0032` decisions 1, 3, 4 and
5, `ADR-0033` decisions 2, 3, 4, 7, 10 and 11, and the wording of `ADR-0039` decision 3. It rewrites `MAN-7`,
`MAN-8`, `MAN-11`, `MAN-14`, `MAN-15`, `MAN-17`, `MAN-20`, `MAN-24`–`MAN-33`, `MAN-35`–`MAN-38`,
`MAN-40`–`MAN-46`, `MAN-48`, `WIR-13`–`WIR-16`, `OPR-80`, `OPR-89`, `OPS-21`, `OPS-35`, `SEC-44` and `STO-5`,
amends `API-1`, `API-2`, `API-19`, `API-26`, `WTC-3`, `SEC-42` and `DOM-23`, adds `MAN-49`, `MAN-50` and
`WIR-45`–`WIR-47`, and withdraws `STO-3` and `STO-4`. The schema revision stays `5`: no manifest, endorsement,
request or envelope preimage changes, and no published digest of them changes.

Until now a vault was set up with files. Each guardian wrote its public keys into a folder, a person carried
them to the coordinator, the coordinator wrote one template per guardian, and a person carried each back, filled
in secrets by hand, and carried the endorsement over again. Both PINs were typed at every guardian: ten entries
on five machines for a vault of five. The owner asked why, since the coordinator already speaks to every
guardian over their interface.

## Decisions

**1. The setup runs through the coordinator, over the guardians' own listener** (`MAN-24`, `MAN-43`, `WIR-46`).
A guardian is started with the values that belong to its host and shows a pairing code. The Operator gives the
codes to the coordinator, whose one command `setup` does the rest: it pairs, sends the whole configuration,
collects the endorsements, sends the PINs, writes the sealed set, and starts all the guardians. No person copies
a file or fills one in.

**2. The configuration is one text for the whole vault** (`MAN-7`, `MAN-35`, `WIR-15`). What differs between
guardians, an address and the credential of its own Bitcoin Core, is given to each on its own host (`MAN-25`),
and so is the escape operator's credential on a test network, which `OPS-60` keeps from the coordinator. The
credential of Bitcoin Core never goes to the coordinator either: one machine would then reach every guardian's
view of the chain.

**3. The PINs are typed once, at the coordinator** (`MAN-20`). They stay in locked memory, travel over the setup
interface under TLS, and each guardian hashes them as before. The PIN of a payment already takes this path
(`DOM-4`).

**4. Both ends know each other before a secret is sent** (`MAN-49`, `WIR-45`). The pairing code carries the
guardian's TLS key and a one-time secret. The guardian is bound to the coordinator auth key that paired it, for
its whole life, and hears nobody else. The setup interface uses TLS on a loopback endpoint too, since it carries
PINs.

**5. A guardian reads and writes no file** (`STO-5`, `MAN-15`). The configuration's file is gone, and with it
the check of its filesystem and the two marks on it. They guarded against a second start from the same file, and
nothing starts from a file now.

**6. The guardians start together or not at all** (`MAN-36`). Each first prepares, which checks everything, and
answers that it is ready. Only when all are ready does the coordinator start them. An attempt number keeps two
attempts with different PINs apart, and `/healthz` gives its hash in place of `generation_claimed`, which said
nothing any more.

**7. Each guardian shows what it was given and a check code** (`MAN-50`). The Operator reads the values at one
guardian and compares a short code at all of them before typing the PINs. That order also finds a pairing code
that somebody replaced on its way, before that somebody gets a PIN.

## What this costs

- **An infected coordinator at the setup learns both PINs**, and can give the guardians other ones (`SEC-42`).
  Before, it learned a PIN only when one was used, which for the Duress PIN is the day it matters. Cleaning it
  later does not help. The answer is a freshly installed machine for the setup, and a new vault when in doubt.
  `MAN-37` already trusted the ceremony.
- **A replaced pairing code would give the PINs away.** Whoever can change what the Operator carries from a
  guardian's screen to the coordinator can name a guardian of their own. Only the comparison before the PINs
  finds it (`MAN-49`).
- **A guardian's port answers strangers for some minutes** before it serves. They can hold its connections and delay the
  setup, and can do nothing else without the code's secret (`MAN-43`).
- **The check code is short.** A coordinator that prepares for it can make two configurations with the same code
  for about 2^40 hashes. It is for mistakes, and the screens show the values in full.
- **Nobody can add the configuration to a guardian later.** A failure after the first start ends the whole
  setup. No money is there yet.

## What is proved and what is not

Nothing here is in the formal model, which starts at a sealed vault whose guardians hold their PINs. That a
guardian starts once, and that nobody can copy one, stay premises and are not theorems (`MAN-36`). The vectors
of `WIR-47` fix the bytes of the pairing code, the configuration, the check code and the binding.

## Alternatives rejected

- **Files, with a program that copies them.** It keeps every duty to protect and destroy a copy, and saves only typing.
- **The PINs typed at each guardian.** It keeps them from a coordinator that is infected only at the setup. That
  coordinator hears the Normal PIN at the first payment all the same. The price was ten entries on five machines, each
  a chance for guardians that disagree about a PIN.
- **The PINs in the configuration.** A configuration is shown on screens and kept with the sealed set. They are
  sent apart from it.
- **A confirmation typed at every guardian before it starts.** It would put a keyboard back on five machines.
  The check code gives the same comparison, confirmed once at the coordinator.
- **Bitcoin Core's credentials through the coordinator.** See decision 2.
