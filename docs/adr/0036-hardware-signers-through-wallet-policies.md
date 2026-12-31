# New vaults may have hardware signers through BIP-388 wallet policies

Status: accepted 2026-12-30 by the specification owner (`bps-q3hw`). It changes `ADR-0032` decision 2
and `ADR-0033` decision 7 and no other decision of either, and it corrects a premise of `ADR-0003`.
`ADR-0015` is unchanged: hardware signing still gates the lift of the caps. It amends `MAN-16`,
`MAN-17`, `MAN-26`–`MAN-28`, `MAN-31`, `MAN-33`, `MAN-41`, `CHN-23`, `WIR-13`, `WIR-14`, `WIR-33`,
`OPR-10`, `OPR-20`, `OPR-24`, `OPR-31`, `OPR-42`, `OPR-45`, `OPR-46`, `OPR-56`, `OPR-57`, `OPR-65`,
`OPR-72`, `OPR-73`, `OPR-92`, `STO-11`, `OPS-23`, `OPS-24`, `OPS-26`, `OPS-68` and `SEC-43`, and adds
`MAN-47`, `MAN-48`, `WIR-44`, `OPR-94`, `SEC-55` and `OPS-76`. The schema revision stays `5`: neither
`MAN-2`'s nor `MAN-6`'s preimage changes.

The set demanded a hardware user key before the caps are lifted, and no hardware wallet could be used.
The devices that take a script like `CHN-1`'s take it as a BIP-388 wallet policy, in which every key is an
extended key with two branches, and they refuse plain keys. The vault's keys are plain by `CHN-3`, and the
guardians' were drawn as plain scalars, so no extended form of them exists. `OPR-31` once said "MUST show
the destination, the amount, and that a mandatory Escape is co-signed", and no device that reviews one
PSBT at a time can show the last.

A test on simulators of two devices, with test keys on regtest, registered vaults whose every key is a
`/0/0` child, compared their address, and signed Hot, Escape, Refresh and Recovery. Bitcoin Core
confirmed each. The decisions below rest on what it found.

## Decisions

**1. A guardian draws a parent, and signs with its child** (`MAN-16`, `MAN-17`; amends `ADR-0032`
decision 2). The 32 drawn bytes are the parent secret; the signing key is its
unhardened `/0/0` child under one public constant chain code. The bundle adds the parent public key.
Every guardian does this, with the option or without, because the key is drawn before the ceremony input
exists and one derivation has no mode. The rest of that decision stands: the randomness, the locked
memory, the channel key and the rule that nothing is written.

**2. The option belongs to the ceremony, is asked for by name, and is all or nothing** (`MAN-47`). The
user key and the recovery keys come as extended keys with origin, on accounts used for nothing else and
devices of their own; every guardian entry adds its parent public key. The descriptor, the script and
`wallet_id` are those of the same definite keys without the option.

**3. One optional file joins the sealed set** (`MAN-48`, `MAN-33`; extends `ADR-0033` decision 7).
`wallet-policy.json` holds the descriptor template and the keys in canonical bytes, and everyone who
relies on it derives every child and compares it with the sealed descriptor. It is public, so the
set still holds no secret. No endorsement covers it, because the comparison needs no trust in whoever
wrote it.

**4. The template uses `/**`** (`MAN-48`). The vault is index 0 of the first branch, so a device shows
the return to the vault instead of hiding it.

**5. The plans name the signing keys, and the wire does not** (`OPR-94`, `OPR-46`). A device needs the
derivation field of its own key and no other. The fields carry no authority and are stripped before a
request is sent.

**6. The device shows every external output; the pair is enforced elsewhere** (`OPR-31`, `CHN-23`,
`OPR-20`). The user reads two reviews and compares the Escape's address with their own written record.
The validator that needs no key becomes a duty before a hardware signer, because it is the only step
before the signature that sees both members and every output. A device that blind-signs stays forbidden.

**7. The hidden second branch is an accepted residual** (`SEC-55`, `OPR-73`). Guardians refuse such an
output. In a Recovery only the holder's own reading of the file does.

**8. The device's address is compared before the first deposit** (`OPR-57`), with an address computed on
a machine other than the coordinator.

**9. Sealed vaults rotate, at a time of the Operator's choosing** (`MAN-47`), **and real devices come
before real money** (`OPS-76`). No gate of the ladder moves, and the set names no device.

## What is proved and what is not

- No theorem carries any of this. The formal layer has no BIP-32, no descriptor text, no file and no
  device; its one figure for `MAN-16`, 32 bytes, is unchanged. No theorem changes and none is weaker.
- `WIR-33` and `WIR-44` fix the derivations and the whole of two vaults as bytes, and the gate recomputes
  them.
- That another extended key with the same `/0/0` child cannot be found, and that the address commits to
  the script, rest on HMAC-SHA512, SHA-256 and the discrete logarithm on secp256k1.
- The test ran on simulators, one of which confirms every screen by itself. No person used a device.
- It did not try a guardian that receives a device-signed request, which is why decision 5 leaves the
  request as it is today; a device on `backup challenge`; or a hidden output beyond index 0. *(2026-12-31: two
  simulators have since hidden one at index 7, `SEC-55`.)*
- That other devices accept the made-up origin of a guardian's key is read from their documents.

## Consequences

- `WIR-33`'s vector keeps its secret, now the parent's, and changes in the signing and channel keys
  derived from it; `WIR-13`'s bundle is now that guardian's. No other published digest depends on how a guardian gets its key.
- Whoever takes a guardian's signing key can compute its parent (`MAN-17`). The parent does nothing else.
- Who holds the policy file knows the master fingerprint and account of each person's device.
- A Recovery with devices needs one more public file (`OPS-23`). A Recovery with software signers needs
  what it needed before.
- An implementation without the option still conforms. It refuses the option's input members, and it
  refuses at backup verification a sealed set that carries the file (`MAN-33`).

## Alternatives rejected

- **A drawn chain code for each guardian.** It would be a second value to publish and to lose, and it
  protects nothing: it must be public for the policy. With the constant, one 33-byte key gives the whole
  extended key, as BIP-328 does for its synthetic keys.
- **Extended keys for the user and the recovery keys only.** The tested devices refuse a policy with any
  plain key.
- **Firmware of our own.** It could check the pair and name the Escape. It is a second project that holds
  the key, with its own review and supply chain, and loading it may weaken the device.
- **`/<1;0>/*`.** The vault becomes the change address, and both devices then hid the return output.
- **The file beside the sealed set.** Offline verification would not check it and backups would not
  carry it, and the first to miss it would be a holder in a Recovery.
- **Derivation fields for every key.** No device needs another's, and each costs bytes in every input.
- **Asking the screen for the pair.** No device meets it, so the rule could only be broken or block
  hardware signing.
