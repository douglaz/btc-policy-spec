# 15 — Conformance checklist

What an implementation must demonstrate before it holds funds. Each item names the requirement it
proves and is written so it can become a test. The reference implementation's launch gate once ran
red for dozens of consecutive runs while work merged on the assumption it was watching (`DEF-16`);
treat any unchecked box below as that same green check.

Items marked *(reference: …)* name the reference implementation's test or harness scenario that
demonstrates the property, so a reimplementer knows what shape of evidence has been accepted
before. They are pointers, not the requirement.

## Build and gate

- [ ] **CNF-1** The implementation builds from a clean checkout with pinned dependencies and no
      network-dependent manual step, and CI asserts the committed lockfiles are current BEFORE
      entering the build environment. (`OPS-48`)
- [ ] **CNF-2** The declared lint gate passes at warnings-as-errors on the declared source.
      (`OPS-46`)
- [ ] **CNF-3** The test suite and every gate below fail when a safety property is deliberately
      broken — verified against an injected regression that turns the gate red and names itself,
      and repeated in CI rather than remembered. (`DEF-16`, `DEF-15`)
- [ ] **CNF-4** No gate has been loosened, ignored or marked flaky to make it green; a red that
      cannot be explained is an open finding, not a tolerance; a scenario whose timing depends
      on machine speed derives its windows from measurement, never from a constant. (`DEF-16`)

## On-chain contract

- [ ] **CNF-5** The template parser refuses each malformed shape of `CHN-8` with its distinct
      error: not `wsh`, not `or_i`, wrong branch forms, an `older` that is height-based
      (`older(30375)` by name) or differs from the sealed `recovery_timelock`, recovery not
      2-of-3, any ranged key, any duplicate key, `t < 2`, `n ≠ 2t − 1`, `n > 15` — the last
      three at `setup` and at a guardian's endorsement alike. (`CHN-1`–`CHN-5`)
- [ ] **CNF-6** The default `4224679 = 30375 | (1 << 22)` is a time-based relative lock of 180
      days; a vault sealed with another time-based value parses and a Recovery spend sets
      exactly the sealed value as `nSequence`; `0xffffffff` fails to satisfy the branch.
      (`CHN-4`, `CHN-10`, `OPR-78`)
- [ ] **CNF-168** The lock parser accepts exactly `CHN-4`'s canonical values. `4194305`, `4224679` and
      `4259839` pass. `4194304` (zero units), `30375` (bit 22 clear), `4259840` (above the unit
      field) and `2151708327` (the default with bit 31 set) are refused, with the same verdict at
      `setup`, offline verification, live-vault construction and a guardian's endorsement and
      preparation. Wherever a
      manifest is in hand, a descriptor whose `older` argument differs from `recovery_timelock` is
      refused. The cold path still reads an older artifact's lock with that artifact's own parser.
      An implementation that tests only bit 22, or masks the value before checking it, fails.
      (`CHN-4`, `MAN-31`, `OPR-13`, `OPR-78`, `OPS-31`)
- [ ] **CNF-7** Canonical node order is lexicographic over the key expression, `node_id` is the
      position, and startup refuses a duplicate id, a gap, an out-of-range id, and a signing key
      that is not the canonical key at its id. (`CHN-7`, `MAN-11`)
- [ ] **CNF-8** `wallet_id` is the single SHA-256 of the checksummed canonical descriptor
      string, identical on coordinator and node. (`CHN-6`)
- [ ] **CNF-9** The commitment encoding is injective over every field including input and
      output ORDER, big-endian, with txids in internal byte order; two transactions differing
      only in `nVersion`, `nLockTime` or one input's `nSequence` get distinct ids. (`CHN-24`,
      `CHN-25`) *(reference: `prop_commitment_binding`)*
- [ ] **CNF-10** `commitment_id` is the untagged SHA-256 of that encoding as 64 lowercase hex,
      and the replay log uses it as primary lookup with the complete matching keys, never the
      outpoint set. (`CHN-26`, `CHN-27`, `SPN-23`)
- [ ] **CNF-11** A user signature with any sighash type but `SIGHASH_ALL` is `BAD_SIGHASH`; a
      missing or non-verifying one is `USER_SIG_INVALID`; verification is against the node's own
      recomputed P2WSH sighash over the whole witness script. A Spend whose input has no
      `witness_utxo` is `USER_SIG_INVALID` too, also when its signature was made over the amount zero
      or an empty script, and it commits no history and leaves no replay entry. With a missing
      `witness_utxo` on one input and another sighash type on the same or a later one, the answer is
      `BAD_SIGHASH`. (`CHN-11`, `CHN-12`,
      `SPN-24`, `SPN-26`)
- [ ] **CNF-12** Mutation properties are checked separately at their owning boundaries:
      a single-field mutation of the commitment preimage changes the commitment id; changing
      coordinator-authenticated PSBT bytes invalidates the original coordinator signature; and
      changing a transaction field covered by the user's `SIGHASH_ALL` signature is still
      refused after the coordinator re-signs. Input/output order, outpoints, output values and
      scripts, version, locktime and sequences are included. Witness/signature metadata is not
      a commitment field: adding a valid partial preserves the commitment, while invalid user
      signatures and witness-bearing signer PSBTs are refused at their respective validation
      boundaries. (`CHN-11`, `CHN-12`, `CHN-22`, `CHN-25`, `SPN-7`, `WIR-21`)
      *(reference: `prop_mutation`; additional witness/metadata cases require separate evidence)*
- [ ] **CNF-101** A correctly priced 3-of-5 transaction with valid shorter DER signatures
      finalizes below its maximum vsize and is accepted at the unchanged absolute fee. A wrong
      shape estimate or finalized size above the recomputed maximum is refused. (`CHN-13`,
      `CHN-20`)

- [ ] **CNF-102** The node-key vector reproduces the parent public key, the signing key and the
      `NCH-4` channel key from its parent secret. A drawn scalar of zero or of at least the group
      order is drawn again, never reduced or hashed. With the HMAC replaced by one whose left half is
      the group order, or makes the child key zero, at either step, the guardian draws a new parent
      secret and does not take another child number. The published bundle has exactly its three
      members, and a memory probe of the guardian after it shows its pairing code finds neither the parent
      secret nor the first step's child key. (`MAN-16`, `MAN-17`, `STO-11`, `WIR-13`, `WIR-33`)
- [ ] **CNF-103** Canonical descriptor fixtures reproduce lexical and alias normalization,
      checksums, hardened paths and ordered multipath; equivalent accepted spellings yield the
      same manifest bytes, and unsupported grammar is refused. An otherwise valid descriptor at
      `MAN-39`'s depth limit passes and one a level deeper fails. Exercise the boundary with the
      equivalent fragments `v:pk(K)`, `v:c:pk_k(K)` and `vc:pk_k(K)`. (`MAN-39`, `WIR-34`)
- [ ] **CNF-104** The single-SHA256 commitment vector reproduces both preimage and digest,
      including integer framing and the distinction between display-order and internal-order
      txids. (`CHN-24`, `CHN-25`, `CHN-26`, `WIR-35`)
- [ ] **CNF-105** The user signer accepts each admissible request group: a Refresh, and a Spend
      with its Escape. A Spend whose Escape is malformed returns no signed member. Missing
      `witness_utxo` or disagreement with the selected full-parent output is refused before any
      signing. (`CHN-22`, `CHN-23`)
- [ ] **CNF-106** For every signature boundary in the wire profile, a valid low-S signature
      passes and its mathematically equivalent high-S twin is refused using that boundary's
      invalid-signature outcome. No receiver silently normalizes it into an accepted signature
      or replay tag. (`WIR-6`, `CHN-13`, `SPN-7`, `NCH-32`)
- [ ] **CNF-136** The maximum finalized vsize is derived by SERIALIZING the witness script and a
      maximum-length witness and measuring the bytes, and reproduces `W_N` for every production
      shape from 2-of-3 to 8-of-15, the worked transaction's legacy size, weight and vsize, and
      the 71-byte DER ceiling under low-S. `weight` is 4 × the LEGACY serialization: a
      segwit-framed empty witness is refused rather than silently double-counting the `+ 2` and
      per-input `+ 1`. A library satisfaction-weight accessor is checked against the fixture
      rather than trusted by name: at 2-of-3 the current `max_weight_to_satisfy()` returns 479,
      the deprecated `max_satisfaction_weight()` returns 484, and `W_N` is 480 — so an
      implementation that reads either accessor and does not adjust is wrong by one or by four
      weight units per input. A Recovery input is `W_R`: 406 at 2-of-3, measured from a witness with
      two longest signatures. A node that holds a shorter user signature still computes the same
      upper bound as the composer. (`CHN-34`, `CHN-20`, `WIR-36`)
- [ ] **CNF-141** A Normal-path witness is built, broadcast on a regtest backend, and confirms,
      with its elements in exactly this serialization order: the empty `CHECKMULTISIG` dummy, `t`
      federation signatures in descriptor key order, the user signature, a single `0x01` byte as
      the branch selector in the second-to-last position, the witness script last. The
      Recovery-path witness carries an EMPTY push as selector and no user or federation
      signature. A witness with the selector anywhere else, or federation signatures out of
      descriptor order, fails script validation — asserted by broadcasting it, not by comparing
      bytes. (`CHN-9`, `CHN-10`)
- [ ] **CNF-142** An Escape spends only vault outputs, pays every destination output to the
      escape descriptor, has `nLockTime = 0`, and carries `0xfffffffd` as every input's `nSequence`.
      In otherwise valid, user-signed requests, fault in turn one input's sequence, the lock time,
      and one destination output: gate 25 refuses each with an `escape:` check and stages nothing. A
      node that accepts any other sequence value on an Escape input fails. Send a Hot with an Escape
      that is valid on its own over another coin, over one coin more and over one coin fewer: each is
      `PSBT_INCONSISTENT` / `escape:psbt_consistency` and stages nothing, and an Escape that names the
      Hot's coins in another order is accepted. A Hot that names one coin twice is
      `PSBT_INCONSISTENT` / `psbt_consistency`. (`CHN-14`, `CHN-15`, `CHN-23`, `SPN-26`, `SPN-27`)

## Policy checks

- [ ] **CNF-13** Every check of `POL-6` has a passing and a failing test on both the spend and the
      Escape, the latter with the `escape:` check prefix. (`POL-6`, `POL-13`, `SPN-27`)
- [ ] **CNF-14** The evaluation order holds: a spend that is both non-allowlisted and over the
      Hot cap is `DEST_NOT_ALLOWED`; one both over the cap and over the fee cap is
      `FEE_EXCEEDS_CAP`. (`POL-6`)
- [ ] **CNF-15** Exercise `POL-4`'s "derive indices `0..=max` if it has a wildcard": a
      successful wildcard derivation at `max_derivation_index` matches; a successful script at
      `max + 1` does not match when it differs from every derivation actually scanned in the
      descriptor. Include a descriptor with wildcard and definite paths, and the zero bound.
      Exercise `POL-4`'s "both the external and the internal chain are scanned" and "A definite
      descriptor ignores `max`". Exercise `POL-4`'s "An index the library cannot derive is skipped":
      a failed index contributes no match, even for an empty output script, and a later successful
      derivation can still match. An everywhere-failing derivation matches nothing. These are
      runtime acceptance tests.
- [ ] **CNF-16** `OP_RETURN`, dust to a stranger, and an allowlisted wallet's address beyond
      the bound are all `DEST_NOT_ALLOWED`; a vault script beyond the bound on an INPUT is
      `UNKNOWN_INPUT`. (`POL-9`, `POL-10`)
- [ ] **CNF-17** An unrecognised output with a `bip32_derivation` hint is `CHANGE_NOT_DERIVABLE`
      and without one is `DEST_NOT_ALLOWED`; the hint never makes an output pass. With multiple
      unrecognised outputs, demonstrate both opposed hint orders `[false, true]` and
      `[true, false]`: `POL-10` requires "the first such output in transaction order MUST decide
      the refusal code from its own hint". Include a recognised prefix to distinguish the first
      unrecognised output from the first transaction output. Assert that both unrecognised outputs
      appear in the fault list in transaction order, each with its own hint-selected code, in
      both opposed hint orders and with the recognised prefix; the outer code and check remain
      the first failing output's verdict. (`POL-10`, `API-25`)
- [ ] **CNF-150** Exercise `API-25`'s "Eligibility is exactly this inventory" with positive
      cases for every row, not just absence checks. At the pure evaluator boundary, use matching
      nonempty transaction/map counts and multiple missing `witness_utxo` inputs; separately
      supply every `witness_utxo` and multiple foreign input scripts; separately pass both
      earlier checks and fail multiple destinations. Assert the exact nonempty lists and the
      head code/check. For node-path cases, pass all preceding admission, signature and other
      gates with correctly signed requests; do not substitute a signature refusal for a policy
      refusal. Exercise the pure missing-UTXO row directly when signature verification prevents
      it being reached through ingress; do not reorder ingress to expose it.
      (`API-12`, `API-14`, `API-25`, `POL-7`, `POL-9`, `POL-10`, `POL-13`)

      Exercise list ordering with nonadjacent failures and passing items before and between them.
      With exactly 32 failures assert all are present and `truncated = false`; with 33 and a
      larger set assert the first 32 and `truncated = true`. Fault both an earlier and a later
      eligible check, and both the spend and Escape, and assert that only the first refusing
      check on the first refused transaction contributes. A passing spend followed by a failing
      Escape must emit `tx = escape` and the corresponding prefixed outer check. Compare
      decoded pure-check lists across honest nodes with identical evaluation inputs, without
      requiring cross-node serialization equality. (`API-25`, `SPN-27`)

      With otherwise valid signatures over the submitted prevout evidence, supply multiple
      confirmed script/value mismatches against the backend, including each mismatch kind;
      assert the ordered input list. Absent/unconfirmed prevouts do not enter that list. On
      Refresh, arrange mempool-spent inputs failing the replacement test and assert
      `replacement_inputs`, `UNKNOWN_INPUT` and `tx = refresh`; include multiple failed inputs and a
      passing replacement twin. Reach the refresh interval check with earlier checks passing, test
      too-young and unconfirmed creating transactions separately and together, and assert the
      precise input list. At equality of the interval assert no age refusal; differing tips may
      change the chain-dependent list. Use controlled chain answers to isolate these checks without
      changing their order. (`API-25`, `SPN-25`, `SPN-43`, `SPN-46`)

      Assert omission for every no-list category in `API-25`, including each preceding
      emptiness/map-count row at the evaluator boundary, signature failures, classification,
      fees, budgets and capacity. Paired normal/duress Spend requests that reach each applicable
      eligible check must have identical diagnostic members within one node; a PIN refusal must not
      expose later diagnostics. Refresh tests remain pin-less. Replay each cacheable list-bearing
      spend refusal with the exact PSBT under a fresh nonce and assert the member is verbatim;
      mutate derivation metadata without changing the commitment and assert fresh evaluation. Change
      the relevant chain/replacement state and assert fresh verdicts, and verify Escape refusals
      never populate the spend-refusal entry. (`API-25`, `DUR-1`, `SPN-23`, `SPN-24`)

      Exercise the coordinator with a valid nonempty list for each admissible side/code family
      and every transaction role it can send; assert those members are usable diagnostics.
      Then inject malformed types, missing fields, empty entries, duplicate/descending indices,
      mixed sides, both/neither index field,
      negative/fractional/out-of-bounds indices, extra entry fields, excess entries, non-Boolean
      `truncated`, a true truncation flag on a short prefix, unknown codes, incompatible code
      families, wrong output-hint codes, a head code differing from the outer code, and an unsent
      transaction. Assert whole member discard, bounded allocation before decoding, and the same
      refusal delivery/watch/ retry behavior as the absent-member twin. Vary `check` and `detail`,
      including an Escape prefix and secret-like text, and show they supply no diagnostic authority.
      (`API-16`, `API-25`, `OPR-50`)

      Where optional rendering is implemented, a valid list actually displays on a live
      interactive terminal in local words attributed to the node, beside a computable local
      evaluation. Redirect that receiving output while leaving another terminal attached:
      suppress the list. Inspect logs, artifacts and persisted state for absence of the list
      and derived comparisons; retain only the closed refusal code. Verify `check`, `detail`
      and other peer-chosen diagnostic text are never printed or retained. For absent, invalid,
      valid and deliberately lying but structurally valid lists, compare sent requests, retries,
      recomposition, coin selection, outcome reports and exit status: all must be identical.
      Include batched refresh in this comparison, using the scenarios in `CNF-122` and
      `CNF-151`; compare batch memberships, authorizations and held-back counts too.
      Compare chain-call traces with diagnostics enabled and disabled under `OPR-65`'s
      "This diagnostic feature adds no chain calls."
      (`API-16`, `OPR-8`, `OPR-9`, `OPR-65`)
- [ ] **CNF-18** `hot_outflow` excludes vault and escape outputs, sums several hot outputs and
      counts an unrecognised output; the per-transaction cap refuses a hot-class member exactly
      when `hot_outflow + fee > hot_max_per_tx` — equality passes, one satoshi over refuses — and a
      dust-destination member whose fee alone passes the cap is refused with nothing reserved.
      Refresh and the Escape are not charged. (`POL-11`) *(reference: `prop_refusal_core`)*
- [ ] **CNF-19** The fee cap admits `fee × 100 = 10 × total_in` and refuses one satoshi more;
      outputs exceeding inputs is `PSBT_INCONSISTENT` / `psbt_consistency`; an empty input or output set
      is `psbt_consistency`. (`POL-7`, `POL-12`)
- [ ] **CNF-20** The policy core has no clock, chain, PIN, network or mutable-state dependency,
      demonstrated the way the language allows — in Rust, a dependency list of exactly the
      consensus and descriptor crates and no I/O in the module. (`POL-1`, `POL-15`, `OPS-46`)
- [ ] **CNF-21** An allowlist or escape descriptor whose extended-key flavour disagrees with the
      sealed network is refused at `setup` and at a guardian's endorsement, naming the
      role and
      never printing key material; a definite key passes on every network. (`POL-8`)
- [ ] **CNF-22** A spend paying 99% to the hot wallet and dust to the escape wallet passes
      evaluation — every output is allowlisted — and is refused `PSBT_INCONSISTENT` /
      `transaction_class` by classification under BOTH PINs; the conformance suite MUST
      construct this spend end to end, not only at the unit level, and MUST be shown to go red
      naming that scenario when the mixed arm is faulted to return escape-class. (`CHN-30`,
      `POL-10`, `DEF-15`)
- [ ] **CNF-178** A spend with one output that derives from no descriptor is refused by `POL-10`
      before classification, under BOTH PINs: `DEST_NOT_ALLOWED` / `destination_allowlist` when the
      output carries no `bip32_derivation`, `CHANGE_NOT_DERIVABLE` / `verified_change` when it
      carries one, and never `PSBT_INCONSISTENT` / `transaction_class`. The same output in a
      SpendRequest's Escape is refused with the `escape:` prefix. (`CHN-30`, `POL-10`, `SPN-5`,
      `SPN-27`, `SPN-44`)
- [ ] **CNF-23** Property: over arbitrary output sets against fixed vault, escape and hot
      descriptors, an attacker-controlled output is only ever hot-class or refused — never
      escape-class, never refresh-class — and the refusal core matches an independent oracle.
      (`CHN-30`, `CHN-31`) *(reference: `prop_refusal_core`)*
- [ ] **CNF-24** A refresh-shaped SpendRequest and a non-refresh RefreshRequest are both refused
      `transaction_class`, and an Escape that is not escape-class is `escape:transaction_class`.
      (`CHN-32`)
- [ ] **CNF-25** A SpendRequest whose spend is escape-class is refused `transaction_class`
      under both PINs, and the same transaction sent as a RefreshRequest is refused
      `transaction_class` too: no request kind carries an escape-class transaction on its own.
      (`CHN-32`, `SPN-44`)

## Spend lifecycle

- [ ] **CNF-26** The gate order of `SPN-5` holds with its three columns: for each refusal, whether
      the nonce was consumed, whether the request reached the outbox, and whether this node
      counted itself a holder, asserted by reading state, not logs. The delivery-horizon
      predicate is exercised at BOTH of its positions: refused at gate 10 it propagates, records
      no intent and counts this node in no holder set; refused at gate 13 or 16 it propagates AND
      stages the intent the arm hook already wrote. Neither signs a partial. Exercise gate 20
      with an exact retained Escape binding and gate 20a with changed and missing bindings on a
      matched Spend refusal. With room, return the recorded refusal with the incoming pair bound
      and no staging. For both a signed and an unsigned changed Escape, check that the nonce
      stays consumed and the whole provisional reservation ends at exit. Check the nonce
      tombstone's pair, absence of holder authority, and no new replay entry, digest, bytes or
      selection slot. Under both PINs repeat the same request with a fresh nonce while room
      remains, checking that it reserves again and returns the recorded refusal. Then let
      another admission use the remaining space. The identical retry now stages the bound
      capacity refusal. Check that an earlier exact binding still replays at gate 20 when full.
      On exhaustion, exercise a fresh miss and a matched Spend refusal with
      a missing Escape binding. Assert the same `HISTORY_CAPACITY` / `retained_history_capacity`,
      consumed nonce, propagation and a refused intent bound to the actual incoming pair in the
      nonce slot. Use changed Escape bytes with a different commitment to catch reuse of the old
      refusal's Escape id. Check identical allocation and work under both PINs, no new retained
      history or replay entry, and release of the in-flight marker.
      At gate 21, check that the bound backend refusal stages and relays after the replay
      checks and leaves the admitted nonce and its fixed pair space charged. Inspect the
      complete history footprint before and after the exit, including the provisional slot.
      Both PINs must release that footprint, return equal responses and perform equal work
      with the same gate facts. For fresh Spend and Refresh, hold the reservation exclusively and
      make the last principal input fail `USER_SIG_INVALID` or `BAD_SIGHASH`. Read the history and
      replay indexes after refusal. Assert full release, no retained digest or decoded bytes,
      an admitted nonce still consumed, and preservation of earlier history, authority and
      required cleanup. Retry the identical refusal with a fresh nonce and verify re-evaluation.
      With the preceding gates passing, also submit an empty principal in each role.
      Assert the `POL-7` “a transaction with no inputs” refusal at policy evaluation,
      with the same reservation release and absence of a replay entry. Then correct the
      failed signature and retry the nonempty principal. With all signatures
      valid, force a later uncached refusal and confirm that the charge stays without a replay
      key. Exercise a cache-eligible policy origin separately and compare the exact recorded
      fault on replay. (`POL-7`, `SPN-5`, `SPN-9`, `SPN-17`, `SPN-19`, `SPN-21`, `SPN-23`, `SPN-24`,
      `SPN-43`, `STO-7`)

      With earlier user-signed Spend and Refresh material, exercise an exact retry under a fresh
      nonce where the eligible key is still retained, then a fresh nonce with a still-valid changed
      expiry or admissible padding. The exact retry reuses its charge; the miss commits a new charge
      at principal signature verification, including when a later class check refuses it. For a
      Refresh that charge needs no PIN. At capacity, observe each role's `HISTORY_CAPACITY` gate and
      verify that earlier exact replay and authorized rows remain subject to their own gates. Force
      a fresh quorum shortage with the nodes still online and verify the operator procedure follows
      `OPS-22`'s “plan for Recovery under `OPS-26` for coins no permitted Normal-path spend can
      still move”. (`SEC-21`, `STO-7`, `OPS-22`, `OPS-30`)
- [ ] **CNF-27** The nonce log prunes an expired entry before judging its nonce replayed, judges
      a live entry replayed before consulting capacity, refuses at 4 096 without evicting, and
      mutates neither entries nor the high-water on any refusal at admission. Even with every slot
      except the last in use and retained history exhausted, the final admitted nonce has space
      for both ids and the presence tag. The tombstone keeps that space until ordinary pruning.
      (`SPN-11`, `SPN-14`, `NCH-40`)
- [ ] **CNF-28** A backward clock step cannot revive a pruned nonce, and a forward reading passes
      through `effective_now` unchanged; the upper freshness bound uses the raw clock.
      (`SPN-10`, `SPN-13`)
- [ ] **CNF-29** Resubmitting an accepted request after all preceding gates pass answers the
      recorded `Accepted` verbatim and re-stages; resubmitting the same refused commitment and
      exact spend PSBT bytes with its exact retained Escape binding answers the recorded refusal
      and does not stage. `CNF-26` covers the missing-binding reservation. Correcting an
      invalid user signature or prevout script without changing the commitment forces fresh
      evaluation; a fresh-nonce duress retry with corrected valid bytes stages normally.
      A duress resubmission of a normal-accepted commitment under a fresh nonce records a
      duress intent. Conversely, stage a duress intent A and a normal accepted copy B naming the
      same spend commitment; keep A below quorum, let B reach a live holder decision, and assert
      arm, the selected Escape's set bit and the freeze before a fire pass. Staging and replay
      acceptance alone leave the node unarmed; the hot partial never leaves,
      and only an eligible Escape releases when its window opens. Repeat with B accepted before
      and after A retires at `D` while the pair's expiry still admits B, including a correct-clock
      pre-authentication sample followed by a lock wait. Retain separate intents and unchanged
      resident lifecycle state. The all-normal twin releases the hot partial. (`DUR-5`, `NCH-40`)
      With an admitted closed Hot pair and full retained history, stage a gate 20a refusal
      under the duress PIN with changed bytes and the same commitments. Keep that Carrier below
      quorum, then deliver enough receipts for a separately admitted exact normal replay before
      the original Hold matures. Its decision inherits the mark and freezes the resident Hot
      candidate before release. The all-normal twin opens it and can release when due. Replay
      retains the first `Accepted` on both paths. (`SPN-23`, `DUR-5`, `DUR-13`, `DUR-34`)
      A fresh retry whose fetch fails before its clock bounds end returns cached
      `Accepted`; a retry whose fetch consumes the expiry or delivery margin instead takes the
      post-preflight clock refusal and stages. Neither case skips the PIN/arm hook or performs
      backend I/O under a node lock. (`SPN-20`, `SPN-21`, `SPN-23`, `SPN-24`)
      For a pair over live unconfirmed change whose parent the node never accepted, repeat with
      an exact fresh-nonce `Accepted` replay and live holder decision. Neither the replay nor
      opening exports a share. Fork the fixture before the first ordinary due pass, with no
      row authorized. With live direct prevout evidence and all other release checks passing, the
      node journals and releases the Hot share. In separate branches for a null required prevout and
      a failed read, assert no journal row or queued share. In the positive branch, with an exact
      quorum held and the child still unseen on the network, the node's assembly refuses on parent
      authorization. The release is not undone. A duress twin inherits the mark, does not release
      this Hot share, and still requires the automatic Escape's own checks. Compare the request,
      replay and holder observations before `T`. This release and assembly case requires separate
      evidence from the existing replay cases. (`SEC-9`, `DUR-5`, `DUR-8`, `DUR-21`, `DUR-29`,
      `SPN-38`, `SPN-39`, `WTC-24`)
      *(reference: `duress-resubmission`,
      `preflight_concurrency::a_fetch_failure_does_not_override_an_already_accepted_replay`;
      the elapsed-clock case requires separate evidence)*
- [ ] **CNF-30** The velocity window books each hot spend at its outflow plus its fee and refuses
      when the live sum plus the new charge exceeds the cap, including for spends whose outflows
      alone would fit, refuses at 4 096 reservations naming capacity, ages against the monotonic clock while
      also holding until wall expiry, keeps a reservation whose partial was released or
      broadcast, and refunds an unexposed one only once its candidate is no longer resident and
      the wall has passed its signed expiry. A forward wall step alone does not free a live
      reservation. A reservation dead on both of `POL-19`'s disjuncts is released only by an
      accepted hot admission, and a backward wall step after that release does not revive it,
      nor make its candidate due. A hot request refused for any reason (`POL-16`), at
      a sample where a reservation is dead, releases nothing: after a backward wall step that
      reservation is live again, and a second spend of the whole cap is refused. An expired unexposed spend that `SPN-41`'s exemption
      keeps resident is not refunded while resident, and a release of its charge at an accepted
      hot admission leaves it never due. Within a live reservation
      window, a registration refusal preserves an earlier acceptance's reservation for the same
      commitment, but unwinds a reservation newly placed by this request. Exercise the complete
      ingress/registration transition. In a paired run with both latches clear and before the
      concealment horizon, freeze an older unexposed Hot spend on one run only. Place that pair
      outside the delayed-window exemption and past its signed expiry at effective and raw wall
      time. In separate runs use periodic prune and a fresh refresh miss before verification.
      Compare registry membership, refunded amounts, later velocity and four-slot pair admission
      results on both sides. Show the returned headroom can admit a new frozen candidate and
      that the frozen node cannot give it new partial authority or send it.
      (`POL-16`–`POL-19`, `POL-21`, `SPN-29`, `SPN-41`, `SPN-43`, `DUR-11`) *(reference:
      `censorship-residual-bounded`)*
- [ ] **CNF-31** A refresh is `REFRESH_SUBORDINATED` while any spend is pending or in its
      preflight, including one whose inputs do not overlap the refresh; the two halves of the
      predicate produce byte-identical refusals. The predicate reads neither the arm bit nor any
      selection: an armed node and its ordinary twin give the same answer at every step before the
      concealment horizon, and a node that lets a Refresh through, or holds it off, because it is
      armed fails. Before the duress delay has run, a Refresh is accepted and released, under both PINs, after a
      quorum has staged a refused spend and after a spend has settled or expired. In a vault of both programs
      every guardian gives the same answers. (`SPN-45`)
- [ ] **CNF-32** `REFRESH_TOO_SOON` fires for an input that was an OUTPUT of a refresh accepted
      within the interval, and `REFRESH_FEE_EXCEEDS_CAP` admits `fee = cap × vsize` and refuses
      one satoshi more, where `vsize` is the MAXIMUM FINALIZED vsize of `CHN-34` and not the
      unsigned transaction's size — a case whose two readings differ by more than a factor of two,
      so a test that does not name which one it used proves nothing. (`SPN-46`, `SPN-47`,
      `CHN-34`)
- [ ] **CNF-33** A refresh racing a spend's out-of-lock preflight is subordinated, demonstrated
      live with the spend held inside its preflight window by a deterministic backend barrier
      that releases on the harness's signal — never by sleeps or by stopping a backend
      process. (`SPN-31`, `DEF-7`)
- [ ] **CNF-34** Candidate registration charges the whole reservation up front, refuses the pair
      atomically with `CANDIDATE_CAPACITY` when it cannot admit both members, never evicts a
      live candidate for capacity, and leaves an already-resident compatible pair untouched by
      registration. Fresh registration records reciprocal sibling ids and the requested roles,
      with exactly one candidate per id. Same-PIN and cross-PIN fresh-nonce replays add the Carrier
      while preserving non-default terminal, released, held-partial and quorum state; separately
      exercise schedule reapplication, armed shrink and window traversal under both PINs.
      Under either PIN, exercise the identity refusals in `SPN-32`: both one-member directions,
      crossed pairs, swapped roles, equal ids (also on an empty registry), and mismatching
      transaction, hot classification or expiry, each with the request's own `fire_at` passing gate
      27 (`SPN-30`). A case that an earlier gate refuses, as gate 23 does the swapped roles and gate 25 a
      pair over different coins (`SPN-27`), is put to the registration itself. Every refusal returns `PSBT_INCONSISTENT` / `candidate_identity` and leaves all
      residents unchanged. Exercise an Escape whose transaction differs from the resident's beside
      the resident's own spend, and valid changed PSBT bytes with identical transactions: the former
      refuses, the latter stays compatible after fresh evaluation. For the changed-bytes case, under
      the normal PIN, accept a hot spend with PSBT bytes A at `t0` under a fresh nonce.
      At `t0 + Δ`, accept re-signed
      bytes B with the same transactions under a fresh nonce, keeping the first pair resident.
      Choose `Δ > 0` and `expiry ≥ t0 + Δ + hold_secs + combine_slack_secs`, so both requests' own
      fire times fit. Assert B's `Accepted` carries A's `first_seen` and `remaining_secs`. Before
      A's `fire_at`, with the prevout fetches failing but the admission, PIN and post-preflight
      clock gates passing, resend A and then B, each with a fresh nonce and coordinator signature
      while preserving its PSBT bytes; assert both return A's cached `Accepted` verbatim.
      Restore the backend and, with the
      holder decision complete and the other fire-time checks passing, assert the candidate
      fires at A's `fire_at`, with its Hold matured on the HotClock from A's reservation:
      `SPN-38` says "`now_mono − reserved_at ≥ hold_secs`, equality passing".
      Repeat the changed-bytes case on a node whose `delivery_horizon_secs < hold_secs +
      combine_slack_secs`, with `expiry` in `[t0 + hold_secs + combine_slack_secs,
      t0 + Δ + hold_secs + combine_slack_secs)` and both requests passing the freshness and
      delivery-horizon checks (`SPN-10`, `SPN-9`), so A's `fire_at` passes gate 27 and B's own
      would not: B is accepted with A's `first_seen` and `remaining_secs`. In a build that can hold
      a handler between gate 27 and registration, hold such a B there, drive a prune pass past
      `expiry` that collects both members, and release it: B is refused `EXPIRY_TOO_SHORT` /
      `commitment_expiry`, propagated and staged, the registry births nothing, and only a
      reservation B placed is unwound (`SPN-29`). Repeat with a B whose own `fire_at` passes: it is
      refused `PSBT_INCONSISTENT` / `candidate_identity`, since A's acceptance retired the
      commitment (`SPN-32`), and the registry births nothing.
      In a separate fixture, use Hold 300, slack 40, delay 200 and epsilon 1; accept A
      with the duress PIN at wall/HotClock (10,10), complete its holder decision at (11,11),
      and select its Escape. With no other hot candidate or later deadline update, assert
      T = 210. Keep the deadline driver's sign-lock acquisition waiting while a prune at
      (251,251) removes the selected pair strictly past T + slack; keep signed expiry 900,
      every acceptance key and A's first response retained, with no settlement or Lockdown
      yet landed. At (260,260), before Lockdown wins that lock, send valid changed PSBT bytes
      B with the same transactions under a fresh nonce, matching no retained key or recorded
      refusal, with every admission, PIN and clock gate passing. Gate 27 and registration both find
      the pair absent; B's own fire time is 560 and passes. Send B with the normal PIN; this does
      not cancel earlier duress metadata or the freeze. Assert B is refused `PSBT_INCONSISTENT` /
      `candidate_identity` and births nothing. Replay A under a fresh nonce while its
      key remains retained; it returns A's first `Accepted` verbatim, registers nothing and reserves
      nothing. Assert schedule behavior under `DUR-14` independently of the reported instants;
      assert no hot release on the armed node.
      In an unarmed normal-PIN fixture use Hold 300, slack 40, expiry 900, maximum age and
      budget window 1000, and delivery horizon 60. Accept A at wall/HotClock (10,10), complete
      its normal holder decision, and release its partial at (310,310), with too few partials
      to finalize and with no broadcast or settlement. Prune its expired pair at (901,311),
      with no acceptance or holder decision at that excursion. At (400,312), send valid
      changed-key B under a fresh nonce with every other gate passing. Assert B is refused
      `PSBT_INCONSISTENT` / `candidate_identity`, both with A's response retained and with it
      pruned: a wall step back past the expiry never revives a commitment this process accepted.
      Assert no reservation, pending entry or candidate is added
      (`S25.Exhibits.refundedCommitmentStaysRetired`).
      Settle another transaction over one of a Hot spend's inputs, replay the defeated pair under a
      fresh nonce, reach its holder decision, then evict the settling transaction from the chain
      view and drive a fire pass: the defeated spend releases nothing. (`SPN-32`, `SPN-33`, `SPN-23`,
      `SPN-24`, `SPN-34`, `SPN-21`, `SPN-29`, `SPN-30`, `SPN-38`, `SPN-41`, `DUR-14`, `DUR-20`)
- [ ] **CNF-35** `/pending` lists exactly the live, accepted, unsettled hot-class commitments,
      sorted. An entry remains before and at its expiry and is removed strictly after it;
      before expiry, only settlement of it, its sibling, or an input-conflicting transaction
      removes it. On an armed node, after `SPN-41`'s removal has collected the spend and its
      pair with the Lockdown latch still clear, `/pending` lists the spend until its expiry, and
      a confirmation of its Escape then removes it before that expiry. Assert the still-wall-live
      unexposed charge stands after collection, then is refunded on the first prune strictly past
      its raw expiry. From the same starting state delay the first collecting prune until signed
      expiry has strictly passed. Assert both removals and the unexposed refund occur atomically
      with the latch clear, and the pending entry expires by its own rule. Repeat with a previously
      exposed charge and assert it stands. Refresh stays subordinated while that entry is live after
      the in-flight marker ends, under both PINs. (`SPN-30`, `SPN-33`, `SPN-41`, `SPN-42`,
      `SPN-45`, `API-21`, `DUR-33`, `POL-18`, `POL-21`)
- [ ] **CNF-36** `EXPIRY_TOO_SHORT` fires with check `delivery_horizon` at `expiry = now +
      horizon − 1` and passes at equality; with check `commitment_expiry` at `expiry = fire_at +
      slack − 1` for a hot spend and passes at equality. (`SPN-9`, `SPN-30`)
- [ ] **CNF-37** A fire pass releases partials only for a candidate that is due. It samples
      the release time after the guard is held, and sends nothing for a frozen hot candidate, a
      closed pair, or a selected Escape whose own duress bit is clear. For a due candidate with
      passing evidence it records one partial per input in the journal before queueing any of them,
      and queues each recorded partial once per recipient. Further passes over the same candidate
      add no journal row and no second queue entry for a recipient: a lost delivery is retried from
      the original row and entry. When the outbox cannot hold the batch the pass queues nothing and
      leaves the journal unchanged, and a later pass with room releases it. A node that signs a row
      again, re-queues it on each pass, or queues a partial before its row exists fails. (`SPN-38`,
      `DUR-8`, `DUR-10`, `DUR-29`, `NCH-15`, `STO-16`)
- [ ] **CNF-38** Mempool settlement removes input-conflicting hot candidates from `/pending`
      but retains their reservations independently of candidate residency. Subsequent conflicting
      confirmation, including an armed Escape, refunds nothing at the confirmation: an unexposed
      reservation of a candidate it invalidated is not refunded while that candidate is resident,
      and is refunded only once that candidate is no longer resident and the wall has passed its
      signed expiry; an exposed one is never refunded; removing candidates alone does not refund
      them. Expiry and aging follow the budget rules.
      On an armed node holding a selected Escape whose window is open, with that Escape spending an
      input of its paired Hot spend and the Hot spend's entry still pending before its expiry, put
      the Escape as finalized by other nodes in the mempool the node reads, unconfirmed. Before the
      pass deliver to the node `t` distinct eligible partials on every input. On that pass the node
      submits nothing for the Escape, which the network already shows. At its settlement of that
      sighting, before any confirmation, the Hot spend leaves `/pending` and, still resident, is
      terminal and never due; its reservation stands, and the Escape stays resident and is not
      marked broadcast. Then confirm the Escape: nothing is refunded at the confirmation. From the
      same starting state, confirm it with no earlier mempool sighting read by the node, and assert
      the same removal at its settlement of the confirmation. An implementation that keeps the entry
      until a confirmation fails the first case. (`SPN-33`, `POL-18`, `POL-19`, `DUR-33`, `DEF-5`,
      `DUR-31`, `SPN-39`, `WTC-24`)
- [ ] **CNF-39** A request fans out to every peer exactly once and ends after one round at
      `n × (n − 1)` relays; a node never relays a request whose nonce it did not consume.
      (`SPN-35`, `NCH-28`)

## Duress and Lockdown

- [ ] **CNF-40** SILENCE is gated deterministically: for each of at least these request shapes —
      first Carrier, armed, fresh and replay-cached Refresh, replay-cached hot, Hot-budget
      refusal, a locked-out node, and an in-flight receipt for the same nonce — the synchronous
      response, the ordered handler operations, a pin-masked projection of the whole channel
      store and of the whole sign state including the attempt budget, the schedule-work counts,
      the PIN evaluation count and the Carrier derivation count are identical under both PINs.
      Wall-clock skew is measured and reported as advisory only (`CNF-167`). A build in which one
      response field, listed id or queued message depends on the PIN class fails. `S25.law1` carries
      the semantic part of this equality under its own premises (`DUR-1`). (`DUR-1`, `SEC-47`,
      `DEF-11`) *(reference: `normal_and_duress_ingress_op_sequences_*`, `two-spend-probe`)*
- [ ] **CNF-41** `/healthz` and `/pending` bodies are byte-identical between a node armed through
      the production confirmation path before `T` and an idle twin from the same configuration and the same attempt,
      and between the same request under the normal and the duress PIN.
      Two twins that are given the same requests, one under each PIN, reach `history_used` 50 with
      the same request, and still agree after receipts alone arm one of them. (`API-20`, `API-21`)
      *(reference: `healthz_is_byte_identical_on_an_armed_pre_t_node`,
      `pending_is_byte_identical_*`)*
- [ ] **CNF-42** For every SpendRequest that reaches PIN evaluation, both Argon2id digests are
      evaluated in the slots' stored order. The verdict
      is constant-time selected with a double match reading as duress, an empty PIN is forced
      wrong AFTER both evaluations, and the attempt budget is charged once with
      normal ≡ duress ≡ no-op. A body whose `pin` or `nonce` exceeds 64 bytes, or whose
      `coord_sig` exceeds 144 characters, is refused HTTP 400 at decode under either PIN, armed or
      idle, with no nonce consumed, nothing relayed or staged and no PIN evaluated; at 64 bytes and
      144 characters the request decodes. (`SPN-16`, `API-5`, `WIR-16`, `MAN-23`, `SEC-23`)
- [ ] **CNF-43** After flooding wrong PINs to lock a node out, a valid duress request still
      records its intent, still stages, and the node still arms at `t`; a correct PIN while locked
      out gets the same `BAD_PIN` bytes as a wrong one. The binding that intent carries is
      `CNF-158`'s. (`SPN-18`, `DUR-4`, `SEC-24`)
      *(reference: `lockout-then-duress`)*
- [ ] **CNF-44** Ingress never sets the arm bit; the arm commits only when `t` distinct holders
      are counted on the receipt path; `committed` and `armed` are separate values and nothing
      in production keys on `armed`. Exercise each staged refusal class in the `SPN-5` gate
      table under both PINs, before and after commitment computation: reach an actual distinct
      holder quorum before `E` and `D`, assert the decision occurred, then drive a fire pass.
      Check `DUR-5`'s "A refused Carrier MUST NOT open any candidate" against a resident closed
      pair and unrelated residents, preserving already-open authority. Unbound refusals insert
      no selected id. Bound refusals do the applicable set work. Both still perform duress arm,
      Hot freeze, deadline and window work. For gates 13, 14, 16, 20a and 21, compare an existing selected entry
      and an absent entry with a reserved slot, and for gates 20a and 21 also an absent unreserved
      entry. Check the first two set their selection and the third stays absent, all without new retained capacity or
      opening. At gate 21 supply an earlier entry or independently reserved slot for the
      following role case. At gates 21, 22's `HOT_BUDGET_EXCEEDED` and 24, drive a bound
      refusal whose Escape is a resident hot spend's exact transaction, the same commitment and so
      the same expiry. Its decision inserts that id and moves neither that spend's fire window nor
      its release: under the normal PIN the spend releases at its `SPN-30` `fire_at`; on an armed
      node a spend whose window has shut does not cap `T` through the entry; and both PINs give
      identical observables. Compare responses and ordered work between PIN twins through the
      decision. Accepted ingress and accepted replay are positive opening controls. Repeat bound
      normal refusals with a resident and then a retired duress intent on the same spend: the
      decision inherits the mark but still opens nothing. Unbound normal refusals inherit neither
      the mark nor the time of another unbound intent. Include registration refusal, retained
      lifecycle fields, older reservations and request-local unwind. (`DUR-4`, `DUR-5`,
      `DUR-10`, `DUR-13`, `DUR-20`, `SPN-23`, `SPN-29`, `SPN-30`, `SPN-32`, `DEF-12`)
- [ ] **CNF-158** The gate 12 binding of `SPN-23`'s "Binding at the arm hook". Accept a hot pair
      under the normal PIN and leave it closed. Send coordinator-signed wrong PINs until every
      node is locked out, then submit the duress PIN on the pair's exact bytes under a fresh
      nonce: each node refuses it `BAD_PIN` / `pin_attempt_budget` and stages an intent bound to
      that pair. Before the duress Carrier decides, reach the holder decision of the pair's
      original normal Carrier, and in a second run that of an exact normal copy sent after the
      lockout clears: the decision inherits the mark, opens and arms in one write and freezes the
      pair's hot spend, and no Hot partial of it is released at or after its Hold. Repeat with the
      duress entry refused by a clock predicate at gate 13 and at gate 16 instead of the lockout,
      on a node that is not locked out, the retained key still in place. In the gate 16 case,
      also reach the holder decision of the pair's original normal Carrier while the duress entry
      is still in its chain preflight (`SPN-21`), after gate 14 and before gate 16 refuses and
      stages it, with `T` arranged to fall after the entry leaves at gate 16: the decision reads
      the entry's intent from its gate 12 write (`SPN-23`: "The mark is readable by another
      Carrier's holder decision from the gate 12 write, while the request is still being
      handled"), inherits the mark and freezes the pair's hot spend as above, so the row fails an
      implementation whose decision reads only staged intents and retained tombstones. Repeat with bytes that
      match a recorded Spend refusal whose incoming Escape has an exact retained binding, with the
      refusal recorded for that pair and in a second run with another Escape: the intent names the
      incoming pair. Controls: a duress entry whose PSBT bytes differ from every
      retained key while encoding the same transactions and expiry, so that its spend commitment
      is the pair's, and one with a field that does not base64-decode, each leave the intent
      unbound and the refusal's code, bytes, staging and relay unchanged; after the first, the
      later normal decision releases the hot spend, one of `DUR-34`'s limits. Run every case with
      the same request bytes and retained state under the normal, the duress and a wrong PIN, on a
      locked-out node for a lockout refusal and on one that is not for a clock refusal: the
      intent's bound pair, or its absence, MUST be the same under all three, and so MUST the
      allocation counts and ordered operations of the decoding and the lock acquisitions,
      allocation counts, ordered operations and store-lock hold time of the gate 12 critical
      section; wherever the three runs leave by the same gate, so are the response bytes and
      response timing class. On a node that is not locked out a wrong PIN leaves the gate 13 case
      at gate 13 like the others, and the gate 16 case at gate 14 (`SPN-18`). These reruns compare
      only those values, and the row fails if any of
      them differs; the counts, hold times and timing class among them are Tier 2 evidence
      (`DUR-1`); the freeze is asserted for the duress run alone, since under the other two PINs
      the bound intent's own bit is clear. No bound refusal or its decision opens a candidate, and
      selection follows `DUR-10`'s rule for these gates. A request that matches at gate 12 and is
      not refused carries that pair from gate 12 on, and gate 19, gate 20, gate 20a or fresh
      evaluation names the same ids. (`SPN-23`, `DUR-4`, `DUR-5`, `DUR-10`, `DUR-34`, `MAN-23`,
      `SPN-18`, `SEC-24`)
- [ ] **CNF-45** For each arm-split vector — an Escape corrupted so local policy refuses before
      propagation, a request oversized past a peer's `max_msg_bytes`, an expiry lapsing
      mid-fan-out — at most `t − 1` releasable partials of the coerced spend exist anywhere in
      the federation. (`DUR-8`) *(reference: `arm-split-closed`, `selective-delivery`)*
- [ ] **CNF-46** A hot spend pending before a holder decision on a marked pair is suppressed at
      that decision, including a normal-PIN copy inheriting the mark, even when it races the moment its
      Hold matures, and its partial is never released. (`DUR-12`) *(reference: `hold-expiry-race`)*
- [ ] **CNF-47** `T` starts at the seed `max(ratchet, now)`, lowered to the ingress-hold
      `first_seen` of each same-spend record whose own duress bit is set, nonce tombstones
      included; every record is read under both PINs and its bit masks only its contribution.
      Exercise an earlier normal intent, an earlier duress intent, deadline retirement and
      retirement after a completed holder decision. Choose samples where the effective-time floor
      and hot-Hold cap do not hide the difference from the deciding Carrier's own time or the
      earliest time of every same-spend record. Another spend's earlier record does not
      contribute; an unbound intent reads only its own record, the seed lowered to its own
      `first_seen` when its bit is set. On a node armed before it, a fresh-nonce resubmission of
      an old ordinary commitment, accepted and refused, and an unbound wrong-PIN intent decided
      more than `duress_delay_secs` after its ingress each leave `T` unchanged when its decision
      lands inside the concealment horizon, with no hot spend in `DUR-13`'s hot domain whose
      `fire_at − epsilon_secs` lies below `T`, and no record naming its spend commitment whose own
      duress bit is set has a `first_seen` earlier than `T − duress_delay_secs`; for the unbound
      intent that record is its own. Inside the horizon and with no such hot spend, the earliest
      such record lowers `T` to `max(min(T, f + duress_delay_secs), now)`, `f` its own
      `first_seen`. Such a record arises from a duress-PIN record of the commitment ingressed that
      early, or from a backward wall step leaving a duress intent's `first_seen` below the
      ratchet. Exercise the first with no backward step: a duress-PIN resubmission of the old
      commitment, accepted and refused, ingressed before the duress intent that arms the node at
      that intent's own `first_seen + duress_delay_secs` and decided after the arm, inside the
      horizon, with no holder decision and no hot acceptance between, lowers `T` from the arm's write to the resubmission's `first_seen +
      duress_delay_secs`, or to `now` if that is later. Step the wall back below the
      ratchet between a duress pair's acceptance and its holder decision, and between an arm and a
      later ordinary decision: each decision writes `T` from the seed at the ratchet, so neither
      is due at once. Compare ordered scan and write work under both PINs. `DUR-13` says "hot
      domain = candidate is hot, not broadcast, fire window not closed at max(ratchet, now)" and
      "a candidate before its `fire_at` has not closed": under both PINs, a fresh-nonce replay after the arm of an
      old hot spend this node broadcast, accepted while its window is still open, leaves `T` where
      the arm put it, since a repeat reads the resident and not the request; the first arm with a
      hot spend whose window shut unfired is not capped by it; an arm one second past a hot
      spend's close is not capped by it, and one at the last second of its window is; a hot spend
      settled or made terminal by a conflicting transaction while its window is open still caps the
      arm; and after the ratchet passes a hot spend's close, an arm on a wall stepped back inside
      its old window is not capped by it. On every later hot acceptance the deadline becomes
      `max(min(T, fire_at − ε), now)` at the `fire_at` of the candidate the acceptance leaves
      registered, the resident on a repeat, when that candidate is in the hot domain, and is
      retained when it is not; it never exceeds `max(T, now)`: while `now ≤ T` it never grows, and a `T` in the past is pulled to `now` and
      fires now — the suite MUST construct that late acceptance and MUST NOT assert `T' ≤ T` on it
      (`F58`). On a node armed before it, a later holder decision, ordinary, duress or refused,
      never writes `T` above `max(T, now)`: exercise an ordinary commit inside the concealment
      horizon that leaves `T` unchanged, the first arm after ordinary traffic, which writes the
      computed value and not its minimum with the stale `T`, and a decision after `T`, which
      writes `now` and re-windows every selected Escape there. (`DUR-13`, `DUR-14`, `DUR-20`)
- [ ] **CNF-152** After a holder decision or a hot acceptance, a backward wall step neither
      reopens a hot window whose close is below that event's effective time nor un-reaches a `T`
      at or below it while that `T` is unchanged. Under both PINs, step the wall back with no accept
      between and compare every observable up to `T`, on each of these routes: a holder
      decision whose `T` is clamped to its own sample, then a sample below that `T`; a hot
      candidate expired but resident at an arming decision, so it does not pull `T` in, then a
      fire pass at a sample inside its window; and that candidate assembled before the arm and
      sent after it at such a sample. Assert that the deadline driver compares `armed ∧
      max(ratchet, effective) ≥ T`, that a hot window's close is read at `max(ratchet,
      effective)` while its opening is read at effective time, that `DUR-13`'s seed reads
      `max(ratchet, effective)` while its outer floor and clamp read effective time, that a hot candidate whose close is
      below the ratchet stays out of `DUR-13`'s hot domain at an arm after the wall steps back
      inside its window, and that the
      ratchet advances at
      every holder decision, a refused Carrier's included, and every accepted hot spend, and at
      nothing else: a fire pass, a tick, a prune and every refused request, a Hot-budget refusal
      included, leave it unchanged. Then run the wall ahead across a holder decision, step it
      back, and accept a hot spend whose `SPN-30` close is below the ratchet: it is accepted,
      charged and listed in `/pending`, and it never fires. With the HotClock pinned (`POL-22`:
      "pinnable only in tests"), accept a hot spend and step the wall forward by less than
      `combine_slack_secs`: the spend is not due before HotClock age `hold_secs`, is due at
      exactly that age, and then fires. Step the wall forward, or hold the HotClock while the wall
      advances as a suspend does, by more than `combine_slack_secs` before that age, and leave the
      wall ahead: the spend never fires (`NCH-41`) and stays listed in `/pending` until its
      expiry, the pending log being "what `/pending` projects" (`SPN-30`). Replay the accepted spend after the HotClock has advanced: its HotClock Hold
      does not restart (`POL-18`). Both PINs give identical observables throughout. (`DUR-1`,
      `DUR-7`, `NCH-41`, `POL-18`, `POL-22`, `SPN-30`, `SPN-38`, `SPN-39`)
- [ ] **CNF-48** Lockdown lands at `T` when the sweep is inadmissible, when the backend is
      unreadable, when package acceptance fails, and when the chain reorgs under it; every
      subsequent spend and refresh is `FRAUD_SUSPECTED` and the in-flight Escape combine is not
      blocked. (`DUR-7`, `DUR-9`, `DUR-19`, `DUR-32`, `STO-5`) *(reference: `fire-time-failure`,
      `reorg-duress-lockdown`)*
- [ ] **CNF-49** A sign lock or store lock poisoned by a panic makes the fire pass release
      NOTHING, forces the Lockdown latch through the lock-free path, stops the driver passes, and
      freezes the heartbeat beside `locked_down: true`; opening the pair and setting the arm bit
      are one atomic write. (`DUR-9`, `STO-10`, `DEF-4`)
- [ ] **CNF-140** Select each eligible confirmed duress Escape under `DUR-10`, including its
      reserved-slot rule for refusals at gates 13, 14, 16, 20a and 21. On
      3-of-5 with three distinct duress Carriers delivered so that nodes confirm them 2/2/1,
      use distinct Escapes over the same eligible inputs with sufficient coverage, quotas and
      delivery within their windows. The Escape two nodes confirmed plus a third that later
      confirms it reaches `t` partials and fires. The single-selector counterexample is in
      `ADR-0020`. A target with stale inputs or
      a failed view never exports authority. A target with a spent required input refuses
      after the conflicting confirmation. Distinguish its own checks from shared environmental
      failures that can refuse several targets. On an armed node, a prune pass at exactly
      `T + combine_slack_secs` removes no selected Escape or pair before its expiry, and one
      strictly after it removes every selected Escape and its pair, an entry with its duress bit
      clear included, before their expiries. An
      unarmed node keeps an ordinary pair past its Escape's window close and fires the spend at its
      own fire time. Two input-disjoint Escapes at coverage 51, both selected
      as complete checked records before first authorization, one resident, do not both pass
      `DUR-24` on that node if co-confirmable. Exercise a later checked record, a raw selected
      id outside the cohort, and authority obtained from other nodes. Their co-confirmation
      can fall outside `DUR-28`'s same-node rule. An entry whose duress
      bit remains clear is never released even after another Carrier arms the node (`DUR-10`).
      Exercise the inherited set-bit case separately through `CNF-29` and the bound-refusal cases
      through `CNF-44`. The holder decision's set insertion, scan and window refresh
      are byte-identical under both PINs; a shrink of `T` re-installs every selected window.
      Drive the second Spend after its hot parent confirms, and separately after it becomes an
      authorized resident parent. Check the full live map, compatible floor and coverage on
      the same outpoints in both runs. Include an unrelated live input left by a partial-input
      conflict, conflicting retained claims, an unchecked output-capture attempt and a counted
      Escape-change input. Expiry, removal and rebirth must keep retained history. Exhaust each
      history ceiling independently and show a bound Spend refusal, no new retained entry or spend
      authority, and the selection limits of `CNF-44`. Check the refund boundary in `CNF-35`.
      (`DUR-10`, `DUR-20`, `DUR-21`, `DUR-24`, `DUR-28`, `DUR-31`, `SPN-38`, `SPN-41`, `ADR-0020`,
      `ADR-0027`)
- [ ] **CNF-143** Finalization counts `t` distinct eligible signers on each input separately
      (`DUR-28`). In two separate runs use one accepted Escape over exactly inputs 0 and 1. Reach
      the holder quorum, select the Escape under duress, and reach its open fire window with the
      candidate resident and due, its inputs unspent and its fee and coverage evidence passing
      before release and on the finalized transaction. All partials counted below must be valid for
      their input, with matching user-signature hashes; deliver peer partials through the
      authenticated channel and observe their acceptance. Hold further partial delivery and all
      backend submissions until the finalization result is captured; the Escape is not already
      visible in the mempool or chain.

      First, for `t ≥ 2`, arrange exactly `t` distinct eligible signers on input 0 and exactly
      `t − 1` on input 1, including the finalizing node's own journaled partial in each set. The
      fire pass finalizes nothing. A further partial on input 1 from a signer already counted there
      changes nothing. Deliver one from a new signer, and observe finalization on the next pass.

      Separately, with `n = 3`, `t = 2` and distinct signers A, B and C, finalize at node B with
      exactly A+B on input 0 and B+C on input 1: only A's input-0 and C's input-1 partials are
      delivered there. Observe successful finalization. Each input meets the threshold
      independently; an identical signer subset across inputs is not required. Admission refusal,
      invalid partials, a candidate that is not due, or settlement cannot substitute for either
      finalization result.

      The re-authorization under the store lock immediately before
      the send is the linearization point between arming and sending: with the freeze bit set on a
      Hot spend, or the Escape no longer selected with its duress bit set, AFTER package acceptance
      returns and BEFORE the send, nothing is broadcast. Demonstrate it by injecting exactly that
      ordering, because a check placed before assembly instead of before the send passes every other
      item here and leaves the window `DUR-11` exists to close. Inject a history, registry, lineage
      or view generation change between proof and final send. In a separate 2-of-3 run, deliver B's
      partial for every input to A while A holds only its own unjournaled ingress rows: nothing
      finalizes at A. A local journal row for the wrong exact binding leaves that result unchanged.
      In one continuation authorize and journal A's exact rows and observe that those witnesses now
      count. In another, deliver C's partials and show that A finalizes using B and C alone. Refuse
      the finalized transaction at the package check and observe that the pass sends nothing and a
      later pass inside the window tries again. In a further 2-of-3 run, deliver the duress Carrier
      to A after B and C, so that A's `first_seen`, and with it A's `T` (`DUR-13`), is later than
      theirs. When B's and C's windows open, let them release their partials on
      every input, and deliver them to A before A's window opens. Hold B's and C's backend
      submissions, so that the Escape is not in A's mempool or chain, until A's results
      below are captured, and drive at least one fire pass at A after those partials are stored
      and before its window opens. On each pass of A before its window opens, observe that A
      finalizes, assembles and package-tests nothing of the
      Escape: no mempool-acceptance request for it reaches A's backend and no send is
      prepared. Observing no broadcast does not pass, because the send's re-authorization
      refuses it anyway. On A's first fire pass inside its window, observe A finalize the
      Escape, pass the later checks and send. Exercise a linked retirement observation at nine, ten
      and eleven inclusive confirmations, a returned-tip fork straddle, a range exceeding its
      independent reservation, an incomplete or timed-out scan, and the race between
      retirement and exposure of the Escape. On overlap, an exposure recorded first prevents
      retirement, and a retirement committed first prevents fresh automatic authorization.
      Show that a removed certificate anchor suppresses new automatic authority without
      clearing masks or the journal.
      (`DUR-11`, `DUR-13`, `DUR-28`, `DUR-29`, `DUR-31`, `SPN-38`, `SPN-39`, `NCH-23`,
      `NCH-25`)
- [ ] **CNF-51** Coverage and the floor are evaluated in overflow-safe arithmetic on outputs at
      the maximum finalized vsize before release and on the exact vsize after finalization; an
      Escape that overpays past `100 − coverage` percent is never released. (`DUR-23`–`DUR-25`)
- [ ] **CNF-159** Fee evidence reads the upper size bound before the witness and the exact size
      after it. With the backend's standalone requirement, its acceptance of the exact transaction and
      the sealed floor scripted, and every other fire-time check passing, on a 2-of-3 and on an 8-of-15
      vault: a node with `[escape_operator]` and one without it each authorize an Escape whose fee
      equals the sealed floor at the checked upper vsize bound, with the requirement below the
      Escape's rate, equal to it, at twice it, and with the reading failed; one satoshi less
      authorizes nothing. On a vault where exactly one node holds the table and the requirement is
      above the Escape's rate, the partials of the others complete the quorum at that node, which
      exports the finalized parent. A node without the table completes the same quorum, and it
      exports nothing and submits nothing. Then break one piece of evidence at a time: evidence of
      another resident generation, evidence from an earlier chain view and a fee above the absolute
      cap. Each leaves no journal row, no queued partial and no local witness counted toward the
      quorum. After the quorum, script the backend's answer and the requirement apart from each
      other, and finalize one Escape twice, with signature lengths that put its exact size on either
      side of the size its fee pays for at the requirement. Choose a rate in sat/kvB where the rate
      in sat/vB, rounded down or rounded up, gives the opposite verdict. Acceptance broadcasts at
      both sizes. A refusal for the fee exports at the size where the fee is below the requirement,
      and leaves nothing at the other or when the reading failed. A refusal for any other reason
      leaves nothing. Against a live backend, make the two disagree with a positive and with a
      negative `prioritisetransaction` delta.
      (`DUR-37`, `DUR-21`, `DUR-23`, `DUR-24`, `DUR-25`, `CHN-34`, `MAN-42`, `POL-12`, `WTC-2`,
      `WTC-15`, `WTC-26`)
- [ ] **CNF-160** A finalized CPFP Escape leaves the federation only through `ExportEscapeParent`.
      On a vault with `delivery_horizon_secs < combine_slack_secs`, an authenticated escape-operator
      session bound to the vault and the recipient receives the exact finalized parent strictly past
      `T + delivery_horizon_secs` and at `T + combine_slack_secs`, and the node records the recipient
      and the result. Nothing is exported at exactly `T + delivery_horizon_secs`, past
      `T + combine_slack_secs`, with no session, with an unauthenticated or unauthorized one, with
      one bound to another vault or recipient, or when a `DUR-29` or `DUR-37` check fails at the
      export. In every case the node submits the parent to no backend and sends it to no peer, the
      `/events` schema is unchanged, and a failed export leaves Lockdown latched. A node with no
      `[escape_operator]` never exports, whatever its timings. Opening or closing a
      session before `T` changes no response, `/pending`, `/healthz` or `/events` read. A node that
      exports before the concealment horizon fails. (`DUR-38`, `DUR-29`, `DUR-37`, `DUR-7`)
- [ ] **CNF-172** The escape-operator session is one mutually authenticated connection to the
      custodian. With the credential held by a party that holds no coordinator credential, the node
      opens one connection to the provisioned link, both sides prove possession of the credential
      with HMAC-SHA-512 over the vault's `wallet_id`, the recipient, the parent's txid and both
      nonces, and the parent crosses only after the escape operator's proof verifies, on that same
      connection. No export happens, and no byte of the parent is sent, when the proof is absent, is
      computed with another credential, names another vault, another recipient or another parent,
      replays the node's own proof, reuses a nonce pair from an earlier connection, or arrives on
      any connection other than the provisioned link, including a loopback connection where the link
      is TLS and a TLS peer with another identity. Off the node's own machine the connection is TLS
      1.3 with both ends authenticated and the parent is unreadable in a capture. The escape
      operator refuses a parent whose txid is not the one its proof named. Each refusal leaves
      Lockdown latched and a later valid session inside the interval still exports. The
      coordinator's credential opens no session. The frames, the proof messages and the role labels
      are `WIR-41`'s, and the three proofs of `WIR-42`'s `escape_operator` vector reproduce byte for
      byte. An `[escape_operator]` table with an unknown or a missing key, a `tls_pubkey_hex` with a
      loopback `endpoint` or none with a routable one, refuses the start. On a routable link
      `escape-wallet serve` refuses a node whose client certificate is not bound to a sealed member
      channel key. (`DUR-38`, `MAN-42`, `WIR-41`, `WIR-42`, `OPS-60`, `OPR-86`, `OPR-91`, `DOM-10`)
- [ ] **CNF-165** The second-PIN freeze stops a pending Hot spend. Accept a Hot spend under the
      Normal PIN, then before it is due submit under the Duress PIN, in separate runs, its exact
      saved pair with a fresh nonce and fresh coordinator authentication, and a freshly composed
      pair over overlapping inputs, the latter also with the Hot budget exhausted so that it is
      refused and staged. When at least `n − t + 1` distinct honest nodes reach an arming holder
      decision with no Hot partial of the target released earlier, the target never gathers `t`
      partials. Every armed node latches Lockdown at `T`, and no request, the Normal PIN's
      included, cancels it. Until `T` every response and public read equals that of the same run
      under the Normal PIN. Negative cases: a request refused at a gate that does not stage freezes
      nothing; a pair past its `expiry` is refused; with only `n − t` nodes withholding, or with
      enough partials released before the arm, the target can complete, so a report that takes an
      accepted response as proof of the stop fails. Run the saved-pair arm with `freeze` on the file
      `spend submit --save` wrote.
      (`OPS-74`, `OPR-90`, `DUR-7`, `DUR-8`, `DUR-12`, `SPN-5`, `SPN-23`, `NCH-34`, `OPS-13`)
- [ ] **CNF-167** Tier 2 of SILENCE is measured, and reported as engineered and measured, never as
      proved. Scan process memory after each request returns and after one unwinds for the PIN, the
      padded payload and the Argon2 working memory, in every copy `STO-11` lists: nothing is found,
      and the same scan finds the secret in a build with one wipe removed. Both enrolled digests are
      evaluated on every request, whichever PIN it carries, and a build that stops at the first
      match is caught by the evaluation count. Lock counts, allocation counts, candidate visits and
      store-lock hold time are recorded for paired Normal and Duress runs of `CNF-40`'s shapes, and
      a count that differs fails. The timing and wire-byte measurement of `F22` covers the same
      pairs, post-handler fan-out included, and states its sample size and the smallest difference
      it could detect; a build with a planted delay on one PIN class is detected. The timing result
      itself is reported and gates nothing (`SEC-47`). No theorem carries any of this.
      (`DUR-1`, `SEC-10`, `SEC-23`, `SEC-47`, `STO-11`, `F22`)
- [ ] **CNF-53** An Escape over a replaced external parent never releases a share, and Lockdown
      at `T` holds regardless. (`DUR-22`, `WTC-24`) *(reference: `toxic-parent`)*
- [ ] **CNF-54** An Escape chains off an in-flight refresh's output rather than conflicting with
      its input; coarse subordination holds; the coerced spend is dead. (`DUR-22`, `SPN-45`)
      *(reference: `in-flight-refresh`)*
- [ ] **CNF-56** A killed node cannot restart and cannot rejoin: a guardian started in its place holds other keys.
      Supply an admissible common Escape with exact eligible shares from at least `t` armed
      survivors, timely delivery and successful final checks. The Escape can fire. In a fresh
      case with no earlier usable shares and fewer than `t` participating signers it cannot fire.
      Also exercise the `SEC-21` same-tip case with five armed survivors, two eligible signers
      and three local coverage refusals. Assert two exact shares, no quorum and the independent
      Lockdown outcome. (`DUR-18`, `DUR-28`, `STO-1`, `STO-5`) *(reference: `reboot-death`)*
- [ ] **CNF-57** An armed Escape whose confirming block is re-orged out re-settles from the
      retained candidate inside its window, and still beats the coerced spend whose input the reorg
      re-opened. (`DUR-31`) *(reference: `reorg-escape-resettles`)*
- [ ] **CNF-58** With the duress Carrier kept from a holder quorum, an already-pending hot
      spend can complete on nodes with no holder decision setting the arm bit; nodes that
      recorded the mark arm if a later accepted Carrier naming that pair reaches its holder
      decision. A new coerced pair releases no honest hot partial. Verify the
      acceptance-time cohort bound of `POL-20` from admission records, including refunded
      unexposed reservations. Reproduce `ADR-0014`'s delayed-holder trace: its completion interval
      exceeds the withdrawn completion-loss bound while every ledger passes its admission
      checks. The report MUST distinguish admission time, first release and completion time.
      (`DUR-34`, `POL-18`, `POL-19`, `POL-20`)
      *(reference: `censorship-residual-bounded` for the censorship case; the delayed-holder
      trace requires separate evidence)*

## The channel and the Carrier

- [ ] **CNF-59** Every vector block in `08-wire-contract.md` reproduces from its published
      preimage, and the implementation's own encoder produces those bytes from the described
      fields. (`WIR-25`–`WIR-31`)
- [ ] **CNF-60** Each rejection reason of `NCH-18` is produced by its named condition and by
      nothing else, in its owning validation order, and a rejection is never retried by the sender.
      A partial naming an unknown candidate with a wrong sighash type takes `WRONG_SIGHASH_TYPE`.
      A sender classifies every reply on its HTTP status and decoded `status` member: the same
      reply serialized compactly and with spaces after its colons is accepted identically, and
      neither is treated as a transport anomaly. (`NCH-8`, `NCH-17`, `NCH-18`, `NCH-24`,
      `WIR-1`, `WIR-11`)
- [ ] **CNF-61** An envelope one second outside `[now − 300, now + 60]` is stale; seen nonces are
      pruned by their own timestamps so a future-stamped nonce lives until the high-water
      catches up; the high-water never lowers. (`NCH-12`, `NCH-13`)
- [ ] **CNF-62** The quota is charged before the nonce is inserted, is charged for stale and
      replayed envelopes, is not charged for an envelope that fails signature verification, and
      `retry_after_secs` equals the time until the oldest charge leaves the window. (`NCH-15`)
- [ ] **CNF-63** The receipt outcomes of `NCH-29` are produced by their named states: an in-flight
      owner answers `RATE_LIMITED{1}` before any memory-hard reservation and without recording
      the sender; a clock-refused exact receipt answers `RATE_LIMITED{30}` and mutates nothing;
      the outer-stale path answers `STALE_TIMESTAMP` for every non-matching, terminal, malformed,
      unknown or non-Spend case. (`NCH-29`, `NCH-36`, `NCH-37`, `DEF-1`)
- [ ] **CNF-64** `D` is fixed at acceptance and unmoved by a forward or backward wall step, a
      retry, a relay, an alternate signature or an unrelated accept; a receipt at `mono_now ≥ D`
      is ignored; the intent and memo retire only through the triggers listed in `NCH-40`; the nonce
      tombstone survives until both `E` and `D` end, retaining the original duress bit,
      `first_seen` and optional computed pair ids after each retirement trigger that leaves
      the process alive. Process death removes all of it. Assert no new holder, repeated arm,
      opening or deadline extension on receipts to retired and already committed Carriers,
      including after wall rollback, and no re-creation through nonce replay. Pruning with only
      one clock bound ended retains the entry; both ended removes it. Normal tombstones and
      unrelated marked pairs create no inherited duress. Candidate expiry is unaffected. (`NCH-33`–
      `NCH-35`, `NCH-40`) *(reference: the Carrier clock mutation controls)*
- [ ] **CNF-65** An unseen valid alternate signature on a live body costs at most one
      non-blocking derivation per `(nonce, sender)`, a busy slot consumes no allowance, a
      mismatch spends it, a third unfamiliar signature is terminal, and the exact resolved
      signature stays usable. (`NCH-39`)
- [ ] **CNF-66** Every protocol-valid Spend request pads to one payload length regardless of PIN
      length, every envelope pads to one length regardless of signature length, and neither
      secret-bearing buffer reallocates. (`NCH-21`, `NCH-22`, `WIR-17`)
- [ ] **CNF-161** Emitted sizes are exactly `NCH-43`'s. For a Spend and a Refresh of several shapes,
      the padded payload is `S + 912` and `S + 528` bytes, the envelope `511 + 4 × ⌈P / 3⌉`, and a
      Partial envelope 1 263 bytes, for the shortest and longest PIN, nonce and signature encodings.
      At the default `max_msg_bytes` a payload of 786 048 bytes is relayed and accepted by a peer,
      and one of 786 049 bytes is refused HTTP 400 at `SPN-5` gate 9 under either PIN before any
      decoded or padded buffer is allocated. A receiver refuses, before authentication, a body over
      the route's bound, reordered or spaced members and an envelope one byte short or long; and after it,
      before dispatch, a payload with whitespace inside the JSON, a pad byte other than an ASCII
      space, a pad before the closing `}` or a pad of another length. Each correctly signed bad
      payload leaves no Carrier, holder or partial behind. A receiver that trims padding and goes on
      fails. (`NCH-43`, `NCH-10`, `NCH-18`, `NCH-21`, `NCH-22`, `WIR-7`)
- [ ] **CNF-67** Each endpoint attempt carries a fresh envelope, the retry schedule of `NCH-8` is
      followed, a `RATE_LIMITED` wait does not advance the backoff, and a message past its
      deadline is given up. Check first delivery and retry after a sender view change using the
      exact recorded row, recipient and original queue entry. Change the row or recipient and
      assert refusal. A poisoned node withholds the row. Ordinary Lockdown permits the in-flight
      Escape combine. (`NCH-7`–`NCH-9`, `DUR-7`, `DUR-9`, `DUR-29`)
- [ ] **CNF-68** A partial on an unknown or expired candidate answers `UNKNOWN_CANDIDATE` (and
      the expired one is evicted, its unexposed reservation refunded when `POL-18` makes it
      refundable), a duplicate is an idempotent
      `ACCEPTED` that never displaces the first, and a partial of an Escape whose fire-time evidence
      fails is released to nobody. Deliver the same authenticated partial naming an expired
      unexposed Hot spend to frozen and ordinary twins before the horizon, with the same
      delayed-window exemption result. Compare the expired reply, single-candidate eviction, pending
      log and due refund. Repeat with effective time past expiry and the raw sample at expiry:
      the lookup evicts in both runs and the charge stands. (`NCH-24`–`NCH-26`, `POL-18`, `POL-21`,
      `SPN-41`, `DUR-21`)
- [ ] **CNF-69** A peer assertion or partial never authorizes a new signature or early release.
      A positive control shows the same listener parses a validated share from every honest
      node while the federation is whole. A relayed coordinator-authenticated request executes
      local ingress and may sign only after local acceptance. (`NCH-3`, `SPN-2`, `NCH-27`)
      *(reference: `wiretap_positive_control`; request-relay case requires separate evidence)*
- [ ] **CNF-169** Transport identity on routable endpoints. With five nodes on distinct non-loopback addresses
      and a manifest in `MAN-4`'s routable form, an honest spend, a refresh and a duress arm complete over TLS
      1.3 with both ends authenticated. A capture of every node-to-node link contains no plaintext request and
      no PIN, even with `payload_b64` decoded. A peer whose certificate is bound to no sealed channel key gets
      no HTTP response on `/channel`, on a healthy node and on a poisoned one, without consuming a concurrency
      permit or changing the replay log or quotas. Exercise the header bounds on an admitted connection to
      confirm their precedence over the poison answer. A member whose certificate is bound to its own sealed key
      and whose envelope names another member as `sender` is refused `UNKNOWN_SENDER`, though the envelope
      signature is valid for the named sender, after the preceding checks pass on a healthy node. With a
      poisoned critical lock and valid request headers, the same member gets the `API-23` answer before the body
      is read. A connection that arrives at an address the manifest does not pin for the node, and a plaintext
      connection, are served nothing. A sending node whose peer presents a certificate bound to another key
      sends no request byte. A manifest that mixes loopback and routable endpoints is refused by every phase of
      the validator, and a node whose first endpoints in the manifest are not, in order, the ones it was started
      with refuses the endorsement, under the loopback form even when a later endpoint carries its port. Every
      certificate of `WIR-42`'s `tls_binding` vector gets its published class from the node's classifier; a
      handshake that offers only another protocol version, cipher suite, group or signature algorithm fails, and
      no session is resumed. A peer whose Certificate message carries its valid leaf and then a second
      certificate, the leaf again, or bytes that are no entry fails the handshake, as server and as client. With
      the listening address of `MAN-45` a wildcard address, a connection arriving at an address the node does
      not pin is closed before the handshake, and a served request names the pinned endpoint as the manifest
      writes it; a listening address that is a host name or whose port is not the first endpoint's, and one
      under the loopback form, refuse the start. (`NCH-44`, `NCH-2`, `MAN-4`, `MAN-11`, `MAN-45`, `NCH-5`,
      `OPS-51`, `API-1`, `WIR-38`, `WIR-39`, `WIR-42`)

## The HTTP API

- [ ] **CNF-70** Every route answers its documented status codes and bodies — 413, 408, 400, 500
      on `/sign`; 429 and 500 on `/pending`; the tagged 400/409/429 on `/channel`; 404 and 405
      elsewhere, both with empty bodies — and the `/sign` job detached by the handler deadline
      still commits its verdict. For a caller allowed on a route, a `?` after the path of any route
      except `/events`, with or without a query after it, answers 404. With otherwise valid headers,
      a `GET` announcing a body of 1 byte or of more than 1 MiB gets the same answer as a bodyless
      request and the connection closes without waiting for the announced bytes. With body bytes
      present, it still gives only that answer and closes. Malformed headers still receive
      `API-26`'s refusal. (`API-2`–`API-8`, `API-22`, `API-26`, `WIR-1`, `WIR-9`)
- [ ] **CNF-71** `/events` loses nothing and duplicates nothing across cursor reads, its cursor
      advances with nothing new, a re-scanned spend does not re-alert, and eviction at 1 024
      releases the key. (`API-17`, `API-18`, `WTC-20`)
- [ ] **CNF-72** Loopback `/healthz` has exactly the fields of `API-19`'s loopback fixture. The heartbeat is bucketed to 10 seconds,
      published by the deadline driver alone, and never regresses on a backward clock step;
      `vault_wallet_serving` reads `false` against a backend started with `-disablewallet` and
      the node logs one warning at boot. `history_used` is 0 at a new guardian. With the
      counters of the accounting component set directly, for each of `STO-7`'s five ceilings with the others
      empty, the least charge that reaches 50, 80 or 95 percent gives that value and one unit less gives the
      one below. At a guardian whose next request reaches 50, it stays 0 after a request refused before its user
      signatures verify, after an exact replay, after the prune of a replay key and after a certificate is committed, and becomes 50 with a fresh
      request, also when a later check refuses that one. (`API-19`, `API-20`, `STO-7`, `WTC-3`)
- [ ] **CNF-73** A concurrent `/pending` read is shed with 429 immediately, the permit survives
      the poller disconnecting, and a poisoned lock answers 500. (`API-22`)
- [ ] **CNF-74** A request body with an unknown or duplicate member at any depth, or an outer
      tag other than `spend` or `refresh`, answers HTTP 400 under both PINs, and a client ignores an
      unknown member in a response. The retired `signed_psbt` response shape does not decode, and a
      body without `escape` does not decode. (`WIR-4`, `API-5`, `API-9`, `API-10`,
      `API-12`)
- [ ] **CNF-75** Decoder robustness: arbitrary bytes, near-valid bodies with one field replaced,
      one byte flipped or a truncation, and authenticated garbage — a correctly signed envelope
      or request whose payload is noise — never panic at any parser, and the near-valid corpus
      asserts the EXACT reject reason. (`API-5`, `NCH-18`) *(reference: `prop_decoder`,
      `prop_decoder_robustness`)*

      Add a `non_witness_utxo` with a consistent parent to an otherwise accepted request's
      spend, Escape and refresh PSBT in turn. Each answers HTTP 400 at its existing decode step,
      after the same earlier gates, with an `API-3` error body whose detail text is not asserted:
      the nonce stays consumed, nothing is relayed or staged at decode, and no replay-log entry is
      written. At gate 17 the response is identical for either valid PIN when the earlier gates
      pass. A refresh reaches its decode step without PIN work. After the stripped request is
      accepted, its parent-bearing copy under a fresh nonce fails at decode and replays no verdict, while the
      stripped request still replays its first `Accepted`. A relayed copy that fails a peer's gate
      17 this way is answered `ACCEPTED` with no holder counted, while a payload that is not a
      tagged request still answers `MALFORMED_PAYLOAD`. Repeat the PSBT cases above with, in place of the
      parent, an empty and a nonempty `PSBT_IN_FINAL_SCRIPTSIG`, an empty and a nonempty
      `PSBT_IN_FINAL_SCRIPTWITNESS`, and an empty, a truncated and a foreign `PSBT_IN_WITNESS_SCRIPT`.
      Repeat them with a `PSBT_OUT_BIP32_DERIVATION` keyed by a 65-byte key, by 33 bytes that are no
      point, and with a value of three and of five bytes. An otherwise acceptable request passes with the
      sealed witness script and without the field. Repeat them with a length of each kind written as a longer CompactSize
      than it needs: a key's, a value's, a field's type, the end of a map, and the script's inside `witness_utxo`; both programs refuse
      every one (`WIR-5`).
      (`SPN-5`, `SPN-8`, `SPN-43`, `API-5`, `NCH-27`)
- [ ] **CNF-162** Under the loopback form, with 128 TCP connections held open across all routes, one more
      is not served until one closes. Under the routable form, keep 128 connections that never start a
      handshake arriving from an address that is no member's, each replaced when it closes: every arrival
      beyond 96 is closed at once and not at a deadline, each of the 96 is closed within 5 seconds of its
      arrival, and meanwhile a relay from each other member's address is served. Then hold a member's
      whole part of the share the same way:
      one more from that address is closed, and another member's relay is still served. An arrival from a
      member's address that presents no certificate bound to a member is dropped on `/channel` as from
      anywhere else. A peer host name that does not resolve does not stop the start. A node that assigns
      the share after the handshake fails. Headers of exactly 16 KiB are accepted and one byte more answers HTTP 400; headers
      completed within 5 seconds are accepted and slower ones answer HTTP 408, a caller among them whose handshake
      ends 3 seconds after its arrival and its headers 3 seconds later, both with `API-3`'s
      error body. Each check fires before any body byte is read, consumes no nonce and no PIN
      attempt, and gives the same result whichever PIN the unread body carries. A node that reads
      the body first, or bounds connections per route, fails. (`API-26`, `API-3`)
- [ ] **CNF-170** Authenticated read surfaces. For requests that pass the method, path and header checks,
      `/pending`, `/events` and `/healthz` on a non-loopback listener each answer HTTP 401 with an empty body to
      a caller with neither a certificate bound to the sealed coordinator auth key nor the read credential. The
      answer is byte-identical across the three routes and across a Normal run and a Duress run, an armed node
      and an idle one, a locked-down node, a poisoned node, and a node whose `/pending` snapshot permit is held;
      its latency does not depend on the sign lock being held. A caller with either credential gets the loopback
      answer on every node directly, which is the poll of `OPS-2`. The read credential is refused as a
      coordinator signature and as a PIN, and a member's channel certificate does not authenticate a read. On a
      loopback listener the three routes answer with no credential. Compare the 401 byte for byte with `WIR-40`,
      including with two authorization headers, another scheme, uppercase hex, or a credential provisioned only
      on a different node. Exercise ASCII case folding of the header name and whitespace at the ends of its
      value. On a routable listener `/sign` from a caller whose certificate is not bound to the coordinator auth
      key, and `/channel` from one not bound to a member's channel key, get no HTTP response. The listener drops
      these at the request line before any further byte is read. With the correct certificate for a write route,
      a request carrying the read credential is dropped after the headers and before reading its body.
      `read_auth = true` under the loopback form refuses the endorsement, and a credential equal to the
      coordinator auth key's x coordinate, to the escape-operator credential or to a secret of the coordinator
      auth key refuses the preparation. (`API-27`, `API-1`, `API-3`, `WIR-40`, `MAN-46`, `SEC-20`, `OPS-2`)
- [ ] **CNF-145** Every refusal `code` the implementation can emit is one of exactly `API-13`'s
      set and every `check` one of exactly `API-14`'s, asserted by enumerating the
      implementation's emitters against the two lists — a string either side does not name is a
      defect in whichever is wrong, never a tolerance. `WRONG_DESCRIPTOR` and
      `escape_class_residual` are never emitted, and
      every `escape:`-prefixed check has its unprefixed twin. This is the API contract a second
      implementation matches, and it graduates to BLOCKING with the other wire items.
      (`API-13`, `API-14`, `POL-13`, `POL-14`)

## Manifest, configuration, ceremony

- [ ] **CNF-76** Changing any one preimage field — including the network byte, `policy_version`,
      either fire-time selector, and the allowlist's exclusion of the escape
      descriptor, and both refresh bounds — changes `manifest_hash`, and a node whose recomputed
      hash differs from `expected_manifest_hash` fails to start. A node refuses a config at any
      earlier schema revision as a version error before any other schema check, and an
      implementation refuses revisions 1–3 outright rather than carrying encoders for them.
      (`MAN-2`, `MAN-3`, `MAN-11`)
- [ ] **CNF-77** An endorsement that does not verify is refused by `setup` before it asks for a PIN, by offline
      verification, and by every guardian's preparation, each tested on its own; the channel carries none.
      (`MAN-6`, `MAN-30`, `MAN-36`, `NCH-5`)
- [ ] **CNF-163** One shared validator decides the sealed set in every phase. Run one corpus through `setup`, a
      guardian's endorsement and preparation, offline verification and live-vault construction: a valid set
      passes in all of them, and a fixture breaking one shared rule is refused for that rule in all of them, at
      the guardian by its endorsement, one fixture per rule, including a coordinator auth key equal to a
      recovery key and a sealed integer just above `WIR-1`'s bound. The guardian exercises that bound on TOML as
      well. A guardian that is asked to prepare such a fixture answers `check`, since it endorsed none. The
      endorsed phases also refuse a missing endorsement, one that does not verify, and, where a set is read, a
      `manifest_hash` that differs from the one recomputed, before any local check runs. A set that passes the
      shared rules, with one guardian's host value breaking one local check, is refused at that guardian alone,
      with an error naming the local check. A setup input that breaks one timing relation of `MAN-35`'s
      configuration check, each in turn at its boundary, is refused by `setup` before it sends the
      configuration, and by a guardian that is sent it all the same. A phase that skips a shared rule, or
      applies a stricter private copy of one, fails. (`MAN-41`, `MAN-6`, `MAN-9`, `MAN-10`, `MAN-11`, `MAN-31`,
      `MAN-35`, `WIR-1`, `OPR-13`)
- [ ] **CNF-78** On a test network the ceremony accepts a valid independent 2-of-3 escape descriptor and a valid
      independent single-sig escape descriptor, each supplied as `WIR-14`'s `escape_descriptor`
      alone, with the cosigners read from it (`MAN-26`). Also accept an otherwise valid independent
      descriptor with the schematic policy `wsh(or_i(pk(A),and_v(v:pk(B),pk(C))))`, substituting
      valid ranged extended public keys with origins for A, B and C. These letters are policy
      placeholders, not executable key strings. The case permits A alone or B and C together, with
      no single threshold over those keys. Its
      acceptance exercises `MAN-26`: "Subject to these bundle preconditions and all other ceremony
      validation requirements, including `MAN-27`, `POL-8` and all of `MAN-28`, the ceremony MUST
      accept any escape descriptor in the public grammar". `CNF-196` has what mainnet refuses.
      Refuse each of these accepted inputs once a separate cosigner inventory is added, even one
      that matches the descriptor: `MAN-27` says "A member the input schema does not list MUST be
      refused at every depth".
      Require evidence for every cosigner under
      `MAN-28`: "every compared key and its role, the scanned range and branches, the per-cosigner
      verdict and the overall verdict, and the residual limits of the check".
      Each negative case starts from an otherwise valid independent multisig bundle, changes
      only the condition under test, and places the offending cosigner beyond the first distinct
      descriptor key expression. Refuse a later cosigner sharing a
      master fingerprint with an earlier one; the same extended key, or one and its unhardened child, under two
      different fingerprints where the derived keys meet, also on one multipath branch alone; a key that meets
      another with the opposite parity. Accept `X/0/*` beside the extended key of `X/1` with `/*`, under two fingerprints:
      their sets do not meet, and the report states that limit. Refuse a later cosigner's derived key equal to a node key;
      and a later cosigner sharing a hot-wallet fingerprint. Retain cases for equality with the
      user, recovery and coordinator auth keys, for available ancestor-key overlap, and for
      derived or ancestor overlap with the hot wallet. Exercise overlap at the inclusive upper
      bound and on a non-first multipath branch. Omit or recompute the checksum when
      changing a descriptor so that these cases fail independence, not `MAN-39`'s checksum check.
      Refuse a mixed descriptor whose first key is ranged with origin and a later key is definite
      or origin-less; also refuse wholly definite and key-less descriptors, and equal escape/hot
      descriptors. These whole-descriptor cases use otherwise suitable inputs wherever the
      targeted defect permits them. A shared-seed case MUST exhibit a detectable key equality or
      fingerprint match, not demand detection of unrelated paths. The report carries `MAN-28`'s
      limit: "The evidence MUST NOT claim seed independence or physical device separation".
      (`DOM-11`, `MAN-26`, `MAN-27`, `MAN-28`, `MAN-39`, `WIR-14`)
- [ ] **CNF-196** The check of `MAN-51`, with valid ranged extended keys for A, B, C and D, `w` 2016 and `y` 52560.
      On `bitcoin` each case of the first three rows is refused and each of the last is accepted:

      | answer that is yes | descriptors |
      |---|---|
      | one key alone, and no lock | `wpkh(A)`, `tr(A)`, `tr(A,multi_a(2,B,C))`, `wsh(sortedmulti(2,A,A,B))`, `wsh(t:or_c(pk(A),v:pk(B)))` |
      | one key alone | `wsh(and_v(v:older(w),pk(A)))`, `wsh(or_i(and_v(v:older(w),multi(2,A,B)),and_v(v:older(y),pk(C))))`, `wsh(and_v(v:older(w),and_v(v:sha256(H),pk(A))))`, `wsh(and_v(v:older(w),or_b(pk(A),s:pk(B))))` |
      | no lock | `wsh(sortedmulti(2,A,B,C))`, `sh(wsh(sortedmulti(2,A,B,C)))`, `wsh(and_v(v:after(2000000000),multi(2,A,B,C)))`, `wsh(or_i(and_v(v:older(w),multi(2,A,B)),multi(2,C,D)))` and the same with its branches exchanged, `wsh(or_d(multi(2,A,B),and_v(v:older(w),multi(2,C,D))))`, `wsh(andor(multi(2,A,B),older(w),multi(2,C,D)))`, `wsh(and_v(or_c(pk(A),v:older(w)),multi(2,B,C)))`, `wsh(thresh(3,pk(A),s:pk(B),s:pk(C),sln:older(w)))`, and `wsh(and_v(v:older(x),multi(2,A,B,C)))` with `x` 2015, 65536, 67551 and 4196666 |
      | none | that last form with `x` 2016, 65535, 67552 and 4196667, `wsh(andor(multi(2,A,B,C),older(w),0))`, `wsh(and_v(v:older(w),thresh(2,pk(A),s:pk(B),s:pk(C))))`, `wsh(and_v(v:older(w),t:or_c(multi(2,A,B),v:multi(2,C,D))))` |

      `setup` names the answer. A guardian that is sent such a configuration answers `configuration` (`WIR-46`) and names it on
      its own screen. Offline verification refuses a set that is otherwise valid and names it. On `signet` all
      of them are accepted, and the warning names the same answers, or none for the last row. (`MAN-51`, `MAN-9`,
      `MAN-29`, `MAN-41`, `DOM-11`)
- [ ] **CNF-79** The ceremony refuses a federation shape other than `t ≥ 2, n = 2t − 1, n ≤ 15`
      — 9-of-17 and 1-of-1 by name — a ranged vault key, a zero-port endpoint or one outside the
      stage's transport form, two nodes on one port, and an escape bundle of the wrong role or
      without a descriptor. Refuse a cosigner inventory with missing, extra, repeated or
      mismatched entries, including a later entry's fingerprint inconsistent with its origin;
      a scalar fingerprint on a multisig descriptor; and a bundle carrying both fingerprint
      forms. Supply otherwise valid inputs with a host name, a missing or out-of-range port,
      noncanonical address or port text, a zone identifier or whitespace as the address of the chain backend at the
      guardian's start. Each fails the address-format check.
      An address in each canonical form passes that check.
      (`CHN-2`, `MAN-4`, `MAN-8`, `MAN-25`, `MAN-26`, `MAN-27`, `WIR-14`)
- [ ] **CNF-186** For an implementation that offers the option of `MAN-47`: from `WIR-44`'s two inputs the
      ceremony seals the published wallet policy file, descriptor and `wallet_id`. The same definite keys given
      without the option seal the same descriptor, `wallet_id`, manifest bytes and configuration, and no
      `wallet-policy.json`. Refuse at `setup`, each alone beside an otherwise valid input: a guardian's bundle
      whose `parent_pubkey` has a `/0/0` child that is not its `signing_pubkey`; every half-given option — a
      missing `user_xpub` or recovery entry, a `user_pubkey` or `recovery_pubkeys` beside the new members, and
      each new member without `wallet_policy` or with it `false`; a private extended key, a version of the other
      network kind or of neither, a bad checksum; an origin that is missing or has no path; a last path
      component that is not hardened; a depth or child number that is not the path's; and a path or wildcard
      after the key. (`MAN-47`, `MAN-27`, `POL-8`, `WIR-14`, `WIR-44`)
- [ ] **CNF-187** `setup`, offline verification, `backup verify` and every command that reads
      `wallet-policy.json` for its keys refuse the same corpus: a key whose `/0/0` child is another
      point, for the user, a guardian and a recovery key; two guardians exchanged in `keys`, in the
      template or in both; another threshold or lock; `/<0;1>/*` or `/<1;0>/*` in place of `/**`; a
      guardian item with
      another chain code, depth or origin; a third member, members in the other order, a space, a final
      newline, an escaped character. Refresh the index hash so that each reaches this check. A set
      holding the file without an index entry, and an entry without the file, are refused. Offline
      verification passes a set whose index has only another file's hash wrong. A file whose
      user-key origin has only another fingerprint passes, because nothing binds that field. The
      configuration and the setup's requests carry nothing of the file, and a submit or `freeze` of a signed request
      succeeds while the file is damaged. (`MAN-48`, `MAN-33`, `MAN-41`, `OPR-92`, `OPR-94`)
- [ ] **CNF-188** With the option, the independence check refuses, each alone in an otherwise valid
      input: the user key and a recovery key, two recovery keys, and a vault key and an escape cosigner
      sharing a fingerprint; a recovery key sharing one with the hot descriptor; one account given for
      two vault keys, or given as an escape cosigner or a hot descriptor key; an escape or hot key that
      derives a vault key's `/0` or `/0/0` child; and a coordinator auth key equal to a parent public
      key. The user key, or a guardian's, sharing only a fingerprint with the hot wallet passes and is
      recorded in `independence.txt`. (`MAN-28`, `MAN-47`, `DOM-12`, `DOM-14`)
- [ ] **CNF-81** Only `bitcoin`, `signet` and `regtest` are accepted as the network, with every
      alias, testnet and custom signet refused naming the allowed set; the code bytes are `1`,
      `2`, `3`. (`MAN-14`, `WIR-27`)
- [ ] **CNF-82** `setup` interrupted before it publishes the set leaves no `sealed/`, and after it one complete
      set. A setup that fails before every guardian is ready creates no output folder. An existing output folder
      is refused before any guardian is paired, even an empty one. On a filesystem with meaningful mode bits,
      run `setup` under both `000` and `0777` umasks and check each directory and file for `MAN-32`'s modes. A
      readable copy of the sealed set with other modes still passes artifact verification. (`MAN-31`, `MAN-32`,
      `OPR-80`) *(reference: the staging fail-point seam)*
- [ ] **CNF-83** `key new` and `escape-wallet init` create each secret file owner-only from its first byte,
      never over an existing file and never through a symbolic link. Every file `setup` writes is public, but
      for the read credential's own file: the sealed set holds exactly `MAN-33`'s files, `backup-index.json`
      names every other file with its SHA-256 and `manifest_hash` as its generation, and a search of `sealed/`
      and `record/` for the bytes of each PIN, credential, pairing secret and private key used finds none.
      Offline verification refuses a `configuration.toml` that names a credential. A setup input carrying any
      member its schema does not list, a credential included, is refused by `setup`. For each file in `MAN-33`'s
      size table, exactly the maximum passes the size check and one byte more fails before parsing or writing
      the file. Each current JSON artifact is refused for invalid UTF-8 or a repeated member name at any depth,
      and for a numeric token just above `WIR-1`'s bound or with a fraction or exponent. Rendering `WIR-14`'s
      input with the bundles of `WIR-47` reproduces `WIR-15`'s block byte for byte. (`MAN-27`, `MAN-29`,
      `MAN-33`, `MAN-34`, `MAN-35`, `WIR-1`, `WIR-14`, `WIR-15`, `WIR-47`)
- [ ] **CNF-84** `setup` reads each PIN twice, once for the whole vault, with echo suppressed on a terminal and
      after every guardian has endorsed. Two entries that differ, two equal PINs, an empty one and one of 64
      bytes are each refused before anything is sent, and a guardian that is sent equal ones or one of 64 bytes
      refuses the preparation. The guardian never asks for a PIN. A probe of both processes' memory finds
      neither PIN, in the coordinator after every guardian is ready and after a setup that failed, and in a
      guardian after its preparation has ended, outside the TLS library's buffers that the program's documents
      name. While a preparation waits for the backend, both programs hold its PINs in locked pages only, with
      the same exception. No signing secret, channel secret, PIN, PIN digest or credential appears in any file,
      log, error text or output stream of either program, but for the read credentials in their own file
      (`MAN-46`), which `setup` refuses to put inside `--out`; and a configuration without the held key is
      refused at the endorsement naming the cause. (`MAN-16`, `MAN-18`, `MAN-20`)
- [ ] **CNF-85** The two PIN digests carry distinct fresh salts, no role label and a random order,
      and live only in the guardian's locked memory; equal salts refuse the preparation; and the Carrier
      KDF uses the maximum parameters of both slots with a fresh per-boot salt. (`MAN-21`,
      `MAN-22`)
- [ ] **CNF-174** The setup interface. Before its start a guardian answers the four requests of `WIR-46` and
      nothing else, over TLS 1.3 on a loopback endpoint too: plaintext, and every route of `API-2`, get no
      answer a serving node would give. Without the secret of the pairing code a `pair` is closed with no
      response. After a pairing, each other request from a caller with no certificate, with one bound to another
      key, with one bound for another guardian and with one under a tag of `WIR-39` is closed with no response
      before its body is read. A coordinator whose connection reaches another TLS key than the code's sends no
      byte. Each request over its bound of `WIR-16`, one with a required member missing, one with a member added
      or repeated, one that stops in the middle of its body and stays open, one that ends its input there and
      still reads, and one sent while another is in work get their status and word of `WIR-46`. While a caller
      without the secret holds a `pair` body open, the coordinator's request is answered. Once the guardian
      serves, each of the four paths answers 404, also to the coordinator's own certificate. (`MAN-43`,
      `WIR-16`, `WIR-45`, `WIR-46`, `API-1`, `API-2`, `API-26`)
- [ ] **CNF-175** Each retired key in `MAN-44`, added on its own to an otherwise valid
      configuration, is refused at
      endorsement with an error naming that key, not as an unknown key. (`MAN-44`,
      `MAN-7`)
- [ ] **CNF-176** A guardian asked to endorse or prepare a configuration for `network = "bitcoin"` refuses when
      it was started without the explicit pilot setting and proceeds with it, and no message of the setup and no
      configuration value sets it. A `signet` or `regtest` configuration needs no setting. A guardian started
      with the override of `MAN-38` refuses the same configuration with the setting too, at the endorsement and
      at the preparation. (`MAN-14`, `OPS-41`, `MAN-38`)
- [ ] **CNF-177** One start in a guardian's life, and a refused one is not a death. Prepare a guardian, and then
      refuse it a preparation once at each check — another check digest than that of the last endorsed
      configuration, an endorsement that does not verify, an unreachable backend, a backend on another chain, a
      PIN of 64 bytes, a missing and an unasked read credential — and show the guardian still alive, no longer
      prepared for the first attempt, and a corrected preparation and start serving on the listener it held from
      the beginning. A start before any preparation, one with the attempt of an earlier preparation, one after a
      refused preparation, one after a new endorsement and one after a refused endorsement are each refused. A
      body that does not decode leaves the preparation as it was, and its start is taken. Once serving, the
      guardian takes no further request of the setup. After it dies, a guardian started with the same host
      values draws other keys, and refuses the vault's configuration. (`MAN-36`, `MAN-25`, `STO-5`)
- [ ] **CNF-192** The endorsed configuration. Have a guardian endorse a configuration, then another that differs
      from it in one value the manifest hash leaves out: each timing value, one value of the PIN attempt budget,
      the escape operator's endpoint. The guardian takes a preparation with the digest of the last one and
      refuses one with the digest of the one before. One it was never asked to endorse is refused, and a
      configuration that is right in everything, its manifest hash included, but names another coordinator key
      than the one that paired the guardian gets `coordinator-key`. (`MAN-30`, `MAN-36`, `MAN-50`)
- [ ] **CNF-193** The pairing code. Each code of `WIR-47` reads as published, and each refused text is refused
      before any part is used. Two guardians show different TLS keys and secrets, and neither program writes the
      code to a file; the coordinator never prints it, in an error either. A guardian whose output for the code
      is a regular file does not start. A repeated pairing by the same coordinator key gets the same bundle, and
      one by another key gets `paired` with the right secret and no response with a wrong one. A pairing with
      another protocol version is refused. Each binding of `WIR-47` has its published verdict. (`MAN-49`,
      `MAN-25`, `MAN-17`, `WIR-13`, `WIR-45`, `WIR-46`, `WIR-47`)
- [ ] **CNF-194** The guardians start together or not at all. Let one guardian, each in turn first, middle and
      last, refuse its pairing, its endorsement and its preparation, answer nothing, and die before each of
      these three: `setup` starts no guardian, writes no set, and a later run with the same key and the living
      guardians succeeds, with other PINs too. Lose the answer of a start that the guardian took, and one that
      it did not: `setup` exits `0` both times with every guardian serving. Kill a guardian after another one
      started: `setup` does not exit `0`, and says to stop every guardian and begin again, at most 300 seconds
      after the first start. Run two setups at once with the same key and different PINs, so that each gets
      every guardian's readiness and each then starts some of them: neither exits `0`. Run a second setup up to
      its starts while the first one reaches its end: the second does not exit `0`, names the other run, and
      does not say to stop the guardians without that condition. Do so also when each of its starts fails
      because the guardians serve the same sealed manifest already. Interrupt `setup` after its first start: it
      says to stop the guardians, with the same condition. Interrupt it after it wrote the set and before its
      first start: it says that it started no guardian. Both times it says not to fund the vault, and names for
      removal the set and the read-credential file that it wrote. End a guardian under the loopback form when it
      has been started, and let another process answer `/healthz` at its port without `setup_attempt` and with
      another value: `setup` does not exit `0`. (`MAN-24`, `MAN-31`, `MAN-36`, `API-19`, `OPR-89`, `OPR-4`)
- [ ] **CNF-195** The check code. For `WIR-47`'s configuration both programs show the published code. Every
      guardian of a setup shows the same code as the coordinator, a change of any one value of the configuration
      changes it, and the endorsements do not. Each guardian's screen has every value that `MAN-50` lists, in
      days, satoshis and seconds a person can read, and no PIN. The coordinator shows its values and the code,
      and takes no PIN before a typed `yes`. Give the coordinator the code of a guardian that is not the
      Operator's: the guardian whose code was replaced shows no check code. (`MAN-50`, `MAN-29`, `WIR-45`,
      `WIR-47`)
- [ ] **CNF-86** Every load-time inequality of `MAN-9` is refused at its boundary and accepted one
      unit inside it, including the channel-gated ones only when `[channel]` is present.
      (`MAN-9`)
- [ ] **CNF-137** `policy_version` is manifest-sealed: `setup` sends one configuration to every guardian, and a
      node whose configured value differs from the federation's recomputes a different `manifest_hash` and
      refuses the endorsement. Demonstrate the reason it exists separately, and note that the obvious test does
      not reach it: once `policy_version` is sealed, two nodes differing in it also differ in `manifest_hash`,
      so a relay between them is rejected `WRONG_MANIFEST` at the envelope (`NCH-18`) long before any candidate
      lookup. To exercise the underlying failure, hold the channel's manifest identity constant and perturb only
      the value each node bakes into the commitment: the two then compute different `commitment_id`s for
      identical transaction bytes, both answer `Accepted`, and each one's partials draw `UNKNOWN_CANDIDATE`
      until the sender's message deadline lapses, so quorum forms only inside a group that shares a value and
      reaches `t`. Arming and Lockdown at `T` still work throughout, because a relay is matched to its Carrier
      by coordinator nonce (`NCH-32`). (`MAN-2`, `MAN-11`, `MAN-27`, `CHN-24`, `API-15`, `NCH-24`)
- [ ] **CNF-138** Both refresh bounds are manifest-sealed: a node whose `refresh_min_interval_secs`
      or `refresh_max_feerate` differs from the federation's refuses to start, and
      `refresh_max_feerate = 0` is refused at load rather than silently stranding the vault.
      Neither `REFRESH_FEE_EXCEEDS_CAP` nor `REFRESH_TOO_SOON` propagates — both are read from
      state every honest node shares — and `REFRESH_SUBORDINATED` still does, because the pending
      log and the in-flight marker are the per-node inputs the refresh path has left. The ceremony writes one value for
      each bound into the configuration rather than defaulting it. (`MAN-2`, `MAN-7`, `MAN-9`,
      `MAN-27`, `SPN-43`, `SPN-46`, `SPN-47`)
- [ ] **CNF-139** Refresh age is read from the chain and from nothing else, and a node holds no
      refresh log. With every node at the same tip: a coin whose creating transaction confirmed
      one second of MTP short of `refresh_min_interval_secs` ago is `REFRESH_TOO_SOON` on every
      node and admissible on every node at equality; an unconfirmed input is refused; and the
      alternation trace of `ADR-0019` (`F52`) — one compromised signer rotating which honest node
      co-signs — stops at its second link on every honest node, because the first link's output is
      younger than the interval on the chain they all read. A refresh signed but never confirmed
      leaves no chain trace, so its higher-fee replacement over the same inputs is accepted,
      assembled over the resident as a replacement (`WTC-25`), and enters the mempool by BIP125
      (`CHN-18`): that is the replacement path end to end, and an implementation that keeps a
      private acceptance record and refuses it, or reads the resident's inputs as spent and cannot
      assemble it, has reintroduced the defect. The replacement's inputs read ABSENT from a
      mempool-inclusive prevout fetch while the resident is in the mempool; the age is nonetheless
      read from the creating transaction's confirming block by txid and the replacement is admitted
      — an implementation that reads age off the prevout fetch's confirmed flag refuses it
      `REFRESH_TOO_SOON` and has made the verdict depend on its own mempool. Any transaction
      with more vault-derived outputs than inputs is refused `transaction_class` (`CHN-30`), a Spend
      that is otherwise valid leaving no replay entry (`SPN-24`), and a refresh with more than 24
      inputs is refused (`SPN-44`). (`SPN-46`, `SPN-47`, `WTC-1`, `ADR-0019`, `F52`)
- [ ] **CNF-171** The default export window. A configuration that omits `combine_slack_secs` and
      `delivery_horizon_secs` runs with `MAN-7`'s defaults. With `[escape_operator]` configured, a node whose
      `delivery_horizon_secs` equals or exceeds its `combine_slack_secs` refuses to start with its own distinct
      fatal error, at equality too; the same timings with no `[escape_operator]` start. One that omits
      `hold_secs` or `duress_delay_secs`, or sets the delay to 0, refuses to start. `setup` takes an input
      without either, or without one of them, and writes 21600 for what is missing and the given value for the
      other into the configuration. Its output shows both values and says that the contacts learn of the coins
      and not of the PIN. With a Hold of 120 seconds, a margin of 60 and a delay of 21600 it shows a quiet time of one
      minute before it pairs with any guardian, goes on after `yes` and stops at anything else, on `bitcoin` and on `signet`;
      with a Hold below the margin it shows zero; with a Hold equal to the delay it does not ask. For an escape descriptor
      whose `older` has the argument 2016 it shows 2016 blocks, for
      4194305 it shows 512 seconds, and for 65536 that the lock enforces no wait. On `network = "bitcoin"` a
      node with the table refuses to start with its own distinct fatal error, and `setup` refuses an input with
      it; the same values on `signet` pass. A table that lacks the recipient or the link, or carries anything
      else, a credential included, is refused, and so is the table at a guardian started without the credential
      and a configuration without the table at one started with it. Adding, replacing or removing the table
      changes neither `manifest_hash` nor `wallet_id`, no ceremony artifact carries its credential, and a
      test-network set verifies offline with or without the table. On a default-configured vault with the table
      the interval is `(T + 60, T + 180]`: a finalized CPFP Escape is exported one second past its open end and
      at its closed end, and is not exported at its open end or one second past its closed end. (`MAN-7`,
      `MAN-9`, `MAN-27`, `MAN-29`, `MAN-42`, `MAN-41`, `DUR-38`, `SEC-37`, `WIR-14`)

## Chain and watchtower

- [ ] **CNF-87** A backend on the wrong chain, on a custom signet, on signet with no challenge, or
      reporting a challenge on a non-signet chain is refused at startup before any other check;
      initial block download, a missing or unsynced transaction index, and an incremental relay
      fee above 1 000 sat/kvB are refused after it. (`WTC-3`)
- [ ] **CNF-88** A Recovery-path spend is classified from the empty branch selector in the
      witness and takes precedence even when its txid is authorized; a vault spend the node
      REFUSED alerts as unrecognised; a spend the node accepted does not. (`WTC-17`–`WTC-19`)
- [ ] **CNF-89** Start far above genesis. Assert the first read range starts 144 blocks below the
      startup tip and a theft in the next block alerts by the second pass. Place a spend below the
      start height and require no read or alert for it on startup. Replace a scanned block and
      re-land its spend at or below the old cursor. Assert rewind and classification. In separate
      runs replace every anchor, shorten the tip enough to lower the reset height, and inject
      a panic during the final tip comparison. Assert the reset height in each run by block
      call trace. Confirm a theft below the startup height on the shortened chain and require an alert
      from the lowered reset range. Fail each of the three range proofs in turn and assert no cursor advance or
      alert. An extension during a scan keeps the pass. A replacement of the captured tip
      discards it. Capture tip A. Serve the scan, and any check of
      the range's end made before the tip comparison, from fork B, which shares the range's expected
      parent and differs at its last scanned height. Return to A for the tip comparison and keep A
      active to the end of the pass: the pass is discarded, the cursor does not advance, and no spend
      that only B holds alerts or settles, both when the range reaches A's height and when it ends
      below. When the range reaches A's height, the result is the same if the chain is back on B for
      every read after the tip comparison.
      On a startup chain shorter than the lookback, include genesis. Extend a chain beyond one
      pass and fail a block read in a later pass. The same range is retried, no committed pass
      is read again, and an earlier alert is visible before catch-up completes. (`WTC-12`–`WTC-14`, `DEF-6`)
      *(reference: `reorg-watchtower-cursor`)*
- [ ] **CNF-90** A package is the candidate alone, its unconfirmed ancestors are resident and
      authorized, more than 24 ancestors is refused, a replacement spends exactly the resident
      Refresh's ordered outpoints, and the acceptance test lists the candidate alone and tolerates no
      rejection. With an unconfirmed parent resident, the candidate still gets a verdict of its own.
      (`WTC-23`–`WTC-26`)
- [ ] **CNF-91** The wallet birthday covers every output a reorg that leaves the settled block
      active can make live; the settled block is re-proved before the descriptors and again
      before the marker are imported; a repair never starts later than the wallet already
      covers; a wallet read is discarded unless the tip captured before it is still the tip after
      the reconciliation; a delta walk covers every height above the cache's anchor through the
      lesser of the tip captured when the walk starts and 32 blocks above that anchor, so that a
      block arriving during a discarded wallet read is walked, and a walk that covers less — a
      walk of no block below that tip included — is discarded for the cold scan; a refresh that
      finds the repair latch set and no cold scan published since it set cold-scans and starts an
      attempt, whatever cache it holds, where a scan already running when the latch sets may serve
      once its block is proved active, a new one is required if that block is proved inactive, and a
      check with no answer is repeated with the result kept. While that scan runs let new blocks
      arrive, and assert that the held cache is not advanced and that the scan replaces it. Assert
      that an active attempt excludes a second one, an unfinished wallet supplies no read, and a
      failed wallet operation preserves the latch and resumes without a second cold scan while its
      plan remains valid. Replace the settled block and require a new cold result. Clear the latch
      only after a completed repair. A wallet with no completion marker never latches.

      | Cache test with the wallet path unavailable | Required result |
      |---|---|
      | In separate runs replace the top 1, 2, 100 and 101 blocks of the cached chain, the anchor block included. | For the first three, read exactly the disconnected suffix by hash, then walk the active branch and match a fresh inventory at the resulting anchor without a scan. For 101, call the cold scan without disconnecting a 101st block. No fire read serves an intermediate stale inventory. |
      | Create and spend one vault output in a disconnected block, and spend a pre-fork vault coin in that block. Include an immature coinbase below the fork and another on the disconnected branch. | The same-block output and disconnected coinbase disappear, the spent pre-fork coin returns and the active immature coinbase stays counted. Match a cold scan. |
      | Omit one disconnected block, omit one input prevout, or replace the proved common block during disconnect before the forward proof, in separate runs. | No disconnected state is published. The refresh falls back to a cold scan. |
      | Let one disconnected block read time out, with the cache as the start and again with a finished scan whose anchor was replaced. | The cache or the scan is kept and that refresh requests a cold scan. The next refresh completes the repair without waiting for the scan to end. In a twin where the read never succeeds, the cold scan supplies the cache. |
      | Return a cold scan whose anchor has been replaced within the disconnect bound. Run again under a repair latch awaiting a cold publication. | First run recovers an active cache without importing from the inactive scan. The latched twin takes a new cold scan. |

      (`WTC-5`–`WTC-9`, `WTC-11`, `WTC-12`, `DEF-21`, `DEF-25`)
- [ ] **CNF-185** Drive the production scan supervisor and cache refresher with a controlled
      monotonic clock and scripted backend. Run the Operator rows through the real scan entry
      point. Record backend calls, connection lifetimes, cache anchors and wallet checkpoints.

      | Input | Required observation |
      |---|---|
      | A full scan advances slowly for several hours. Its consumer stops waiting after the first reported percentage. | A prompt syncing report includes that percentage. The original start connection remains open, with no duplicate start or cancellation. The node publishes only after the complete reply. With no prior cache, the fire read refuses throughout the wait. |
      | The scan captures A. More blocks arrive than two delta walks can cover, adding and spending watched outputs. | Publish A, then advance from each published anchor; the last cache matches the new tip and its complete inventory, including immature coinbase. At every stale intermediate anchor the fire read refuses without making a scan call. Replace A or shorten the chain below it beyond the disconnect bound in two twins and require that the result supplies no cache. In another twin, advance an existing cache during the scan and assert that publication does not roll it back. |
      | Several progress connections time out or drop while the scan connection remains open. | No stall or replacement start follows from the failed progress reads. A later complete result publishes on the original connection even without a final percentage. |
      | Drop the start connection while the backend remains busy, then release the reservation. | No result is inferred from status or installed. A fresh start succeeds after the reservation clears and supplies the only inventory. |
      | The backend ends our scan, but no reply arrives and the start connection stays open. In a twin do the same to one wallet history range. | After one stall window of samples that show no running operation, the loss is reported and a fresh start runs. Status supplies no result. The twin repeats that range from its checkpoint. A sample that shows the operation running restarts the window. |
      | A block read fails in a delta walk, so a cold scan of several hours starts. All later block reads succeed. | The next refresh walks from the cached anchor and the cache reaches the tip while the scan still runs. The scan's publication does not roll it back. |
      | A competing scan returns `−8` to our start. In a second case an idle status reservation does the same. | Wait and retry without aborting, consuming the stall retry, or publishing the other scan's result. A late abort after our scan has ended cannot hit a competing scan. |
      | Continuous valid samples show the same work position through the stall window. The next attempt takes longer than the first window to advance. | Warn, back off and retry with a larger window, then finish. Where cancellation cannot name the owned operation, show the warning and keep the connection open until the operation ends before retrying. |
      | Interrupt the wallet job after a committed range, first by replacing the background worker with its volatile state discarded, then by stopping Core during the next range. Include an import with its registration or marker reply lost. | Reconcile the actual descriptors and marker, retry from the first unproved range, and leave the wallet unusable until completion is proved. Completed ranges survive either interruption. A reported short range advances no checkpoint. The plan and checkpoints survive a repeated registration and are not among the wallet's descriptors. |
      | Replace the last checked history block while retaining S. Then load a wallet whose timestamp filter skips a block with a watched output. | The old prefix end supplies no coverage. The wallet cannot serve before the replacement and omitted history are proved; once served it contains that output. |
      | Load a wallet after months offline, with unavailable progress and a busy duplicate load. | The load connection survives the old deadline. No duplicate successful load or early wallet read occurs. After catch-up the reopened wallet accounts for deposits from the offline interval. |
      | Hold a quick reply open past 60 seconds, including a reply that drips bytes, during a progressing scan. | The quick call fails at its deadline and supplies no evidence. The next quick call can succeed. The scan connection stays open. |
      | Sample health before the first scan, during a scan, during catch-up, after a stall and at a ready tip. Repeat each with a pre-`T` armed twin and an idle twin, with the same cache inputs, backend replies, clock and refresh schedule. | The five states and chain-readiness boolean match `API-19`. With a stale cache and a running scan the state is `scanning` with its percentage. An unavailable sample uses `null` for percent. Simultaneously held node locks do not delay health. Complete response bytes match in the twins, and neither `/sign` nor `/channel` acquires a scan dependency. |
      | The Operator's scan takes hours and is anchored at A. Meanwhile more than 32 blocks arrive. They add vault outputs, spend scanned coins, create and spend one coin in the same block, and pay a coinbase to the vault. In separate runs truncate the scan reply or exceed its cap. | Progress is shown and the start call is made once. The walked inventory equals a fresh scan at the new tip, and the command succeeds from evidence reads that all fall inside one bracket at that tip. Truncated and capped replies supply no inventory. Ordinary query deadlines still apply. |
      | During the Operator's walk, serve in separate runs a block with the wrong hash, one with a vault deposit removed, and one whose previous block is not the inventory's while that block is still active. In another run let one walk call time out. | Each bad block is a refusal with exit `1` and no reported inventory. The timed-out call is reported and repeated, and the walk completes without a second scan. |
      | Answer an Operator backend call with one valid content-length and its exact body, and keep the connection open. In twins send one byte less, a second content-length in another letter case, or a transfer-encoding in another letter case, and keep it open; in another give a `/sign` reply the first form. In two more, close the connection one byte short, and send extra bytes after the body, once in the same read and once later. | The first completes at once and the program closes the connection. The first three twins do not complete before end of stream or the deadline, and supply no body. The short one is a lost connection. The extra bytes change nothing in either order. The `/sign` reply completes only at end of stream. |
      | A new block arrives inside each of four successive Operator brackets, then none does. In a twin the backend reports movement in three brackets while the tip stays the same. | No second scan is started. Each discarded bracket is reported, none of its evidence is reused, and the fifth bracket is accepted. The twin refuses with exit `1` after its third bracket. |
      | In an Operator bracket after a long scan, let one evidence call time out, one lose its connection, one answer error −28 and one HTTP 503. In a twin answer one call with another error. | Each of the four is reported and repeated, and the same bracket is accepted without a second scan. The twin refuses with exit `1`. |
      | Replace the Operator's scan block, in a second run a walked block with one at the same height and nothing above it, and in a third shorten the chain below the inventory. | The inventory is discarded and the loss reported. Only a new complete scan supplies the next one. |
      | Interrupt the Operator program during its scan, during the walk and during a bracket. After the first, run it again while the backend is still scanning. | Each ends with exit `1`, having composed, sent and deleted nothing, and says so. The first also says that the backend may still be finishing the scan. No abort call is made. The later run shows that scan's progress, waits for it to end, then starts its own and uses only its own result. |

      (`WTC-4`–`WTC-9`, `STO-14`, `API-19`, `API-20`, `OPR-32`, `OPR-50`, `OPR-82`, `OPR-84`, `DEF-23`)
- [ ] **CNF-92** Drive the production view, reservation, authorization and handoff with a scripted
      backend and trace the calls and effects.

      | Input | Required result |
      |---|---|
      | Thousands of unrelated residents with arrivals faster than a view takes. Repeat with the same named observations and an empty unrelated pool. | Both views and handoffs accept with the same named query counts. No full pool read. |
      | In separate runs change the tip, a cached coin reply, an authorized output reply, a target input reply, or an authorized ancestor's resident or confirmed status. Vary null, value, script and confirmed flag in prevout cases. | Inject each change across the collections, then in a separate run after preparation but before handoff. The changed collection or stale permit is refused. A second failed collection closes the view. No effect uses that evidence. |
      | Change a pinned local generation before each of reservation, authorization and handoff. | No effect uses the stale permit. |
      | Vary the standalone requirement while each fresh fee test still passes. Then move it across the exact final threshold, including after authentication for export. | The first handoff succeeds. The second refuses if the fresh applicable test fails. No below-floor submission or wrongly classified export. |
      | A retirement certificate takes multiple linked reads while unrelated arrivals continue. Extend its tip during collection in one twin, replace it in another. | Commit with the linked prefix proved at the current tip in the extension case. No commit on replacement. Assert the original scan range, byte and call charges. |
      | Force the retry and change authorization order and eligibility, including a new txid first. | Both looks stay within the original capped enumeration and shared byte and call allowances, counting failures. |

      (`WTC-10`, `WTC-15`, `DUR-22`, `DUR-29`, `DUR-37`, `DUR-38`, `STO-7`, `DEF-24`)
- [ ] **CNF-93** Against a live backend: exercise the whole-inventory refusal for a scanned
      mempool-spent coin outside the Spend case of `OPR-39`, and leave an immature coinbase out
      of confirmed composition instead of refusing (`OPR-33`):
      with one coinbase paying the vault script at 1, 99, 100 and 101 confirmations, and across a
      reorg that takes it from 100 back below 100, the coinbase is validated, then left out of a
      spend and its Escape below 100 and spent like any coin from 100; below
      100 a spend passes or refuses on `OPR-38`'s second coverage check, refusing with the height at which every
      counted coin has 100 confirmations, and refresh neither selects it nor refuses; over a scan
      holding only that coinbase, below 100 a spend refuses and refresh is the no-op,
      exit `0` with no authorization and the coin counted as held back; it
      prices both shapes at their preflighted vsizes, and leaves the backend's UTXO set and
      mempool unchanged. Exercise `OPR-32`'s "closed,
      read-only set of exactly eleven methods"
      using its method inventory. For spend, exercise `OPR-33`'s "no composer omits a scanned coin
      from that validation"; Spend selection is in `CNF-157`. For refresh, exercise its "The entire
      stable confirmed inventory MUST be validated before any refresh filtering"; eligibility
      scenarios live in `CNF-151`. Exercise `OPR-33`'s "rejects duplicates, off-script records and
      an empty set", "runs the zero-amount two-shape preflight", and "every closing value and script
      equals its opening read". Refresh measures `OPR-35`'s vsize bound per batch, never one shape
      over the whole scan; its large-inventory case is in `CNF-151`. Shared evidence, retry and
      initial-block-download cases live in `CNF-151`. On the confirmed path a correct header must
      not bypass a missing mempool-inclusive candidate, an opening-value mismatch or a closing-value
      change; `OPR-34` requires "refuse the WHOLE inventory". For `OPR-39`, spend a 1,000,000-sat
      root whose resident authorized Hot parent pays an external destination and leaves a
      900,000-sat vault leaf. Exercise the same shape with a Normal witness and a zero-block
      relative sequence. Include a verified 1,000-sat immature coinbase and count it under `OPR-38`
      without spending it. Assert that one targeted mempool-only lookup returns the complete
      parent and only a positive same-tip `gettxout` yields the leaf, with full parent at the
      signer and the parent field stripped on the wire. Add a mature confirmed 546-sat coin
      read live and assert it is an optional input; repeat with a parent spending two mature
      roots, both reading null, and assert one lookup on the first in canonical order and no
      closing read for either. Refuse before signature and PIN for a parent input outside the
      scan, a null root the parent does not spend, a parent input whose root read live, a
      second vault output, missing or invalid
      Normal witnesses, a changed txid or value, and a same-tip confirmed or missing leaf.
      Discard a bracket with a positive leaf tagged to a different tip, even if the tip
      returns to the opening hash. Refuse a missing method or
      options, a malformed or over-cap reply, a different outpoint echo, and a reply carrying
      only one spending field. With a null root and no spender, verify `vault coin unavailable`
      states no cause and no advice to wait. A same-tip confirmed or
      mismatched leaf is inconsistent backend evidence and must refuse as such. Check the distinct operator
      reasons and absence of a retry or diagnostic tip read on a refused shape. Verify the
      confirmed and Refresh paths do not call the lookup.

      Mine the verified parent between the spender lookup and leaf read. The positive leaf
      now has one confirmation and a different tip. Assert that the composer discards the
      whole bracket without a closing or diagnostic read, walks the new block without a second
      scan and starts a fresh confirmed bracket. Verify that the confirmed inputs, full previous
      transactions and
      values all come from that new bracket, including a second mature coin that confirmed
      in the new block. Use only the newly checked confirmed inventory. Exercise the same
      retry with a different-tip leaf that is still unconfirmed. Then interleave an observed
      chain-read tip change with positive leaf tip changes, with the tip back at the same hash
      each time. Exhaust the shared limit on the third bracket at that tip with a leaf mismatch,
      report `unconfirmed vault view changed` and exit `1` before signature, PIN or ingress.
      There is no fourth bracket. For a null leaf, or
      a parent mined before the tipless lookup returns no spender, provide no other observed
      tip movement. Assert terminal refusal with no extra tip read and no new bracket.
      (`OPR-33`, `OPR-39`, `OPR-43`, `OPR-50`, `OPR-82`)
      For the accepted one-parent shape, keep the correctly proved 900,000-sat leaf live on a
      node that did not accept the parent and on a node that did. In a normal-PIN run with an
      opened, due candidate and current prevout evidence, assert release on both nodes. With an
      exact quorum, observe assembly refusal on the first node and admission to the backend
      package test on the second. Hold shared chain evidence stable and check the first refusal
      before any send can settle it from network observation. On collection of an exposed,
      unbroadcast booking, verify the reservation still waits for ledger release. Confirm that
      composition success does not imply confirmation and that an inconclusive watch does not
      authorize reissue. The multi-node release and assembly case requires separate evidence
      from the composer checks. (`SEC-9`, `DUR-29`, `SPN-39`, `WTC-24`, `POL-18`, `POL-19`, `OPR-51`)
      Both size bounds refuse before allocation,
      an absent fee estimate yields a zero rate rather than an invented floor, and a destination for another
      network is refused before any chain read. (`WTC-28`, `CHN-18`, `CHN-19`, `CHN-20`,
      `CHN-21`, `OPR-32`, `OPR-33`, `OPR-34`, `OPR-35`, `OPR-36`, `OPR-37`, `OPR-38`, `OPR-39`,
      `OPR-65`) *(reference: the `core-view` CI leg)*
- [ ] **CNF-157** Against a live backend at 2-of-3 with a 95% coverage seal and an Escape rate
      equal to the fee rate, exercise bounded selection: forty confirmed 100,000-sat coins at
      1 sat/vB select all forty; one 100,000,000-sat coin and 100 deposits of 330 sat at
      232 sat/vB select the large coin alone, and the 33,000 sat left out still count in the
      floor; one 10,000,000-sat coin and 699 deposits of 546 sat at 1 sat/vB, whose all-input
      set exceeds 100 000 vB, select 598 inputs when the wire projection passes. Assert the
      required pending change is in every candidate, both members of the pair and the
      signer's group, and that equal-delivery candidates break ties by input count and then
      canonical outpoint list. With 700 coins of 100,000 sat, refuse with `no covering set
      exists`; with a payment above the whole inventory, `the payment cannot be funded`; with
      1,025 scanned rows, the budget refusal naming the row limit before any per-coin read.
      Check that no budget carries over from a discarded bracket or grows with the number of walked
      blocks. Charge every budget before its call or allocation and refuse before the preview, the
      user key, the PIN and ingress, naming no outpoint. Exercise a fresh bracket after tip
      movement that selects different inputs and previews only the final bracket. Check each
      Spend-notice condition, including item 17 for a left-out former change below 10
      confirmations, item 19 and the wallet-floor counts-once sentence on a Spend that requires
      pending change (the sentence alone when nothing is left out and no immature value is
      present), and the absent items; the notice sits in the checked preview flush and
      outside the byte-for-byte comparison.
      Compose both delivery forms of `OPR-38`: the CPFP form refuses when no integer rate at or
      above the sealed floor gives a fee strictly below the current standalone requirement, and the
      notice names the form chosen. With the sealed `network` `"bitcoin"`, coins from which the CPFP form
      alone can be composed give a refusal and no file. Let the highest-ranked candidate have a `hot_charge` one satoshi
      above `hot_max_per_tx` while a lower-ranked one fits: the command refuses naming both numbers and
      composes nothing.
      (`POL-11`, `OPR-35`, `OPR-38`, `OPR-39`, `OPR-43`, `OPR-46`,
      `OPR-83`, `OPR-84`, `OPR-85`)
- [ ] **CNF-166** The escape wallet turns an exported parent into a confirmed exit, against a live
      Bitcoin Core 31.0 whose mempool minimum is above the parent's feerate and not above the
      package's. It builds one child spending the exported parent's escape output, with and without
      added confirmed escape-wallet inputs, pays a non-dust output to the escape wallet, and submits
      the parent then the child in one `submitpackage`; both per-transaction results match the
      identities it submitted. It submits nothing for a fee above the operator's maximum, a dust
      output, an added input that is unconfirmed or not the escape wallet's, or a parent that
      differs from the export. A child whose own feerate is above 0.10 BTC/kvB is accepted, a
      package above 404 000 weight units is never submitted, and with the backend's floor above
      `--package-feerate` the package pays the floor or, above the maximum, is refused. It reports
      the package unavailable when either result is missing, rejected or names another transaction,
      the overall reply reading success included, and when the backend lacks the call. After a
      failure every node is still latched, and no message calls local acceptance propagation or
      confirmation. (`OPR-86`, `DUR-38`, `DUR-7`)
- [ ] **CNF-154** With one coinbase output paying the vault script at 1, 99, 100 and 101
      confirmations, and across a reorg that takes it from 100 back below 100, the wallet path,
      the delta walk and the cold scan each serve the same vault-unspent cache, holding that
      coinbase whenever it is confirmed, and the same `DUR-24` verdict on one Escape. The wallet
      listing is exercised whole, its since-block reconciliation included. (`WTC-3`, `WTC-5`,
      `WTC-6`, `WTC-12`, `DUR-22`)

## State and secrets

- [ ] **CNF-94** Record every file a guardian opens for writing from its start to its death, through a setup with one
      refused preparation, a spend, a duress arm and Lockdown: there is none. (`STO-1`, `STO-5`, `MAN-15`, `DOM-23`)
- [ ] **CNF-95** Secret buffers are zeroized on drop, redacted from every debug rendering, and
      never reallocate after a secret is written into them, asserted in a debug build; no PIN
      appears in any log, alert, replay entry or trace. (`STO-11`, `STO-12`)
- [ ] **CNF-164** The outbound effect queue is bounded at 64 MiB as `STO-16` charges it: each
      payload once without its envelope, 128 bytes per recipient row, and nothing more for a retry.
      A relay whose fan-out brings the charge to exactly 56 MiB passes, and one byte more refuses
      `HISTORY_CAPACITY` / `relay_outbox_capacity`. The refusal is byte-identical under the Normal,
      the Duress and a wrong PIN; it consumes the nonce, stages and relays nothing, spends no PIN
      attempt, and leaves every candidate and ledger row as it was. Run it for a Spend and a
      Refresh. With relays at their 56 MiB and nothing else in the queue, a due Escape still gets
      its partials. With the whole 64 MiB in use, a due candidate with passing evidence gets no new
      authorization and no journal row, and is released on a later pass once there is room. Space
      returns on delivery of the last row, on deadline expiry, and when a request that reserved it
      leaves by a refusal. A node that reserves one recipient at a time, or leaks the reservation of
      a refused request, fails. (`STO-16`, `SPN-5`, `SPN-43`, `DUR-29`, `NCH-43`)
- [ ] **CNF-144** Lock order is sign lock then store lock wherever both are held, asserted by an
      instrumented build or lock-order checker that fails on inversion rather than by reading the
      code; the fire pass's release loop takes the sign lock before its nested store
      acquisitions; and no standard-library lock is held across an await point. The property is
      what makes `DUR-9`'s fail-closed release depend on the order rather than on luck.
      (`STO-9`, `DUR-9`)
- [ ] **CNF-148** No secret `STO-11` lists reaches an entry the trace adapter emits, asserted by
      a test that feeds the adapter a node holding every listed secret and finds none of their
      bytes in its output; every trace in the adapter's corpus is synthetic; and no synthetic
      identifier is derived from a PIN, a preimage or a key, so a captured trace lets nothing test
      the plaintext PIN. (`STO-11`, `STO-12`)

## Operations

- [ ] **CNF-96** A Recovery spend built from cold artifacts alone is refused by the network as
      non-final before maturity, does not finalize with one recovery key, and confirms with two
      after the median time past crosses the lock; every surviving node alerts on it.
      (`OPS-27`, `CHN-10`) *(reference: `demo recovery-drill`, `recovery`)*
- [ ] **CNF-97** The stage drill asserts Lockdown and the sweep independently, and Recovery runs
      against a fresh deposit to the locked-down vault. (`OPS-39`)
- [ ] **CNF-173** Peer-delivery health. Block one node-to-node link in one direction: the sending
      node's report for that peer is raised once its retries are exhausted, stays raised for as long
      as the link is blocked, is readable by the Operator's poll of that node, and clears on the
      first answered delivery. The Operator's alert fires on the raised report. The report is
      identical across a Normal run and a Duress run on one schedule and across an armed pre-`T`
      node and an idle one, and no node signs, arms, releases or refuses differently because of it.
      The report is `/healthz`'s `peers`: present under the routable form only, one row per other
      member in node order; `failing_since` takes the second a relay or partial to that peer was
      first given up unanswered and keeps it until the peer's next reply, of any kind; `ok` is
      `true` exactly while it is `null`; and a node's own poison cancellation changes no row. The
      `watch` command raises its peer class on a non-null `failing_since` and clears it on `null`.
      (`OPS-75`, `DUR-35`, `API-19`, `API-20`, `OPR-87`)
- [ ] **CNF-98** A named commit rebuilds byte-identically on a different machine, the release is
      signed with a key whose verification path is stated, and CI gates the dependency graph
      with a vulnerability audit. (`OPS-47`)
- [ ] **CNF-99** The dependency inventory recipe fails — with a non-zero status, not an empty
      listing — when the committed lockfiles are stale. (`OPS-48`)
- [ ] **CNF-100** One honest spend has confirmed on a public chain the implementation does not
      control, through a live federation with a nonzero Hold, and its record carries every
      field of `OPS-65` including its own scope and staleness statement. (`SEC-51`, `OPS-65`)

## Node internals added after the first extraction

- [ ] **CNF-107** A third concurrent `/sign` is shed with HTTP 429 and the one fixed body while
      two jobs run; a request answered 408 still holds its permit until its detached job ends;
      the shed bytes are identical across PIN classes and request shapes of one size; a refresh
      consumes a permit; a shed request consumed no nonce. (`API-4`)
- [ ] **CNF-108** A request whose `policy_version` differs from the node's is refused
      `PSBT_INCONSISTENT` / `policy_version` after signature verification and before the nonce
      log records anything; the same request as a relay receipt creates no receipt state and
      answers the peer nothing distinguishable. (`API-15`, `SPN-5`)
- [ ] **CNF-109** Trace ancestry validation with multiple unconfirmed parents and a diamond.
      Batched observations name each required key once per collection, reuse positive prevouts
      for residency and issue no full mempool read. In the replacement path, a missing parent
      with neither positive confirmation nor residency evidence refuses. (`WTC-24`)
- [ ] **CNF-110** An abnormal exit injected between the alternate-signature claim and its
      resolution leaves no pending marker behind, and the guard never clears a newer
      generation, a completed resolution or a spent mismatch. (`NCH-42`)
- [ ] **CNF-111** The Lockdown deadline driver runs on a thread outside the runtime, its spawn
      failure aborts startup before the listener binds, and an armed and an idle node publish
      the same heartbeat bucket on the same driven tick. (`STO-13`, `API-20`)
- [ ] **CNF-112** A test that proves an ordering synchronises on the real milestone with a
      witness channel or barrier and never polls the scheduler; a test never assumes a released
      ephemeral port stays unbound; a scenario whose work cost is calibrated derives its
      settlement window from that calibration, refuses loudly at its top when the cost cannot
      fit, and names every wait. (`CNF-4`)
- [ ] **CNF-113** A deliberate contradiction planted in a second copy of the transaction-class
      predicate, of the manifest preimage field list, and of the spend-request field list is
      caught by the gates, demonstrated once per rule. (`F14`, `AGENTS.md`)
- [ ] **CNF-114** On mainnet a below-default `recovery_timelock` requires a typed confirmation
      containing the value, recorded in the `record/` folder of `setup`, while the manifest carries only
      the value as `MAN-5`'s convenience field; the ceremony
      displays the duration and earliest maturity in human units; the timelock is one question that
      shows the lock in units and in days, and the raw value it seals, before the Operator confirms
      it; `setup` pairs with no guardian before that confirmation. (`OPR-78`, `OPR-79`, `MAN-29`)
- [ ] **CNF-115** The ceremony writes `refresh_min_interval_secs`, `refresh_max_feerate` and
      `[pin_attempt_budget]` into the one configuration that every guardian gets; on a filesystem with mode
      bits, `setup` refuses a parent of its new folder that is group- or other-writable and one of mode `0755`
      that belongs to another user, with the flag and without it; on a mode-less filesystem it proceeds only
      under the recorded flag, whatever owner it reports. The folder of the read-credential file is refused in
      each of these cases, with the flag too. (`MAN-35`, `MAN-40`)
- [ ] **CNF-147** The implementation's trace adapter maps each recorded step to one input of
      `S25.Node.step` and each recorded effect to an effect that step returns. It replays a
      synthetic trace of accepted Spend and Refresh requests, a holder quorum, a release and a
      handoff through the formal layer pinned as its lake dependency, and reproduces each step's
      reply and effects and the final state. It refuses a trace of any protocol revision but 5, an
      entry naming a request kind other than Spend or Refresh, an unknown entry, a truncated entry,
      bytes after the last entry, and an effect on any step but the one that emitted it. Because the
      trace carries a vault spend's witness as the class `CHN-9`'s selector yields
      and never as bytes, the adapter's own reading of that selector from a real witness is
      demonstrated by a test over the Normal, Recovery, other and short-stack shapes, since the
      replay cannot check it. (`ADR-0023`, `CHN-9`, `OVR-17`)

## The operator program

- [ ] **CNF-116** Exit status is `0`, `1`, `2` or `3` exactly as `OPR-4` assigns, `3` only from
      `status`, `watch` and `backup verify` and never from a command that sends a write request to a guardian, writes a ceremony
      artifact or broadcasts; no secret byte
      appears in `argv`, the environment, a log or an artifact; `--help` performs no file or
      network access; a non-UTF-8 name and a malformed socket exit `2`; the PIN reader refuses
      cap+1 without authenticating the prefix and restores the terminal on every exit path; a
      peer's `check` and `detail` and a backend-chosen txid never appear in output, and a
      `PSBT_INCONSISTENT` explanation never says "recompose"; no production path from a coordinator
      spend, freeze or refresh command can reach a broadcast call, `recover finalize` broadcasts
      only with `--broadcast yes`, and no HTTP response is reported
      as success. (`OPR-1`, `OPR-2`, `OPR-3`, `OPR-4`, `OPR-5`, `OPR-6`, `OPR-7`, `OPR-8`,
      `OPR-9`)

      With a valid nonempty refresh inventory and zero eligible coins, assert no authorization
      and no authorization-record entry or request, the no-eligible stdout report with the exact
      held-back count and no chain identifiers, and exit
      `0`: `OPR-65` requires "refresh MUST send nothing and write no authorization" and
      "reports on stdout that nothing is eligible, with the held-back count, and exits `0`".
      Exercise the no-op exception in `OPR-4` ("or refresh completed `OPR-65`'s no-op") and
      `OPR-2`'s boundary, "No HTTP response from a node is success". Backend
      failure, invalid or empty composer inventory, node refusal and inconclusive watch remain
      distinct error cases; none may be reported as this no-op. Repeat with long and short
      refresh intervals. Repeat at 2-of-3 with 621 valid scanned coins, none eligible: the
      result is this no-op with a held-back count of 621, not a size refusal (`OPR-35`).
      Eligibility scenarios are in `CNF-151`; batch outcomes are in `CNF-122`.
- [ ] **CNF-117** Each of the nine live-vault conditions refuses when violated singly, before
      any socket; a malformed decoy `coordinator-auth.secret` beside the public artifacts is
      ignored; an old-revision manifest is refused before any current-field error and still
      parses for the cold path; a credential whose key is not the pinned one is refused; the
      live vault holds no secret and its `max_msg_bytes` conversion is checked; a secret file
      that is group-readable, a symlink or a FIFO is refused; the cookie refuses cap+1 and is
      re-read per RPC; the key guard exposes no raw view (asserted at compile time where the
      language allows); the user key and the credential are never open together. (`OPR-10`,
      `OPR-11`, `OPR-12`, `OPR-13`, `OPR-14`, `OPR-15`, `OPR-16`, `OPR-17`, `OPR-18`, `OPR-19`)
- [ ] **CNF-118** The signer has exactly the Spend and Refresh arms and never returns a partially
      signed group: the `(Hot, Escape)` pair signs, a self-paired pair and an `(Escape, Escape)`
      pair refuse before any signature, and a sequence other than `CHN-15`'s on any Escape input
      refuses the whole group before signing. A caller's `wallet_id` hint does not prevent a
      cross-vault refusal, the seam receives no PIN, and an input not the vault's is a refusal, not
      a skip. (`OPR-20`, `OPR-21`, `OPR-22`, `OPR-23`, `OPR-24`, `OPR-25`, `OPR-30`)
- [ ] **CNF-119** The display renders without a key file open, no output line contains the
      word "transaction", `outflow` excludes vault change, the recorded execution order holds
      with composition refusal before the user key, `SPEND` is accepted only exactly and end of
      input is not acceptance; `spend plan` opens no signing secret and reads no PIN; `spend submit`
      never opens the user key, re-validates the signed pair and every user signature against the
      sealed vault, and a pair in which a signed transaction field or an input's value was altered
      after signing, or whose display or ordered txids differ from the ones it validated, aborts before the PIN. With `--save`, an existing path is refused; an
      empty PIN leaves no file behind and the same command then runs; a run killed at the PIN prompt
      leaves a file that `freeze` refuses; after a definite no-delivery the file is there and
      `freeze` takes it, though it holds no full previous transaction, and so does `spend submit` a pair
      without them. A `non_witness_utxo` that is
      present and is not its input's is refused. (`OPR-29`, `OPR-42`, `OPR-43`, `OPR-44`, `OPR-45`, `OPR-90`)
- [ ] **CNF-120** Every attempt sends byte-identical bytes under `min(now + 60 s, aggregate)`;
      `400` and `413` advance the delivery state and continue; `NONCE_REPLAYED` stops only after a
      possible delivery; where a node with two endpoints refuses with `HISTORY_CAPACITY` at the
      first, its second gets no request and the next node's acceptance is taken; `--node` starts at
      the node it names and still reaches the ones before it, and an index the manifest does not have
      is refused before the PIN; a mismatched
      `accepted` continues; `NotSent` occurs only when connect fails or the
      aggregate deadline leaves no time to open a socket; a watch grace below the floor that the
      sealed templates give is warned of before the display, by `freeze` too, and the submission goes
      on; the wire PSBTs carry no
      `non_witness_utxo` and an oversize request is refused locally before ingress; the clocks are
      sampled once and the expected commitment id is computed locally; a response crossing the cap
      is an ambiguous failure that keeps a valid status. For every refresh batch, the signer
      receives each input's full previous transaction, the wire PSBT carries none, the expected
      commitment id is computed over the stripped wire PSBT, and a batch whose worst-case shell or
      actual request is oversize is refused locally before its first request byte. (`OPR-46`,
      `OPR-47`, `OPR-48`, `OPR-49`, `OPR-50`, `OPR-65`)
- [ ] **CNF-121** The pre-ingress warning is written and flushed before the first request byte;
      all endpoints `NotSent` yields the definite-no-delivery report and no watch; a
      pre-deadline null continues; exactly one final poll runs at the deadline; a report-sink
      failure after possible delivery latches exit `1` without skipping the final poll. (`OPR-51`)
- [ ] **CNF-122** Exercise refresh batch outcomes under `OPR-65`: "Batch k+1 MUST be sent only
      after batch k's watch observed it" and "The first unobserved batch MUST stop the run and leave
      all later batches unsent". Use a valid inventory composing three batches. Observe all batches
      and assert exit `0`; separately observe batch 1, then make batch 2 locally refused before
      sending (a batch failing output validity), refused, definite no-delivery or inconclusive,
      leaving batch 3 unsent and asserting exit `1` in each case.
      In every trace, assert no next send before the preceding observation and an outcome for
      every batch: `OPR-65` requires "report every batch's outcome as observed, locally refused,
      refused, no-delivery, inconclusive or unsent". No outpoint or other prohibited diagnostic
      identifier appears. Repeat the refusal case for the refresh refusal inventory named in
      `OPR-65`, with no dropped input, split batch or refusal-driven retry: "The program MUST
      NOT drop an input, split the refused batch or retry because of that refusal."

      Current-batch delivery and watch coverage lives in `CNF-120` and `CNF-121`.
      After batch 1 was observed and batch 2 was definitely not delivered, assert the warning
      relief names only batch 2: `OPR-51` says "A later batch's no-delivery does not erase any
      earlier batch's history or authorize replay of the invocation." Inject a report-write failure
      after possible delivery and still observe every batch; the latched exit remains `1`
      under `OPR-51`'s "makes the exit `1` even if the backend later observes the change".
      The zero-eligible no-op is exercised in `CNF-116`, eligibility and batch construction in
      `CNF-151`, and fault-list independence in `CNF-150`. (`OPR-2`, `OPR-4`, `OPR-8`, `OPR-49`,
      `OPR-51`, `OPR-65`)

      Exercise `OPR-66`'s boundary, "once the program's own chain view shows every predecessor
      coin named by the sweep as spent", in a compromise-signal rotation. Begin with a nonempty
      named sweep input set and persisted predecessor consumed events, returned cursors and
      refusal codes. While a named coin remains unspent in the program's own view, show that
      polling and retained state continue, even after node acceptance or command submission.
      Spend the named set into the mempool, leave it resident, then evict it: no deletion or
      polling stop is permitted, since `OPR-66` says "a mempool spend is insufficient to trigger
      deletion or stop polling". Reintroduce the spend and confirm it.
      Then establish the complete named set as spent through that view, inspect every persisted
      container for deletion of predecessor node-supplied data, including any copies in audit
      records, and observe that subsequent monitoring issues no predecessor-node polls:
      `OPR-66` says "MUST delete everything the program persisted from the predecessor's nodes"
      and "MUST stop polling the predecessor's nodes".

      Include a later deposit that keeps the predecessor balance nonzero at retirement and a
      coin unconfirmed at the original sweep. Discover both through the program's own chain
      view after node polling stops, and move each by Recovery once it matures; `OPR-66` requires
      "Retirement MUST preserve the locally held artifacts and signing access" and "Discovery MUST
      use the program's own chain view". Before the first request, `rotate` states that the sweep is
      terminal for the predecessor and that no non-terminal route moves the whole vault (`F71`).
      Check the documented deletion limit, `OPR-66`'s "not backups or notifications already
      delivered", with those external copies left outside the cleanup assertion. Check that no
      forensic-erasure or restored-SILENCE claim is made. Repeat with an ordinary rotation and a
      live vault to demonstrate that their polling and retention duties continue (`OPR-66`: "Routine
      rotations and live-vault monitoring retain their ordinary polling and retention duties").

      Four ends of `rotate complete` after `compromise`: with the pair's Hot payment in a block it
      refuses and deletes nothing; with a named coin that no step saw confirmed and no Escape in a
      block it refuses and deletes nothing; with every named coin spent by a third transaction, or
      by one in a block that the backend no longer has, it
      deletes, says that the vault can still be open and exits `1`; and with a vault that Recovery
      emptied and no sweep in the record it refuses and deletes nothing. A vault with an empty hot
      allowlist gets a plan that names Recovery and no sweep.

      `rotate` orders its steps by trigger, and help for every incident command cites the coercion
      procedure's ordering. (`OPR-66`, `OPR-76`, `POL-17`)
- [ ] **CNF-123** `status` reports an unreachable node rather than dropping it and does not
      hang; it reports each `state` of `vault_chain_sync`, an absent one and a malformed one, and
      only a chain-ready node leaves `status: ok`; a node that is chain-ready on the second read
      passes, one that latches Lockdown or stops answering during these reads is reported so,
      one that answers slowly and stays `scanning` is reported as scanning and not as unreachable,
      and two nodes that never become chain-ready end the command after one period and one read's
      time limit; a node with `history_used` 0 or 50 leaves `status: ok` and its line
      says which; one with 80 or 95 does not, and neither does one with 79, 100, `"80"` or none, each shown as
      not reported and none of them printed; at 2-of-3 the summary asks for a successor with two nodes at 80, and
      with one at 80 and another that is unreachable or locked down, and not with one at 80 alone or with two
      unreachable and one at 50; a node whose heartbeat is within `--stale-secs` when it is read, and past it
      before the poll ends, is not shown as stale; a commitment absent from the record when the poll
      begins, then submitted here and present in a `/pending` answer of that same poll, is not
      reported as unrecognized; `pending` shows per-node divergence; an id the record lacks is
      printed by neither command, and `pending` gives it one local name at every node that lists it; a
      node listing 512 distinct ids is counted and one listing 513 is `more than 512`, its ids that no
      other node lists get no name, and the names of the others stay the same without it; two nodes
      listing 512 different ids each give no name above `unrecognized 512`, and the output says that
      some are not shown; a heartbeat
      from the future has the age 0, and none above 512 seconds is given as a number whatever
      `--stale-secs` is; both diff against the authorization record,
      which every authorizing command writes before its first request byte; help states that a
      pending id is insufficient to identify coins. Verify that Spend writes the versioned list in
      the exact approved input order, with 36 raw bytes per input plus framing. Refresh does not add
      the field. Restart and use the local list to distinguish two equal-value outputs without
      exposing the field in diagnostics. Verify the field carries only the outpoints and an
      inconclusive watch stays inconclusive. The watch makes no second read and does not authorize a
      reissue from the record. A `--bearers` file with a malformed line, a node twice or an index
      the vault does not have is refused before the first read. (`OPR-45`, `OPR-51`, `OPR-52`, `OPR-53`,
      `OPR-54`, `OPR-55`)
- [ ] **CNF-124** `receive` renders the one address Bitcoin Core's `deriveaddresses` derives
      for the sealed definite descriptor on the sealed network, with the coordinator absent,
      holds no index state, discloses that every deposit reuses that address, and retires it
      with the vault; the release documentation's oracle table names a library family per property.
      (`OPR-56`, `OPR-57`, `OPR-58`, `OPR-59`, `OPR-81`)

      Exercise `OPR-58`'s "including each coin's confirmation height and remaining chain time"
      with differently aged coins, checking their values and total as well as confirmation
      information and independently computing each remaining time from `OPR-62`'s
      "`max(0, MTP(P) + duration - MTP(tip))`". Spend one confirmed coin into the mempool,
      retain it there for days, evict it, then reintroduce and confirm the spend. While the
      confirmed set is unchanged, the listed membership and total remain unchanged. After
      confirmation, compare both against the newly accepted confirmed population, including
      any new vault output. Check the label and help against `OPR-58`'s "labelled a confirmed-chain
      total, never available-to-spend value", and assert no per-coin mempool mark or
      mempool-inclusive read. Maturity's population transition is exercised in `CNF-125`.
      An empty vault must give zero coins and a zero
      total: `OPR-58` says "An empty vault MUST list zero coins and a zero total, without
      composer refusal." Trace the independent `OPR-82` path ("This contract makes no
      mempool-inclusive `gettxout` call and requires no composer empty-set refusal or Escape
      preflight") for both cases.
- [ ] **CNF-125** Exercise `OPR-62`'s "Maturity MUST be computed per coin from the descriptor's
      recovery lock" and "reported as the earliest maturity across the unspent set";
      against a 90-day vault the nags fire at day 60 and day 75 and never at day 120;
      the countdown is computed with the
      coordinator absent; alerts are pulled from every node, a restart around cursor
      persistence skips no retained event and repeats none whose persistence succeeded, queue overflow during consumer
      downtime is reported as a gap, and events are correlated per node; the documentation
      states the pull trust limit and that the maturity
      control protects the Operator who looks. (`OPR-60`, `OPR-61`, `OPR-62`, `OPR-63`,
      `OPR-64`)

      On a controlled chain, use the default descriptor lock `L = 4224679`, a coin confirmed
      at height 100, predecessor MTP `1700000000` and confirming-block MTP `1700000600`.
      Its duration is `15552000` seconds. Arrange accepted tips at heights 199, 200 and 201
      with MTP `1715551999`, `1715552000` and `1715552001` respectively. At these tips the
      remaining chain times must be 1, 0 and 0 seconds, with next-block time eligibility false,
      true and true: `OPR-62` requires "`MTP(tip) >= MTP(P) + duration`, with equality passing".
      At height 200, a projected `100 × 600` seconds since confirmation is far below the
      duration, while chain time already permits recovery; using the confirming block's MTP
      instead would wrongly wait until `1715552600`. Vary wall time and the candidate block's
      timestamp without moving its parent's MTP and show the verdict is unchanged.
      Use an otherwise valid recovery transaction with the exact sequence from `CHN-10`:
      "`4224679` exactly, and in general to the sealed `recovery_timelock`". A valid time verdict
      must not be presented as signature or full transaction validation: `OPR-62` reports
      "time eligibility, not signature sufficiency or every other transaction-validity rule".
      Retain a later-confirming unspent coin in the same inventory to distinguish each coin's
      countdown from the earliest reported maturity. Obtain the evidence with the coordinator
      absent, from the descriptor backup (`OPS-23`) and the accepted chain view.

      Spend the earliest-maturing coin into the mempool while retaining that later coin.
      Exercise `OPR-62`'s "A confirmed coin whose vault spend is in the mempool keeps counting
      until that spend confirms." Compare with an otherwise identical chain-only view on
      arrival, after days of mempool residency, and after eviction: both coins still count,
      their predecessor blocks stay fixed, and the earliest figure has no mempool-induced
      jump or countdown restart. As tips advance during residency, only the accepted chain MTP
      changes the remaining times. Reintroduce the spend and confirm it; the next accepted
      scan excludes the spent coin and the later coin now determines earliest maturity.
      This confirmation is the chain-set transition, not an arrival, eviction or residency
      threshold. Balance's total is exercised in `CNF-124`.
- [ ] **CNF-126** `recover` composes from the descriptor backup and a chain view with no manifest, fails
      at composition before maturity with a clear message, broadcasts through `recover finalize
      --broadcast yes` without touching a node, treats any other `--broadcast` value as a usage
      error, and completes with three holders on three machines exchanging the PSBT file; a
      vault sealed before the live commands existed is documented as exiting through Recovery.
      (`OPR-1`, `OPR-72`, `OPR-73`, `OPR-74`, `OPR-75`, `OPR-77`)

      Demonstrate maturity reporting and recovery using `OPR-62`'s "from the descriptor backup
      (`OPS-23`) and a chain view alone" and `OPR-74`'s "no manifest at all", including with the coordinator
      absent. Trace `OPR-82` independently of composer prerequisites: "This contract makes no
      mempool-inclusive `gettxout` call and requires no composer empty-set refusal or Escape
      preflight." Population and empty-balance cases are in `CNF-124` and `CNF-125`.
      A premature recovery still fails before broadcast,
      per `OPR-72`: "A premature attempt MUST fail at composition with a clear message".
      Pay the vault 1 250 times in one transaction beside one mature older coin. `recover plan`
      reports every coin before it refuses, the refusal ends with a `--coin` argument for the older
      coin, and that argument's plan is signed, finalized and confirms. Let 600 mature coins come
      from one creating transaction of 120 000 bytes: they measure below 100 000 vB, and `OPR-35`'s
      parent bound refuses them after the report. With `--fee 2000`, mature coins of 2 000 and 400 sat
      and an immature third, the refusal names the two. With one mature coin worth more than its
      input but less
      than its input, the fee's fixed part and a dust output, the refusal says that no set exists.
      A high-S recovery signature is refused. Show the fee, rate, share and
      origin of the rate with and without `--fee`; a fee above a tenth of the coins and a rate below
      the floors each warn and compose; a fee that leaves less than dust is refused naming `--fee`.
      Over a backend whose estimate call fails, `recover plan --fee` warns and composes, `recover
      finalize` finishes, and the plans without `--fee` refuse (`OPR-36`).
      Lose the answer of a broadcast and repeat `recover finalize`, once while the transaction is in
      the mempool and once after it has confirmed: it says which, sends nothing, writes the final
      transaction to a new `--out` and exits `0`.
      Exercise `balance`, maturity reporting and `recover` without a manifest using only the
      emitted `descriptor-backup.json` and a chain view, with recovery keys for signing.
      Exercise the `descriptor-backup.json` of the sealed set (`MAN-33`), with no other ceremony
      artifact or separate network input. Take
      both the descriptor and network from that file (`OPS-23`, `OPR-74`), and read `WIR-43`'s
      fixture with the same reader. For each accepted
      network, demonstrate the backend identity check of `WTC-3`, including default-public
      signet challenge validation. A backup missing the network or carrying an unsupported
      value is refused. A backend identity mismatch fails visibly before recovery signing or
      broadcast; no recovery transaction is sent on that mismatch.

- [ ] **CNF-151** Exercise independent evidence under `OPR-82`, its composer integration under
      `OPR-33`, maturity under `OPR-62` and refresh under `OPR-65` against controlled chain
      reads, recording the accepted inventory and the resulting authorizations, requests,
      reports and outcomes.

      For `OPR-65`'s "MTP(tip) - MTP(confirming) >= I + min(86 400, I)" and "Only coins
      meeting this inequality are eligible; equality passes", set `I = 172800` and test ages
      `259199`, `259200` and `259201` seconds: hold back only the first. Repeat with the short
      interval `I = 60` and ages `119`, `120` and `121` seconds to exercise a margin equal to
      the interval itself. Derive ages from the confirming block's own MTP. Recovery-time
      calculation cases are in `CNF-125`.

      Inject absent, failed, malformed, stale, inactive and height/hash-mismatched tip,
      confirming and predecessor headers, including a predecessor that does not match the
      confirming header's `previousblockhash`. None may yield an accepted subset:
      `OPR-82` requires "Missing, stale, inactive, malformed, mismatched or failed evidence
      invalidates the whole evidence set, never a reason to skip a coin or call it too young".
      Exercise both the independent balance/maturity/recovery path and composer integration.
      Trace the independent path to verify `OPR-82`'s "This contract makes no mempool-inclusive
      `gettxout` call and requires no composer empty-set refusal or Escape preflight". Fault
      the block-hash resolution and block-qualified creating transaction separately: missing
      or failed reads, wrong txid, missing referenced output and mismatched value or script
      invalidate the evidence. Include a bad header for a coin that would otherwise be too
      young: `OPR-33` requires "The entire stable confirmed inventory MUST be validated before
      any refresh filtering". Composer-specific candidate checks are exercised in `CNF-93`.

      Check `OPR-82`'s "At `h = 0`, use the confirming genesis block itself" without a negative
      predecessor-height lookup. Reorg between the scan, parent/header reads and closing tip
      read; reject a mismatched inventory block or mixed view under `OPR-82`'s "the chain info's
      tip, the inventory's block, the captured before-tip, every other tip read and the closing tip
      MUST agree". For composition and independent balance, maturity and recovery callers
      separately, exercise a coherent fresh bracket after observed movement and movement
      exhausting `OPR-82`'s "at most three brackets per invocation may open at the same tip".
      Assert the actual bracket count and no delay or scheduling between brackets. An erroneous
      header without observed movement remains terminal without a retry: `OPR-82` says
      "An erroneous header alone is not observed tip movement and does not authorize a retry."
      Assert whole-evidence refusal, exit `1` and an evidence-failure report, with no omitted
      coin and no successful no-nag-due result, under its "Exhaustion is a local refusal with
      exit `1`, not an inconclusive watch" and "The program MUST report the evidence failure".

      For every caller above, set the initial-block-download flag on otherwise coherent chain
      info and assert refusal, exit `1` and the evidence-failure report: `OPR-82` requires
      "The chain info MUST NOT report initial block download." Clear the flag on a coherent
      behind view and show that it passes without a freshness threshold. Inspect balance and
      maturity reports for that accepted height and MTP, including an empty balance: `OPR-58`
      says "Balance MUST print the accepted tip's height and MTP" and `OPR-62` says
      "Maturity reporting MUST print the accepted tip's height and MTP".

      Supply fifty eligible coins in shuffled scan order, with confirming-block MTP ties,
      outpoint order opposed to age order, and an eligible dust input. Assert batch membership
      and sending order of 24, 24 and 2, from one accepted pass, with tied ages resolved by
      canonical outpoint order: `OPR-65` requires "sort eligible coins by increasing
      confirming-block MTP, break ties by canonical outpoint order, and partition that order
      into consecutive batches within that input limit" and "Each batch MUST be filled to
      the limit before starting the next; only the final batch may be smaller". Inspect each
      batch against its "exactly one output to the vault script, paying the sum of its inputs
      less its fee" and "Each batch is a separate transaction and a separate
      `RefreshAuthorization` containing one PSBT". Check its per-transaction fee cap and
      `CHN-18`'s "`nSequence` to `0xfffffffd`" and "inputs in canonical outpoint order (sorted by
      txid then vout, no duplicates)".
      The dust input remains included because
      `OPR-65` requires "Every eligible coin MUST be included, with no input-value threshold".
      Keep output and fee validity satisfied in this fixture; separately show that their
      failures do not authorize dropping dust from a batch: with 24 deposits of 546 sat older than
      every other coin, `refresh plan` at 1 sat/vB sets the first batch aside whole, reports its 24
      coins, their sum and their earliest maturity with no outpoint, writes the later batches with
      unchanged membership and exits `0`; `refresh submit` of those later batches sends and watches
      them in order and exits `0`. With the 24 coins alone it writes no batch and exits `1`. Put a
      20 000-sat coin older than 5/6 of the timelock among 23 such deposits: the batch is set aside with
      `OPR-65`'s warning. Let 1 272 such deposits come from one creating transaction:
      its size counts for no batch set aside, and the later batches are written. With a fee rate of
      zero, one coin of 300 sat is set aside for its output below dust. With a mempool-minimum floor above
      `refresh_max_feerate`, the plan writes its batches and warns. Add a young
      coin while keeping the eligible set
      unchanged: the same batches proceed and the held-back report gives exactly one, with no
      outpoint or other chain identifier (`OPR-65`: "Coins held back for age or margin MUST be
      reported only by count").

      At 2-of-3, supply 621 eligible coins, one more than an all-input shape with one output can
      hold within 100 000 vB (`CHN-34`). Assert that every scanned coin is validated, that no size
      refusal occurs, and that twenty-five batches of 24 and one of 21 are composed from one
      accepted pass in age order: `OPR-35` says "the number of scanned or eligible coins is not
      measured against it".

      The zero-eligible no-op is exercised in `CNF-116`, batch outcomes and stopping in
      `CNF-122`, and fault-list independence in `CNF-150`.
      (`OPR-4`, `OPR-8`, `OPR-33`, `OPR-35`, `OPR-58`, `OPR-62`, `OPR-63`, `OPR-65`, `OPR-72`,
      `OPR-82`, `CHN-18`, `SPN-44`, `SPN-47`)
- [ ] **CNF-179** `watch` raises each class of `OPR-87` from a constructed poll sequence: a node
      taken down, a node locked down and then unreachable (stays raised), a burst of channel freshness
      rejects at and one below `--burst` within `--burst-secs`, a pending id the authorization record
      lacks, a `peers` row with a non-null `failing_since` and then `null` (raised then cleared), a
      Recovery-path spend, an unrecognized spend the record does not explain, and a dropped event; a
      condition at a new level is raised again and an event is raised once. An unrecorded id that the
      last list read from a node did not hold raises `UNREQUESTED_PENDING_COMMITMENT` again; the same
      list a second time does not, nor does it after a poll that could not read it. That poll writes
      no `cleared` line for the condition, and an empty list read after it does. A node that is not
      chain-ready is raised again when its level changes and not when only its percentage does, stays
      raised while it is unreachable, and is cleared once it is chain-ready. `HISTORY_NEARLY_FULL` is
      raised at `history_used` 80 and not at 50, not raised again at the next 80, raised again at 95 and when it
      is no longer reported, stays raised while the node is unreachable, and is cleared by an answer with 50. No line carries a txid,
      commitment id, node timestamp, credential or PIN. Exit is `0` with no raise, `3` with one, and
      `1` when neither output took a line, with `--once` too, or when no alert was raised and standard
      output did not take the last summary line. A record that becomes unreadable after the first poll
      gives one line on standard error, and the next polls still know what it held. A `/pending` that
      answers 429 to every request raises `GUARDIAN_UNREACHABLE_OR_STALE`, and one that answers 429 once
      and then a list does not. The `--on-alert` program receives
      exactly two arguments and exactly the three `BTC_POLICY_ALERT_*` variables, an empty standard
      input and no other open descriptor. Hook output does not reach the watch's output streams. The
      hook runs in its own process group, is killed with its whole group at `--hook-secs`, and a
      failing, killed or missing hook writes one `hook-failed` line and changes neither the exit
      status nor the polling.

      Consumed events, with a node that answers these queues in turn: cursor 0 and no event; cursor 3
      with one Recovery-path spend, one unrecognized spend and one diagnostic (one line for each of
      the two spends); the same answer again, then the same one with its diagnostic updated in place
      (no line for a spend); cursor 1 030 with 1 024 events, where `cursor − held` is 6 and the last
      cursor was 3 (`EVENT_GAP`); cursor 1 033 with 1 024 events (no gap, 9 is not above 1 030); a
      full queue of spends in reverse order, then the same with its oldest spend gone and one new one
      (one line, and none at the next unchanged poll); cursor 5 000 with more events than 1 024, and
      an answer that names a peer outside the manifest (`alerts not read`, the node still counts as
      live, and the kept cursor and spends are as before). As a synthetic case, a cursor below the
      kept one raises `EVENT_GAP`. A node that is not chain-ready, lists a spend and then fails its
      last `/healthz` read of the poll raises the spend and `GUARDIAN_UNREACHABLE_OR_STALE`. An
      unrecognized spend whose txid the record holds raises no line, one recorded while the poll runs
      included; a Recovery-path spend whose txid it holds raises one, and so does a Recovery-path
      report of a spend that the same node had reported as unrecognized. One spend at three nodes of
      five has the level `reported by 3 of 5`, three different ones have `reported by 1 of 5` three
      times, and a node that reports a second spend alone beside the shared one has `reported by 1 to
      3 of 5`.

      Freshness: a first read of 40 rejects raises nothing; 3 more within `--burst-secs` raise the
      burst; 3 more that are read after a longer pause do not; two peers that rise by 2 each within
      the window raise it for the node, with `--burst` 3. After a read with cursor 0 and no event, a
      read within `--burst-secs` whose diagnostic has the count 3 raises it. A first answer that holds
      the counts 1 and 4 of one peer raises nothing, and neither does the same answer again; the
      counts 1 and 7 read next, within the window, raise it.

      With `--journal`, a second run over an unchanged queue raises no event, and one over a queue
      that grew in between raises only the new ones; without it the second run raises the retained
      spends again. A watch killed after its lines and before the replacement raises them again, and
      none is lost. When neither standard output nor the log takes the line of event 1, the hook still
      runs, the file is not replaced and the watch exits `1`; when the next run reads cursor 1 025
      with 1 024 events, it raises `EVENT_GAP`, since the kept cursor is still 0. A watch file of
      another vault, a damaged one, one that others can read, one in use by another watch, also while
      it is replaced, and a `--log` that names it or its lock file are refused before the first poll.
      A line that the log could not take and standard output did, or the other way round, is not
      raised again, and the polls go on. When standard output takes only the start of one line and the
      log all of it, and then the log takes nothing, the next line is on a line of its own in standard
      output, or the watch exits `1`. A failed replacement changes neither the exit status nor the
      polling. The file holds no txid, no outpoint and no reject count. (`OPR-87`, `OPR-60`, `OPR-8`,
      `OPR-66`, `OPS-75`)
- [ ] **CNF-180** `key new` writes one lowercase-hex line in a new `0600` file, refuses an existing path or a
      symlink, never reduces an invalid draw, and prints the public key. `setup` refuses an input whose
      `coordinator_auth_pubkey` is not the key's, an existing output folder, and a `--read-credential-out` that
      the vault does not ask for or lacks; it connects to the guardians and to nothing else, exits `0` only
      after it saw every guardian serve, and for a failure names the guardian and the next step. (`OPR-88`,
      `OPR-89`, `OPR-16`, `OPR-80`)
- [ ] **CNF-181** `test-sign` refuses a vault sealed for `bitcoin` before opening the key, under
      every flag, environment variable and file an implementation has; on signet and regtest it
      validates and displays the group before opening the key, refuses an input that is not the vault's,
      accepts a recovery key only for the recovery artifact, and rewrites no PSBT when any one
      fails. (`OPR-30`, `OPR-31`, `OPR-23`, `OPR-29`)
- [ ] **CNF-189** With `WIR-44`'s vaults, `spend plan`, `refresh plan`, `recover plan` and `backup
      challenge` write exactly `OPR-94`'s fields with the published values and no global extended key;
      without a wallet policy file they write none. The planned file with a device's partial signature on
      each input, or two for a Recovery, is accepted by `spend submit`, `refresh submit` and `recover
      finalize`, and still accepted with a derivation field altered but well formed, or removed; a
      Recovery file that already carries another holder's signature is signed and finalizes. A file with
      a global extended key, with a derivation field keyed by a 65-byte key, or with a finalized input,
      is refused. Every planned input carries the sealed witness script. The request that leaves `spend
      submit`, and `refresh submit`, has no derivation field and equals byte for byte the request the
      same signatures give without the wallet policy file, nonce, expiry
      and coordinator signature held equal. `recover plan` refuses a failing `--wallet-policy` by name,
      and composes without the flag. (`OPR-94`, `OPR-24`, `OPR-46`, `OPR-65`, `OPR-72`, `OPR-73`, `OPR-92`,
      `WIR-44`)
- [ ] **CNF-190** Give a Hot, an Escape and a Refresh an output to the wallet policy's second-branch
      address at index 0 and at a later index, and to its first-branch address at index 1, with a true
      derivation field and with none, and with valid user signatures. The validator before the device,
      `spend submit` or `refresh submit`, and a guardian reached directly each refuse it, the guardian
      with `POL-10`'s code for the hint it was sent. Then, for a Recovery, a file that pays the
      named destination and such an address is refused by the holder's check before any key signs, though
      the device would show the destination alone; and so is one that pays the named destination alone with
      a fee above the one named out of band. (`SEC-55`, `POL-10`, `OPR-20`, `OPR-73`)
- [ ] **CNF-191** A Hot the user signed, sent without an Escape, with an unsigned Escape, with an Escape
      over other coins, and with itself in both places, is refused by `spend submit` and by a guardian
      reached directly. With a hardware signer attached, no member reaches the device before the
      validator has passed the whole group. On each device model an implementation lists as tested, record
      that the review of a Hot, an Escape, a Refresh and a Recovery shows the destination and amount of
      every external output, that a device given another guardian's key, two keys exchanged or another
      lock shows an address other than the vault's, and that `receive` on a second machine prints the
      vault's. A set sealed with one real guardian's keys and invented ones for the rest fails the comparison
      with the manifest hashes read on all `n` hosts. (`CHN-23`, `SPN-27`, `OPR-20`, `OPR-31`, `OPR-45`,
      `OPR-56`, `OPR-57`, `DOM-18`, `OPS-76`)
- [ ] **CNF-182** `freeze` refuses a saved file for another wallet and a saved `expiry` already
      passed, equality included, both before the PIN; a pair that expires while the PIN is typed is refused with nothing
      sent; it reuses the saved `expiry`, a fresh nonce and fresh
      authentication. Give the command the same files, confirmation and clock readings, and
      equal delivery and chain observations, for both PINs and
      require byte-identical output and the same exit status. (`OPR-90`, `OPS-74`)
- [ ] **CNF-183** `escape-wallet init` writes the credential and seed as new owner-only files and
      prints the seed's key; `escape-wallet serve` refuses to start without a provisioned
      operator, with a credential of another length or a seed that does not give the pinned key, and
      for an escape descriptor whose every branch has a time lock, and starts when one branch has none;
      it refuses a session naming another vault or recipient, an export on another connection, a
      node proof that does not verify and a reused value of its own; on a routable link it
      refuses a client certificate not bound to a sealed member channel key; it submits parent
      and child in one package and sends a receipt only when both results verify. Exercise a
      package that would require a child fee above the selected satoshi ceiling and confirm
      that it submits nothing and sends no receipt. A session without an export leaves a line
      that names no parent. No output line carries the credential,
      seed or a key. (`OPR-91`, `OPR-86`, `DUR-38`)
- [ ] **CNF-184** `backup verify` names the file at the first failure for a missing file, an extra file, a hash
      mismatch, a wrong generation, a descriptor backup that disagrees with the manifest, an index with an
      unknown or repeated member at either level, and a `configuration.toml` that holds a credential, is empty,
      belongs to another generation, or states its own values in another TOML spelling (a byte-order mark, an
      inline table, a hexadecimal integer, a reordered key or an added comment). Refresh the index hashes for
      the descriptor backup and configuration variants so they reach the intended check. Leave the index defects
      and the missing, extra and hash-mismatched file cases as planted. With neither optional proof it reports
      incomplete and exits `3`; its output says whether the set has a wallet policy file, and says that it has
      none when the file and its index entry are both gone; with a cold proof signed by too few recovery keys,
      or older than `--max-age-secs`, it exits `1`; with both proofs passing it exits `0`. For an escape wallet
      of any two of three keys with a lock, an escape proof with one signature exits `1`, as does one signed by
      one of its keys and a key outside the descriptor, one with no signature, one made for another escape
      descriptor, one whose sequence, script or amount was changed, and one that is too old; each of the three
      pairs passes, and the output names the two that signed. The transaction id that `backup challenge` prints
      is the one `backup verify` prints for its proof. A proof without its witness script passes, and one with
      another script is refused. On a test network, the descriptor with another condition that one key satisfies
      accepts that key alone. `backup challenge` refuses `--escape-out` for a descriptor that is not `wsh`. A key holder signs a
      PSBT of `backup challenge` only after seeing that its input states 1 000 sats and carries no previous
      transaction, that its output is 546 sats and that the input spends no output the chain holds. `retire
      plan` contacts no node and no backend, refuses each successor fault `OPR-93` lists, and never replaces an
      existing record. (`OPR-92`, `OPR-93`, `OPR-73`, `OPR-4`, `MAN-33`, `MAN-35`)

## Deployment and rollout

- [ ] **CNF-127** A co-located federation is refused at deploy time without the bypass; with
      it, every emitted artifact carries the machine-readable non-promotable marker and the
      stage evidence records the engagement; the bypass symbol is absent from the stage-6
      artifact; the read-surface perimeter is recorded before the nodes are reachable; the PIN
      cannot be read from a relay captured on a node-to-node link, even with `payload_b64`
      decoded; the diversity statement is attested. (`OPS-40`, `OPS-51`, `OPS-52`, `OPS-57`)
- [ ] **CNF-128** A request posted to one ingress reaches every node and node-side broadcast;
      suppressing only request-carrier propagation makes the same path fail; the operator
      program is absent from the node image and present only in the coordinator host's install
      slot. (`OPS-8`, `OPS-50`, `OPS-54`)
- [ ] **CNF-129** Two independent builds of the sealed node image are identical; the image has
      no SSH, no package manager and no operator program; the residual-capability enumeration
      exists; the stage readiness check fails when the reviewed binary is replaced. (`OPS-53`)
- [ ] **CNF-130** A regtest migration from a five-node vault with one dead node completes by
      the routes of `OPS-30`. Before the first request the tool states which route it takes, which
      coins that route cannot move and whether it locks the predecessor down; a tool that reports a
      non-terminal route for the whole vault fails (`F71`). The successor check refuses a shorter
      timelock and a reused key; the audit record reconstructs the event unaided; exercise duress
      and disclosure of a compromised node release as separate triggers for `OPS-30`'s "sweeps FIRST
      and builds the successor after", and an ordinary patch without a compromise signal for
      "verifies the successor FIRST". Check the guidance for every rotation against `OPS-30`: "the
      Operator MUST enroll successor PINs such that neither new PIN verifies against either
      predecessor digest", including a role swap, and "neither is enrolled in any other vault, in
      either role". Verify that enrollment performs no predecessor-digest comparison, adds no
      ceremony refusal for PIN reuse and requires no old PINs for rotation; `OPS-30` says
      "Enrollment tooling does not check this duty" and "the rotation does not require the old
      PINs". Check a rollout stage's two vaults against `OPS-34`: "MUST NOT share recovery keys" and
      "MUST NOT share either PIN, in either role, with each other or with any other vault"; `OPS-34`
      says "enrollment tooling does not check this". Nothing provisioned under the waiver, the
      coordinator host included, is carried into stage 6. (`OPS-30`, `OPS-32`,
      `OPS-34`, `OPS-59`)
- [ ] **CNF-153** Check the Operator guidance against `OPS-73`: "An Operator's vaults MUST NOT share
      either PIN, in either role, with one another, regardless of enrollment order, rotation,
      rollout stage or retirement", including two vaults from separate ceremonies outside rotation
      and rollout. Verify that enrollment adds no ceremony refusal, digest comparison or
      predecessor-digest persistence; `OPS-73` says "Enrollment tooling does not check this duty".
      (`OPS-73`)
- [ ] **CNF-131** Key material is restored from backups alone with the primaries set aside; the
      failure-domain check is run against the real assignment and recorded, covering the
      key-role list in `DOM-10` and naming every escape key's backup. Record the Operator-identified
      spending key sets and demonstrate restoration of spending authority under the supplied
      descriptor, following `OPS-60`: "The Operator MUST identify the key sets that can spend
      under the supplied descriptor". Check that every condition of the descriptor waits for the lock of
      `DOM-11`, that no two keys or backups of different keys share a place, that none is at the user's home, and that the alarm of
      `OPS-60` was tested without the coordinator (`DOM-11` exempts a test-network
      vault with an escape operator). For a `k`-of-`m`
      wallet, record `k` and `m` and demonstrate restoration of enough distinct keys to reach
      `k`; `SEC-54` limits this formula: "The numeric threshold formulas apply only to a
      `k`-of-`m` escape wallet". Include a 2-of-3 assignment where
      reaching one key does not reach the threshold; a backup of that key MUST NOT count as
      another key. Outside that exemption a plan fails for a single-sig wallet, for the other-policy
      case in `CNF-78`, whose one key can spend alone, and for a 2-of-3 wallet with one condition that
      can be spent without the lock (`DOM-11`).
      The check also covers the coordinator-auth-key combination in `OPS-33`, which names
      "the coordinator auth key together with any escape spending key set". Each recovery
      holder is confirmed reachable; the stage's recovery-holder realism is recorded.
      (`DOM-10`, `SEC-54`, `OPS-33`, `OPS-58`, `OPS-60`, `OPS-61`)
- [ ] **CNF-132** The lifecycle drill of `OPS-63` is performed and records what broke, and is
      re-run by someone who did not design it; the lifecycle ADR names one model and every
      losing document it supersedes. (`OPS-62`, `OPS-63`)
- [ ] **CNF-133** The freeze's artifact set names one commit and contains the matrix run, the
      fresh public-chain spend and the commit statement; the Path suite is invocable,
      parameterised by network and vault, and returns pass or fail; no stage is entered with a
      gate of the stage table unmet, and each stage has written abort criteria, descent rules
      and a ratified, observed cap. (`OPS-55`, `OPS-56`, `OPS-64`, `OPS-65`, `OPS-66`)
- [ ] **CNF-134** The launch gate runs on every push under a commit-specific concurrency group,
      carries no unconditional-run step, retains the artifacts of `OPS-67`, and its scorecard
      states the debug profile and what a green run does not prove; the Fault suite, where it
      exists, gates no stage; no merged change is cited as a rollout authorization. (`OPS-67`,
      `OPS-71`, `OPS-72`)
- [ ] **CNF-135** An independent party rebuilds the alpha artifact byte-identically; the warning
      is in the artifact; every review finding has a recorded disposition re-tested against the
      shipped commit; the coercion procedure was closed by a human reviewer and a stranger's
      dry run, never by an automated pass. (`OPS-68`, `OPS-69`, `OPS-70`)

## Tiering — which of these gate what

An untiered checklist is an unbounded commitment. These tiers gate holding funds; they do not
forbid doing a cheap item early.

**The rule.** For each item, name the production event where its test would fail, then ask: can
the Operator undo it with a sweep, a rotation or an apology? would the Operator even know it
happened without this control? can a coordinator that turned hostile at the wrench trigger it
with no human in the loop?

**BLOCKING** — "no" to the first; "no" to the second where the hidden harm is irreversible; or
"yes" to the third for anything that moves a partial or a coin. The irreversible families are
**a coerced partial released** (`CNF-37`, `CNF-45`–`CNF-49`, `CNF-53`, `CNF-56`, `CNF-143`,
`CNF-144`, `CNF-158`, `CNF-159`, `CNF-177`), **silence broken** (`CNF-40`–`CNF-44`, `CNF-63`, `CNF-66`,
`CNF-150`, `CNF-152`, `CNF-160`, `CNF-161`, `CNF-164`, `CNF-167`, `CNF-172`, `CNF-182`), **a wrong
transaction agreed** (`CNF-5`–`CNF-12`, `CNF-51`, `CNF-59`, `CNF-76`, `CNF-77`,
`CNF-102`–`CNF-106`, `CNF-108`, `CNF-109`, `CNF-112`, `CNF-136`–`CNF-138`, `CNF-141`, `CNF-142`,
`CNF-163`, `CNF-168`, `CNF-186`), **a theft admitted** (`CNF-13`–`CNF-25`, `CNF-27`–`CNF-30`, `CNF-34`,
`CNF-38`,
`CNF-58`, `CNF-139`, `CNF-165`, `CNF-178`, `CNF-190`, `CNF-191`,
`CNF-192`, `CNF-194`, `CNF-195`, `CNF-196`), **a
secret escaped** (`CNF-78`, `CNF-188`, `CNF-83`–`CNF-85`, `CNF-95`, `CNF-116`, `CNF-117`, `CNF-169`,
`CNF-174`, `CNF-180`, `CNF-181`, `CNF-193`), **the chain
misread** (`CNF-87`–`CNF-92`, `CNF-151`, `CNF-154`, `CNF-185`), **the exit lost** (`CNF-96`, `CNF-126`,
`CNF-140`, `CNF-166`, `CNF-171`, `CNF-183`, `CNF-187`), **a coin spent
twice or a sweep under-covered by the coordinator** (`CNF-118`–`CNF-122`), the ingress and claim
invariants (`CNF-107`, `CNF-110`, `CNF-111`), and the epistemic pair without which every other
tick is testimony (`CNF-1`, `CNF-3`, `CNF-4`).

**PRE-SCALE** — failures the Operator absorbs at one-vault scale by watching every request and
reading every alert by hand: `CNF-26`, `CNF-31`–`CNF-33`, `CNF-35`, `CNF-36`, `CNF-39`,
`CNF-54`, `CNF-57`, `CNF-60`–`CNF-62`, `CNF-64`, `CNF-65`, `CNF-67`–`CNF-75`, `CNF-79`,
`CNF-81`, `CNF-82`, `CNF-86`, `CNF-93`, `CNF-94`, `CNF-97`, `CNF-99`, `CNF-100`, `CNF-101`,
`CNF-113`–`CNF-115`, `CNF-123`–`CNF-125`, `CNF-127`, `CNF-128`, `CNF-130`–`CNF-132`, `CNF-145`,
`CNF-147`, `CNF-148`, `CNF-153`, `CNF-157`, `CNF-162`, `CNF-170`, `CNF-173`, `CNF-175`,
`CNF-176`, `CNF-179`, `CNF-184`, `CNF-189`.
The trigger is whichever comes first: a second vault; a vault the Operator does not personally
watch; or a second independent implementation, at which point the wire items (`CNF-59`,
`CNF-70`–`CNF-75`, `CNF-145`) and the replay items (`CNF-147`, `CNF-148`) graduate to BLOCKING
because the wire contract and the trace both implementations replay against the formal layer
are then the only things shared.

**DEFERRED** — `CNF-2`, `CNF-98`, `CNF-129`, `CNF-133`–`CNF-135`: real, and gating the sealed
stages, the lift of the dust caps and the alpha rather than the first sealed vault.

**The blocking count** is derived from the lists above, not written here; a number in prose is
wrong the first time either end moves.
