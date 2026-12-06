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
      three at assemble, finalize and node load alike. (`CHN-1`–`CHN-5`)
- [ ] **CNF-6** The default `4224679 = 30375 | (1 << 22)` is a time-based relative lock of 180
      days; a vault sealed with another time-based value parses and a Recovery spend sets
      exactly the sealed value as `nSequence`; `0xffffffff` fails to satisfy the branch.
      (`CHN-4`, `CHN-10`, `OPR-78`)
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
      recomputed P2WSH sighash over the whole witness script. (`CHN-11`, `CHN-12`)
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

- [ ] **CNF-102** The node-key vector reproduces the complete Argon2id output and compressed
      public key; zero and out-of-range scalar outputs are refused without reduction or retry.
      (`MAN-17`, `WIR-33`)
- [ ] **CNF-103** Canonical descriptor fixtures reproduce lexical and alias normalization,
      checksums, hardened paths and ordered multipath; equivalent accepted spellings yield the
      same manifest bytes, and unsupported grammar is refused. (`MAN-39`, `WIR-34`)
- [ ] **CNF-104** The single-SHA256 commitment vector reproduces both preimage and digest,
      including integer framing and the distinction between display-order and internal-order
      txids. (`CHN-24`, `CHN-25`, `CHN-26`, `WIR-35`)
- [ ] **CNF-105** The user signer accepts each admissible request group, including a Refresh
      and a Spend with a valid nonempty ladder. A malformed final rung returns no signed member.
      Missing `witness_utxo` or disagreement with the selected full-parent output is refused
      before any signing. (`CHN-22`, `CHN-23`)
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
      weight units per input. (`CHN-34`, `CHN-16`, `CHN-20`, `WIR-36`)
- [ ] **CNF-141** A Normal-path witness is built, broadcast on a regtest backend, and confirms,
      with its elements in exactly this serialization order: the empty `CHECKMULTISIG` dummy, `t`
      federation signatures in descriptor key order, the user signature, a single `0x01` byte as
      the branch selector in the second-to-last position, the witness script last. The
      Recovery-path witness carries an EMPTY push as selector and no user or federation
      signature. A witness with the selector anywhere else, or federation signatures out of
      descriptor order, fails script validation — asserted by broadcasting it, not by comparing
      bytes. (`CHN-9`, `CHN-10`)
- [ ] **CNF-142** An Escape spends only vault outputs, pays every destination output to the
      escape descriptor, and has `nLockTime = 0`. Exercise `CHN-15`'s "every input's `nSequence`
      to `0xfffffffd`" on the base with an empty and a nonempty ladder, and on every rung.
      In otherwise valid, user-signed requests, fault one input's sequence in the base with
      each ladder shape and in each rung in turn: gate 25 refuses `escape:bump_ladder` and
      stages nothing (`SPN-27`: "any other sequence value refuses as `escape:bump_ladder`"). The
      composer's ladder derives rungs at `4×`, `16×` and `64×` the base fee, funds each from the
      largest output with ties to the lowest index, and drops a rung by each of `CHN-17`'s three
      rules exercised separately — over the sealed ceiling, funded output below 10 000 satoshis,
      increase below `CHN-16`'s minimum; with `escape_bump_max_fee_pct = 0` the ladder is empty.
      (`CHN-14`, `CHN-15`, `CHN-16`, `CHN-17`, `SPN-27`)

## Policy checks

- [ ] **CNF-13** Every check of `POL-6` has a passing and a failing test on both the spend and the
      Escape, the latter with the `escape:` check prefix. (`POL-6`, `POL-13`, `SPN-27`)
- [ ] **CNF-14** The evaluation order holds: a spend that is both non-allowlisted and over the
      Hot cap is `DEST_NOT_ALLOWED`; one both over the cap and over the fee cap is
      `HOT_BUDGET_EXCEEDED`. (`POL-6`)
- [ ] **CNF-15** Exercise `POL-4`'s "derive indices `0..=max` if it has a wildcard": a
      successful wildcard derivation at `max_derivation_index` matches; a successful script at
      `max + 1` does not match when it differs from every derivation actually scanned in the
      descriptor (`BtcPolicy.Membership.not_matches_beyond_max`). Include a descriptor with
      wildcard and definite paths, and the zero bound. Exercise `POL-4`'s "both the external
      and the internal chain are scanned" and "A definite descriptor ignores `max`".
      Exercise `POL-4`'s "An index the library cannot derive is skipped": a failed index
      contributes no match, even for an empty output script, and a later successful derivation
      can still match. An everywhere-failing derivation matches nothing. These are runtime
      acceptance tests; the formal proofs do not establish implementation conformance.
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
      base Escape must emit `tx = escape` and the corresponding prefixed outer check. Compare
      decoded pure-check lists across honest nodes with identical evaluation inputs, without
      requiring cross-node serialization equality. (`API-25`, `SPN-27`)

      With otherwise valid signatures over the submitted prevout evidence, supply multiple
      confirmed script/value mismatches against the backend, including each mismatch kind;
      assert the ordered input list. Absent/unconfirmed prevouts do not enter that list. On
      Refresh and Clawback separately, arrange mempool-spent inputs failing the replacement test
      and assert `replacement_inputs`, `UNKNOWN_INPUT` and the respective transaction role;
      include multiple failed inputs and a passing replacement twin. Reach the refresh interval
      check with earlier checks passing, test too-young and unconfirmed creating transactions
      separately and together, and assert the precise input list. At equality of the interval
      assert no age refusal; differing tips may change the chain-dependent list. Use controlled
      chain answers to isolate these checks without changing their order.
      (`API-25`, `SPN-25`, `SPN-43`, `SPN-46`, `SPN-50`)

      Assert omission for every no-list category in `API-25`, including each preceding
      emptiness/map-count row at the evaluator boundary, signature failures, classification,
      fees, budgets, capacity and rung-only failures. Paired normal/duress Spend requests that
      reach each applicable eligible check must have identical diagnostic members within one
      node; a PIN refusal must not expose later diagnostics. Refresh and Clawback tests remain
      pin-less. Replay each cacheable list-bearing spend refusal with the exact PSBT under a
      fresh nonce and assert the member is verbatim; mutate derivation metadata without changing
      the commitment and assert fresh evaluation. Change the relevant chain/replacement state
      and assert fresh verdicts, and verify Escape and ladder refusals never populate the
      spend-refusal entry. (`API-25`, `DUR-1`, `SPN-23`, `SPN-24`)

      Exercise the coordinator with a valid nonempty list for each admissible side/code family
      and every transaction role it can send; assert those members are usable diagnostics.
      Then inject malformed types, missing fields, empty entries, duplicate/descending indices,
      mixed sides, both/neither index field,
      negative/fractional/out-of-bounds indices, extra entry fields, excess entries, non-Boolean
      `truncated`, a true truncation flag on a short prefix, unknown codes, incompatible code
      families, wrong output-hint codes, a head code differing from the outer code, an unsent
      transaction and a rung role. Assert whole
      member discard, bounded allocation before decoding, and the same refusal delivery/watch/
      retry behavior as the absent-member twin. Vary `check` and `detail`, including an Escape
      prefix and secret-like text, and show they supply no diagnostic authority.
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
- [ ] **CNF-18** `hot_outflow` excludes vault and escape outputs and the fee, sums several hot
      outputs, counts an unrecognised output, and the per-transaction cap refuses exactly when
      `outflow > hot_max_per_tx` — equality passes, one satoshi over refuses — for every class.
      (`POL-11`) *(reference: `prop_refusal_core`)*
- [ ] **CNF-19** The fee cap admits `fee × 100 = 10 × total_in` and refuses one satoshi more;
      outputs exceeding inputs is `PSBT_INCONSISTENT` / `fee_cap`; an empty input or output set
      is `psbt_consistency`. (`POL-7`, `POL-12`)
- [ ] **CNF-20** The policy core has no clock, chain, PIN, network or mutable-state dependency,
      demonstrated the way the language allows — in Rust, a dependency list of exactly the
      consensus and descriptor crates and no I/O in the module. (`POL-1`, `POL-15`, `OPS-46`)
- [ ] **CNF-21** An allowlist or escape descriptor whose extended-key flavour disagrees with the
      sealed network is refused at assemble, at finalize and at node load, naming the role and
      never printing key material; a definite key passes on every network. (`POL-8`)
- [ ] **CNF-22** A spend paying 99% to the hot wallet and dust to the escape wallet passes
      evaluation — every output is allowlisted — and is refused `PSBT_INCONSISTENT` /
      `transaction_class` by classification under BOTH PINs; the conformance suite MUST
      construct this spend end to end, not only at the unit level, and MUST be shown to go red
      naming that scenario when the mixed arm is faulted to return escape-class. (`CHN-30`,
      `POL-10`, `DEF-15`)
- [ ] **CNF-23** Property: over arbitrary output sets against fixed vault, escape and hot
      descriptors, an attacker-controlled output is only ever hot-class or refused — never
      escape-class, never refresh-class — and the refusal core matches an independent oracle.
      (`CHN-30`, `CHN-31`) *(reference: `prop_refusal_core`)*
- [ ] **CNF-24** A refresh-shaped SpendRequest and a non-refresh RefreshRequest are both refused
      `transaction_class`, and an Escape that is not escape-class is `escape:transaction_class`.
      (`CHN-32`)
- [ ] **CNF-25** A SpendRequest whose spend is escape-class is refused `transaction_class`
      under both PINs, and the same transaction submitted as a ClawbackRequest passes classification
      subject to `SPN-51` registration; a
      ClawbackRequest whose transaction is hot-class or refresh-class is refused
      `transaction_class`. (`CHN-32`, `CHN-35`)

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
      with the same gate facts and `DUR-1`'s “states related by `BtcPolicy.Silence.Coupled`”.
      For fresh Spend, Refresh and Clawback, hold the reservation exclusively and make the
      last principal input fail `USER_SIG_INVALID` or `BAD_SIGHASH`. Read the history and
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
      `SPN-43`, `SPN-50`, `STO-7`)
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
      arm, sweep authorization, selected Escape's set bit and the freeze before a fire pass.
      Staging and replay acceptance alone leave the node unarmed; the hot partial never leaves,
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
      row authorized and the release cursor unchanged. With live direct prevout evidence and
      all other release checks passing, the node journals and releases the Hot share. In separate
      branches for a null required prevout and a failed read, assert no journal row, queued share
      or cursor advance. In the positive branch, with an exact quorum held and the child still
      unseen on the network, the node's assembly refuses on parent authorization.
      The release is not undone. A duress twin inherits the mark, does not release this Hot
      share, and still requires the automatic Escape's own checks. Compare the request, replay
      and holder observations before `T`. This release and assembly case requires separate
      evidence from the existing replay cases. (`SEC-9`, `DUR-5`, `DUR-8`, `DUR-21`, `DUR-29`,
      `SPN-38`, `SPN-39`, `WTC-24`)
      *(reference: `duress-resubmission`,
      `preflight_concurrency::a_fetch_failure_does_not_override_an_already_accepted_replay`;
      the elapsed-clock case requires separate evidence)*
- [ ] **CNF-30** The velocity window refuses when the live sum plus the new outflow exceeds the
      cap, refuses at 4 096 reservations naming capacity, ages against the monotonic clock while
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
      time. In separate runs use periodic prune, a fresh refresh miss, and a fresh claw-back miss
      before verification.
      Compare registry membership, refunded amounts, later velocity and four-slot pair admission
      results on both sides. Show the returned headroom can admit a new frozen candidate and
      that the frozen node cannot give it new partial authority or send it.
      (`POL-16`–`POL-19`, `POL-21`, `SPN-29`, `SPN-41`, `SPN-43`, `SPN-50`, `DUR-11`)
      *(reference: `censorship-residual-bounded`)*
- [ ] **CNF-31** A refresh is `REFRESH_SUBORDINATED` while any spend is pending or in its
      preflight, including one whose inputs do not overlap the refresh; the two halves of the
      predicate produce byte-identical refusals. (`SPN-45`)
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
      crossed pairs, swapped roles, equal ids (also on an empty registry), mismatching transaction,
      hot classification or expiry, and an unpaired claw-back in either position, each with the
      request's own `fire_at` passing gate 27 (`SPN-30`). Every refusal returns
      `PSBT_INCONSISTENT` / `candidate_identity` and leaves all residents unchanged.
      Exercise a differing ordered rung-txid list, including empty versus nonempty, and valid
      changed PSBT bytes with identical transactions and ordered rung txids: the former refuses,
      the latter stays compatible after fresh evaluation. For the changed-bytes case, under
      the normal PIN, accept a hot spend with PSBT bytes A at `t0` under a fresh nonce.
      At `t0 + Δ`, accept re-signed
      bytes B with the same transactions and ordered rung txids under a fresh nonce, keeping
      the first pair resident. Choose `Δ > 0` and
      `expiry ≥ t0 + Δ + hold_secs + combine_slack_secs`, so both requests' own fire times fit.
      Assert B's `Accepted` carries A's `first_seen` and `remaining_secs`. Before A's `fire_at`,
      with the prevout fetches failing but the admission, PIN and post-preflight clock gates
      passing, resend A and then B, each with a fresh nonce and coordinator signature while
      preserving its PSBT bytes; assert both return A's cached `Accepted` verbatim.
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
      accepted with its own `first_seen`.
      In a separate fixture, use Hold 300, slack 40, delay 200 and epsilon 1; accept A
      with the duress PIN at wall/HotClock (10,10), complete its holder decision at (11,11),
      and select its Escape. With no other hot candidate or later deadline update, assert
      T = 210. Keep the deadline driver's sign-lock acquisition waiting while a prune at
      (251,251) removes the selected pair strictly past T + slack; keep signed expiry 900,
      every acceptance key and A's first response retained, with no settlement or Lockdown
      yet landed. At (260,260), before Lockdown wins that lock, send valid changed PSBT bytes
      B with the same transactions and ordered rung txids under a fresh nonce, matching no
      retained key or recorded refusal, with every admission, PIN and clock gate passing.
      Gate 27 and registration both find the pair absent; B's own fire time is 560 and passes.
      Accept B with the normal PIN; this does not cancel earlier duress metadata or the freeze.
      Assert B returns (first_seen = 260, remaining_secs = 300).
      While the replacement remains resident, accept another compatible changed-bytes request
      matching no retained key or recorded refusal and assert that replacement's recorded instants are returned.
      Replay A and B under fresh nonces while their keys remain retained; both return A's
      first `Accepted` verbatim. Assert registry and schedule behavior under `SPN-32` and
      `DUR-14` independently of the reported instants; assert no hot release on the armed node.
      Separately exercise a compatible resident replacement without A's response retained:
      a fresh acceptance returns that replacement's recorded instants.
      This is conditional on a log state the implementation permits; it chooses no pruning clock.
      In an unarmed normal-PIN fixture use Hold 300, slack 40, expiry 900, maximum age and
      budget window 1000, and delivery horizon 60. Accept A at wall/HotClock (10,10), complete
      its normal holder decision, and release its partial at (310,310), with too few partials
      to finalize and with no broadcast or settlement. Prune its expired pair at (901,311),
      with no acceptance or holder decision at that excursion. At (400,312), accept valid
      changed-key B under a fresh nonce with every gate passing and the reservation from
      HotClock 10 still charged; complete B's normal holder decision at (410,313). At
      (700,314), with the remaining peer and fire checks passing, assert B can fire: its
      window is open, the ratchet does not close it and 314 − 10 >= 300. Only two HotClock
      seconds have passed since B's acceptance. In both log states, with A's response retained
      or absent when the implementation permits it, assert B returns
      (first_seen = 400, remaining_secs = 300). That 300 is the
      recorded interval, not a promised new 300-second wait. Do not advance the nonce
      high-water or hot ratchet at the prune; no hot acceptance at the excursion releases
      the charge. Both log states are conditional tests and choose no pruning clock.
      Settle a claw-back, replay the defeated
      pair under a fresh nonce, reach its holder decision, then evict the claw-back from the chain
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
- [ ] **CNF-37** Release sends the prefix of rungs from the release floor through
      `min(latch, quota_rung_cap)`, samples the release time after the guard is held, and sends
      nothing for a frozen hot candidate or a closed pair. Quotas below the reserved allowance
      do not underflow; a batch unable to fit a complete rung sends nothing and advances no
      release bookkeeping; computed caps never exceed the last rung. The cursor starts at 0,
      advances to `U + 1` only on a pass that released at least one rung, and is never rewound:
      a quota-starved candidate whose budget affords at least one rung
      (`affordable_rungs ≥ 1`) reaches its top rung across successive passes instead of
      re-sending its lowest rung forever, and a pass that releases nothing leaves it unchanged.
      At 2-of-3, with every node at `NCH-15`'s default quota of 600 and every other check
      passing, submit two claw-backs, one over 598 inputs and one over 599, both within
      `OPR-35`'s vsize bound. Both are accepted, signed and registered. The first releases
      rung 0 on a pass at which it is due; the second releases nothing on any pass, its cursor
      stays at 0 and no node sends a partial of it, since
      `affordable_rungs = rung_budget ÷ inputs_per_variant` is `0`.
      At 2-of-3, give two armed nodes the same freshly registered selected Escape over two inputs
      per variant, with a ladder, every rung admissible and every other check passing, one node
      configured at `per_peer_quota_per_min = 3` and the other at the default, and run at each
      node at least one fire pass at which the Escape is due under `SPN-38`. On every such pass
      the first node releases no partial of any rung, its base included, and its cursor stays at
      0; the second releases rung 0 on its first such pass.
      (`SPN-38`, `DUR-8`, `DUR-27`, `NCH-15`, `SPN-50`, `OPR-35`)
- [ ] **CNF-38** Mempool settlement removes input-conflicting hot candidates from `/pending`
      but retains their reservations independently of candidate residency. Subsequent conflicting
      confirmation, including an armed Escape, refunds nothing at the confirmation: an unexposed
      reservation of a candidate it invalidated is not refunded while that candidate is resident,
      and is refunded only once that candidate is no longer resident and the wall has passed its
      signed expiry; an exposed one is never refunded; removing candidates alone does not refund
      them. Expiry and aging follow the budget rules.
      On an armed node holding a selected Escape whose window is open and whose latch is at rung
      1, with that Escape spending an input of its paired Hot spend and the Hot spend's entry
      still pending before its expiry, put rung 1 as finalized by other nodes in the mempool the
      node reads, with no rung confirmed and the latch still at 1 on that pass. Before the pass
      deliver to the node `t` distinct eligible partials on every input of rung 1. On that pass
      the node tests no rung of the Escape for mempool acceptance and broadcasts none: the
      resident branch of `DUR-31` withholds the attempt, and `WTC-24`'s ancestry check, which
      reads rung 1's own inputs as spent by the resident rung, refuses it as well, so the check
      fails only an implementation that skips both. At its settlement of that sighting, before any
      confirmation, the Hot spend leaves `/pending` and, still resident, is terminal and never
      due; its reservation stands, and the Escape stays resident and is not marked broadcast.
      Then confirm rung 1: nothing is refunded at the confirmation. From the same starting state,
      confirm rung 1 with no earlier mempool sighting read by the node, and assert the same
      removal at its settlement of the confirmation. An implementation that keeps the entry until
      a confirmation fails the first case.
      (`SPN-33`, `POL-18`, `POL-19`, `DUR-33`, `DEF-5`, `DUR-31`, `SPN-39`, `WTC-24`)
- [ ] **CNF-39** A request fans out to every peer exactly once and ends after one round at
      `n × (n − 1)` relays; a node never relays a request whose nonce it did not consume.
      (`SPN-35`, `NCH-28`)

- [ ] **CNF-155** Register a hot spend and change-free Escape, then submit the Escape's identical
      complete PSBT as a claw-back with the same wallet, expiry, node policy version and
      witness_utxo values, using a fresh nonce. With earlier gates passing, expect
      `PSBT_INCONSISTENT` / `candidate_identity`; retain every resident field, pair link,
      window, release cursor, partial, authorized txid, pending entry, Hot reservation and overlay.
      Discard newly generated partials; nonce consumed, marker released, propagates without staging,
      no refusal replay entry. Repeat on idle and pre-deadline armed nodes, before opening and after
      release where Lockdown has not latched; a latched node instead refuses `lockdown` first.
      Same-id metadata differences still reach the identity check after fresh validation. A
      different valid expiry goes through ordinary checks and has no promised acceptance. The
      reverse-order pair registration still refuses the resident unpaired claw-back. (`SPN-51`)
- [ ] **CNF-156** A pair acceptance never answers a singleton claw-back. Exact singleton retries
      with fresh nonce/signature return the first Accepted verbatim after earlier gates pass;
      re-relay without signing again or reopening/resetting a closed, terminal or progressed resident.
      Changed PSBT metadata under the same commitment misses until freshly validated; a successful
      new key preserves both earlier keys and the first response. Changed commitment, spend-role
      refusal, live reused nonce, stale expiry and Lockdown exercise their respective paths.
      Cacheable claw-back evaluation refusals after user verification match role/id/exact bytes
      and preserve fault bytes. Registration identity refusals commit the charge and are
      re-decided. With a clear latch, repeat the matching
      claw-back after the selected pair's effective close and before its signed expiry. On a
      fresh miss the cleanup takes both pair members before verification, and the singleton
      acceptance records its own first-seen time. Compare the retained records and prior journal
      across cleanup, refusal, acceptance and exact replay. (`SPN-50`, `SPN-41`, `SPN-24`)

## Duress and Lockdown

- [ ] **CNF-40** SILENCE is gated deterministically: for each of at least these request shapes —
      first Carrier, armed, fresh and replay-cached claw-back, replay-cached hot, Hot-budget
      refusal, a locked-out node, and an in-flight receipt for the same nonce — the synchronous
      response, the ordered handler operations, a pin-masked projection of the whole channel
      store and of the whole sign state including the attempt budget, the schedule-work counts,
      the PIN evaluation count and the Carrier derivation count are identical under both PINs.
      Wall-clock skew is measured and reported as advisory only. (`DUR-1`, `SEC-47`, `DEF-11`)
      *(reference: `normal_and_duress_ingress_op_sequences_*`, `two-spend-probe`)*
- [ ] **CNF-41** `/healthz` and `/pending` bodies are byte-identical between a node armed through
      the production confirmation path before `T` and an idle twin from the same configuration,
      and between the same request under the normal and the duress PIN. (`API-20`, `API-21`)
      *(reference: `healthz_is_byte_identical_on_an_armed_pre_t_node`,
      `pending_is_byte_identical_*`)*
- [ ] **CNF-42** Both Argon2id digests are evaluated on every SpendRequest in fixed order, the verdict
      is constant-time selected with a double match reading as duress, an empty or over-long PIN
      is forced wrong AFTER both evaluations, and the attempt budget is charged once with
      normal ≡ duress ≡ no-op. (`SPN-16`, `MAN-23`, `SEC-23`)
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
      match a recorded Spend refusal whose incoming Escape has an exact retained binding: the
      intent names that refusal's pair. Controls: a duress entry whose PSBT bytes differ from every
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
      them differs; the freeze is asserted for the duress run alone, since under the other two PINs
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
      settled or made terminal by a claw-back while its window is open still caps the arm; and
      after the ratchet passes a hot spend's close, an arm on a wall stepped back inside its old
      window is not capped by it. On every later hot acceptance the deadline becomes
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
      subsequent spend, refresh and claw-back is `FRAUD_SUSPECTED` and the in-flight Escape combine is not
      blocked. (`DUR-7`, `DUR-19`, `DUR-32`) *(reference: `fire-time-failure`,
      `reorg-duress-lockdown`)*
- [ ] **CNF-49** A sign lock or store lock poisoned by a panic makes the fire pass release
      NOTHING, forces the Lockdown latch through the lock-free path, stops the driver passes, and
      freezes the heartbeat beside `locked_down: true`; opening the pair and setting the arm bit
      are one atomic write. (`DUR-9`, `STO-10`, `DEF-4`)
- [ ] **CNF-50** The sweep selects the cheapest admissible rung at or above the bump target, falls
      back to the most expensive admissible rung, never selects below the latch, and the latch is
      monotone and bounded by three; with one rung it reads no fee signal. (`DUR-26`, `DUR-27`)
- [ ] **CNF-140** Select each eligible confirmed duress Escape under `DUR-10`, including its
      reserved-slot rule for refusals at gates 13, 14, 16, 20a and 21. On
      3-of-5 with three distinct duress Carriers delivered so that nodes confirm them 2/2/1,
      use Escape families over the same eligible inputs with sufficient coverage, quotas and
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
      bit remains clear is never released even after another Carrier arms the node: `DUR-10`
      requires "BOTH `sweep_active` AND that entry's own duress bit". Exercise the inherited
      set-bit case separately through `CNF-29` and the bound-refusal cases through `CNF-44`.
      The holder decision's set insertion, scan and window refresh
      are byte-identical under both PINs; a shrink of `T` re-installs every selected window.
      Drive the second Spend after its hot parent confirms, and separately after it becomes an
      authorized resident parent. Check the full live map, compatible floor and coverage on
      the same outpoints in both runs. Include an unrelated live input left by a partial-input
      conflict, a rung-child with a stripped old rung, conflicting retained claims, an unchecked
      output-capture attempt and a counted Escape-change input. Expiry, removal and rebirth
      must keep retained history. Exhaust each history ceiling independently and show a bound
      Spend refusal, no new retained entry or spend authority, and the selection limits of
      `CNF-44`. Check the refund
      boundary in `CNF-35`.
      (`DUR-10`, `DUR-20`, `DUR-21`, `DUR-24`, `DUR-28`, `DUR-31`, `SPN-38`, `SPN-41`, `ADR-0020`,
      `ADR-0027`)
- [ ] **CNF-149** On `n = 5`, `t = 3`, use honest nodes with no prior candidate or partials
      for this base. Start with one common user-signed base and three already signed distinct
      higher rungs `r1`, `r2`, `r3`, all satisfying ingress. Keep the
      same spend, expiry, base bytes and user-signature material in every request; the
      coordinator only strips rungs and authenticates the shortened requests, obtaining no
      new user signatures. Give each shortened request body a distinct fresh coordinator nonce.
      Deliver `{base, r1}` first to two nodes, `{base, r2}` first to two,
      and `{base, r3}` first to one, under duress. Each node accepts its first pair and retains
      that local ladder. Then allow normal relay and holder decisions for every variant:
      `SPN-32`'s "same **ordered rung txids**, including the empty list" makes later different
      ladders refuse `candidate_identity`, while its "Staging on registration refusal
      remains governed by `SPN-5`, row 29 (Staging: “yes”)" permits holder progress; assert that
      refusal never merges or replaces the resident ladder.
      Arrange timely holder quorums for each locally accepted Carrier so all nodes open and
      select their common Escape. Keep every local variant admissible throughout fire, including
      the base at maximum and exact finalized vsize, with a target that latches each local top
      rung. Provide enough successful fire passes, quota and partial delivery within every fire
      window to release the full local prefix and deliver every base partial to every node.
      `NCH-24` requires "the rung is found by txid" and "the user-signature hash matches":
      assert that the base pools across all nodes, while each higher rung's retained/released
      partials come only from its original two, two or one nodes, never a quorum. Partials
      computed during a later refused registration do not enter the resident ladder or release.
      Observe each node's finalization result
      as the base, under `DUR-28`'s "highest rung at or below the latch with `≥ t` distinct eligible
      signers on every input". Hold backend submission until all local finalization results
      have been captured, so another node's broadcast or settlement cannot hide a result.
      No initial delivery fails ingress; no node dies, expires, exhausts quota or loses required
      delivery, and no input conflict or admissibility failure explains the absence of higher-rung
      quorum.
      This tests `SEC-21`'s "at worst to the base when that base is admissible", not confirmation
      or progress under arbitrary delivery failure. (`CHN-15`, `CHN-16`, `SPN-27`, `SPN-32`,
      `SPN-35`, `SPN-38`, `DUR-5`, `DUR-10`, `DUR-21`, `DUR-23`–`DUR-28`, `NCH-24`, `NCH-27`,
      `SEC-21`)
- [ ] **CNF-143** `DUR-28` requires finalization at "the highest rung at or below the latch with
      `≥ t` distinct eligible signers on every input". Show that a rung above the latch with an
      eligible quorum is skipped. Demonstrate per-input finalization
      in separate runs with a common, accepted Escape ladder consisting of a base and a higher
      rung, each with exactly inputs 0 and 1. Reach the holder quorum, select and activate the
      Escape under duress, and reach its open fire window with the latch at the higher rung.
      Keep both rungs admissible at maximum and exact finalized vsize, the candidate resident,
      due, unexpired and nonterminal, and its inputs unspent. Provide enough quota and successful
      fire passes to release the finalizing node's prefix through the latch. All partials counted
      below must be valid for their rung and input, with matching user-signature hashes; deliver
      peer partials through the authenticated channel and observe their acceptance. Hold further
      partial delivery and all backend submissions until the finalization result is captured;
      no rung is already visible in the mempool or chain.

      First, for `t ≥ 2`, arrange exactly `t` distinct eligible signers on input 0 of the higher
      rung and exactly `t − 1` on input 1, including the finalizing node's own partial in each
      set. Give the base `t` distinct eligible signers on every input, again including that
      node's own. On the fire pass, observe successful finalization of the base and no
      finalization of the higher rung: merely observing no broadcast does not pass.

      Separately, with `n = 3`, `t = 2` and distinct signers A, B and C, finalize at node B.
      On the higher rung give B exactly A+B on input 0 and B+C on input 1: B's own partial is
      already held on both, and only A's input-0 and C's input-1 partials are delivered there.
      Observe successful finalization of that higher rung. Each input meets the threshold
      independently; an identical signer subset across inputs is not required. `NCH-23` sends
      "one message per released rung per signed input" and `NCH-25` stores "at most one partial
      per `(rung, input, signer)`". Admission refusal, invalid partials, a candidate that is not
      due, expiry or settlement cannot substitute for either finalization result.

      The re-authorization under the store lock immediately before
      the send is the linearization point between arming and sending: with the freeze bit set, or
      the Escape removed from `selected_escapes`, AFTER package acceptance returns and BEFORE the
      send, nothing is broadcast. Demonstrate it by injecting exactly that ordering, because a
      check placed before assembly instead of before the send passes every other item here and
      leaves the window `DUR-11` exists to close.
      Inject a history, registry, lineage or view generation change between proof and final send.
      In a separate 2-of-3 run, use one-rung quota per pass. At A, authorize only the base
      locally. Deliver B's authorized base then bump witnesses for every input while the window
      is open. The higher rung has a raw held quorum using A's unjournaled ingress rows. Observe
      the base finalize and pass the same later checks. A local journal row for the wrong exact
      binding leaves that result unchanged. In one continuation authorize and journal A's
      exact bump rows and observe that those witnesses now count. In another, deliver C's
      authorized bump rows and show the higher rung finalizes using B and C alone. With that
      eligible top quorum present, refuse the
      selected rung at the package check and observe the pass ends without a base attempt,
      although base passes on the same view when the eligible top quorum is absent. Verify the
      fee latch and cumulative release cursor through these attempts.
      In a further 2-of-3 run, deliver the duress Carrier to A after B and C, so that A's
      `first_seen`, and with it A's `T` (`DUR-13`), is later than theirs. When B's and C's
      windows open, let them release their partials for every rung through their latches on
      every input, and deliver them to A before A's window opens. Hold B's and C's backend
      submissions, so that no rung of the Escape is in A's mempool or chain, until A's results
      below are captured, and drive at least one fire pass at A after those partials are stored
      and before its window opens. On each pass of A before its window opens, observe that A
      finalizes, assembles and package-tests nothing of the
      Escape: no mempool-acceptance request for it reaches A's backend and no send is
      prepared. Observing no broadcast does not pass, because the send's re-authorization
      refuses it anyway. On A's first fire pass inside its window, observe A finalize the
      highest rung at or below its latch with an eligible quorum, pass the later checks and
      send.
      Exercise a linked retirement observation at nine, ten and eleven inclusive confirmations,
      a returned-tip fork straddle, a range exceeding its independent reservation, an incomplete
      or timed-out scan, and the race between
      retirement and any-rung exposure. On overlap, an exposure recorded first prevents
      retirement, and a retirement committed first prevents fresh automatic authorization.
      Show that a removed certificate anchor suppresses new automatic authority without
      clearing masks or the journal.
      (`DUR-11`, `DUR-13`, `DUR-27`, `DUR-28`, `DUR-29`, `DUR-31`, `SPN-38`, `SPN-39`, `NCH-23`,
      `NCH-25`)
- [ ] **CNF-51** Coverage and the floor are evaluated in overflow-safe arithmetic on outputs at
      the maximum finalized vsize before release and on the exact vsize after finalization; a
      rung that overpays past `100 − coverage` percent is never selected. (`DUR-23`–`DUR-25`)
- [ ] **CNF-52** The bump target is `⌊median(block at tip − tip mod 6) / 5⌋ × 5`, reads no
      mempool, and an error or absent reading yields `target = 0` — after which `DUR-26` still
      selects the cheapest admissible rung at or above the sealed floor and still honours the
      latch, so a test asserting "the base rung" is only correct when rung 0 is admissible and the
      latch is 0. The median follows `WTC-2`'s
      five steps exactly: non-coinbase population and non-coinbase denominator, per-transaction
      score `⌊fee × 4 / weight⌋`, weight-accumulated to the first score with
      `2 × cumulative ≥ total`, no interpolation, empty ⇒ 0. A block of many small high-feerate
      payments beside a few large consolidations MUST be exercised, because that is where a
      count median and a weight-weighted median diverge by orders of magnitude rather than by
      the five-unit step. (`DUR-30`, `WTC-15`, `WTC-2`)
- [ ] **CNF-53** An Escape over a replaced external parent never releases a share, and Lockdown
      at `T` holds regardless. (`DUR-22`, `WTC-24`) *(reference: `toxic-parent`)*
- [ ] **CNF-54** An Escape chains off an in-flight refresh's output rather than conflicting with
      its input; coarse subordination holds; the coerced spend is dead. (`DUR-22`, `SPN-45`)
      *(reference: `in-flight-refresh`)*
- [ ] **CNF-55** With equal public request and admission inputs, applicable role, registry and
      Lockdown verdicts, backend inputs and external faults, exercise the ordinary claw-back at
      ingress on an armed node and on an idle one. Compare the responses and the added history
      work across both states and PINs, including ordered visits, bytes and allocation. Check a
      failed automatic Sweep snapshot and a one-sided automatic journal advance separately.
      Run a fresh claw-back miss, latch clear, on a node armed under the duress PIN and on one
      that took the same holder decision under the normal PIN, each holding the selected pair
      whose Escape commitment the claw-back names, before that pair's signed expiry and with the
      claw-back's other checks passing. Before `T` both prunes keep the pair and both nodes refuse
      `PSBT_INCONSISTENT` / `candidate_identity` alike. Strictly past `T + combine_slack_secs` the
      armed node's prune takes both pair members before verification and the claw-back is
      accepted, while the other node keeps the pair and refuses `candidate_identity`.
      A claw-back touches no PIN
      budget, no intent and no overlay; one that spends the armed Escape's inputs is signed, and
      while it is resident or confirmed at `T` the conflicting Escape releases nothing.
      Eviction removes residency evidence but leaves the recorded authority and accounting. A
      locked-down node refuses it. (`DUR-36`, `SPN-41`, `SPN-50`, `SPN-51`)
      *(reference: `escape-class-sequences`)*
- [ ] **CNF-56** A killed node cannot restart on the same generation and cannot rejoin.
      Supply an admissible common rung with exact eligible shares from at least `t` armed
      survivors, timely delivery and successful final checks. The Escape can fire. In a fresh
      case with no earlier usable shares and fewer than `t` participating signers it cannot fire.
      Also exercise the `SEC-21` same-tip case with five armed survivors, two eligible signers
      and three local coverage refusals. Assert two exact shares, no quorum and the independent
      Lockdown outcome. (`DUR-18`, `DUR-28`, `STO-1`, `STO-4`) *(reference: `reboot-death`)*
- [ ] **CNF-57** An armed Escape whose confirming block is re-orged out re-settles from the
      retained candidate at the rung `DUR-28` finalizes, the latch not raised by the reorg, and
      still beats the coerced spend whose input the reorg re-opened. (`DUR-31`) *(reference: `reorg-escape-resettles`)*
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
- [ ] **CNF-67** Each endpoint attempt carries a fresh envelope, the retry schedule of `NCH-8` is
      followed, a `RATE_LIMITED` wait does not advance the backoff, and a message past its
      deadline is given up. Check first delivery and retry after a sender view change using the
      exact recorded row, recipient and original queue entry. Change the row or recipient and
      assert refusal. A poisoned node withholds the row. Ordinary Lockdown permits the in-flight
      Escape combine. (`NCH-7`–`NCH-9`, `DUR-7`, `DUR-9`, `DUR-29`)
- [ ] **CNF-68** A partial on an unknown or expired candidate answers `UNKNOWN_CANDIDATE` (and
      the expired one is evicted, its unexposed reservation refunded when `POL-18` makes it
      refundable), a duplicate is an idempotent
      `ACCEPTED` that never displaces the first, and a partial on an inadmissible rung is
      released to nobody. Deliver the same authenticated partial naming an expired unexposed
      Hot spend to frozen and ordinary twins before the horizon, with the same delayed-window
      exemption result. Compare the expired reply, single-candidate eviction, pending log
      and due refund. Repeat with effective time past expiry and the raw sample at expiry:
      the lookup evicts in both runs and the charge stands. (`NCH-24`–`NCH-26`, `POL-18`, `POL-21`,
      `SPN-41`, `DUR-27`)
- [ ] **CNF-69** A peer assertion or partial never authorizes a new signature or early release.
      A positive control shows the same listener parses a validated share from every honest
      node while the federation is whole. A relayed coordinator-authenticated request executes
      local ingress and may sign only after local acceptance. (`NCH-3`, `SPN-2`, `NCH-27`)
      *(reference: `wiretap_positive_control`; request-relay case requires separate evidence)*

## The HTTP API

- [ ] **CNF-70** Every route answers its documented status codes and bodies — 413, 408, 400, 500
      on `/sign`; 429 and 500 on `/pending`; the tagged 400/409/429 on `/channel`; 404 and 405
      elsewhere, both with empty bodies — and the `/sign` job detached by the handler deadline
      still commits its verdict. (`API-2`–`API-8`, `API-22`, `WIR-1`, `WIR-9`)
- [ ] **CNF-71** `/events` loses nothing and duplicates nothing across cursor reads, its cursor
      advances with nothing new, a re-scanned spend does not re-alert, and eviction at 1 024
      releases the key. (`API-17`, `API-18`, `WTC-20`)
- [ ] **CNF-72** `/healthz` has exactly the five fields, the heartbeat is bucketed to 10 seconds,
      published by the deadline driver alone, and never regresses on a backward clock step;
      `vault_wallet_serving` reads `false` against a backend started with `-disablewallet` and
      the node logs one warning at boot. (`API-19`, `API-20`, `WTC-3`)
- [ ] **CNF-73** A concurrent `/pending` read is shed with 429 immediately, the permit survives
      the poller disconnecting, and a poisoned lock answers 500. (`API-22`)
- [ ] **CNF-74** Unknown members in a request are ignored, the retired `signed_psbt` response
      shape does not decode, and a body without `escape` does not decode. (`WIR-4`, `API-10`,
      `API-12`)
- [ ] **CNF-75** Decoder robustness: arbitrary bytes, near-valid bodies with one field replaced,
      one byte flipped or a truncation, and authenticated garbage — a correctly signed envelope
      or request whose payload is noise — never panic at any parser, and the near-valid corpus
      asserts the EXACT reject reason. (`API-5`, `NCH-18`) *(reference: `prop_decoder`,
      `prop_decoder_robustness`)*

      Add a `non_witness_utxo` with a consistent parent to an otherwise accepted request's
      spend, Escape, one rung, refresh and claw-back PSBT in turn. Each answers HTTP 400 at its
      existing decode step, after the same earlier gates, with an `API-3` error body whose
      detail text is not asserted: the nonce stays consumed, nothing is relayed or staged, no replay-log
      entry is written, and the response is identical under both PINs. With a fourth rung the
      ladder bound still answers first. After the stripped request is accepted, its
      parent-bearing copy under a fresh nonce fails at decode and replays no verdict, while the
      stripped request still replays its first `Accepted`. A relayed copy that fails a peer's gate 17 or 18 this way is answered `ACCEPTED`
      with no holder counted, while a payload that is not a tagged request still answers
      `MALFORMED_PAYLOAD`. (`SPN-5`, `SPN-8`, `SPN-43`, `SPN-50`, `API-5`, `NCH-27`)
- [ ] **CNF-145** Every refusal `code` the implementation can emit is one of exactly `API-13`'s
      set and every `check` one of exactly `API-14`'s, asserted by enumerating the
      implementation's emitters against the two lists — a string either side does not name is a
      defect in whichever is wrong, never a tolerance. `WRONG_DESCRIPTOR` and
      `escape_class_residual` are never emitted, and
      every `escape:`-prefixed check has its unprefixed twin. This is the API contract a second
      implementation matches, and it graduates to BLOCKING with the other wire items.
      (`API-13`, `API-14`, `POL-13`, `POL-14`)
- [ ] **CNF-146** The claw-back carries none of refresh's guards and all of a spend's: a
      claw-back is accepted while a hot spend is pending on the node and, once resident, defeats
      it (`SPN-33`); one over a coin younger than `refresh_min_interval_secs` is accepted; one
      whose fee exceeds `refresh_max_feerate × vsize` but not `POL-12`'s cap is accepted, and one
      over the cap is `FEE_EXCEEDS_CAP`; one with 25 inputs is accepted; one with any
      `nSequence` other than `0xfffffffd`, a non-zero `nLockTime`, or a vault-derived output is
      `transaction_class`; a foreign output receives `POL-10`'s refusal and one with hot outputs
      over the cap `HOT_BUDGET_EXCEEDED`, both before classification; one over a resident
      vault-authorized refresh's output is `Accepted` at ingress and assembled once `WTC-24`
      admits the parent, while one over an unconfirmed external deposit is refused at fire
      time; submit a claw-back composed over the named change in `CNF-122` to nodes
      that have or lack the local acceptance of the parent. With the leaf live, apply the
      same ingress checks, and permit assembly only where `WTC-24` admits that parent.
      Submit it also to a node whose mempool does not yet hold the parent, so that the leaf
      reads absent there: with every other check passing it is `Accepted` at ingress, and a
      node that refuses it `UNKNOWN_INPUT` fails.
      Exercise parent eviction and refusal to replace a resident Hot spend under `WTC-25`;
      a refresh arriving during a claw-back's preflight is `REFRESH_SUBORDINATED`; a
      claw-back whose sibling hot spend it defeated is never finalized at that spend's fire time, including
      after the claw-back is evicted; a higher-fee claw-back over the same
      ordered outpoints as a resident one is accepted, assembled as a replacement (`WTC-25`) and
      enters the mempool, and one over a different outpoint set that overlaps the resident is
      `UNKNOWN_INPUT`; a `spend` variant carrying the same PSBT is `transaction_class`; the
      response is `Accepted` with `remaining_secs = 0`, the txid is in the vault-authorized set,
      the request is relayed, and `/pending` never lists it. Mine a claw-back this node
      registered while the node still holds it in its registry (`SPN-41`), then submit to that
      node directly, each under a commitment it has not seen, a higher-fee claw-back over
      exactly the mined one's ordered outpoints and one over a different outpoint set that
      overlaps them: with every other check passing each is `Accepted` at ingress, its txid
      enters the vault-authorized set, and neither is assembled nor submitted to the backend
      while that block stays in the active chain (`WTC-24`); a node that refuses either
      `UNKNOWN_INPUT`, or submits either, fails. A claw-back one of whose inputs a transaction
      this node never accepted spends in its mempool is `UNKNOWN_INPUT` /
      `replacement_inputs`. Use a distinct commitment for an exact matching alias of a retired family. The claw-back must journal before egress,
      restore the family's counting and preserve its mask. Exercise a mixed-authority pair that
      confirms on one branch, and paired armed/idle histories with differing exposure or
      retirement bits. For the added history work use `DUR-36`'s "equal public request and
      admission inputs, applicable role and registry results, backend inputs, external
      faults, and Lockdown gate results." It specifies "The entering Lockdown latches MUST be
      equal at the compared gate, or the applicable gate verdicts along the compared path
      MUST be equal." Exercise history capacity exhaustion and compare the history work's
      write sizes, addresses, visit order, allocations and verdicts, including after the
      SILENCE horizon when those premises hold. Exercise the registry and after-window
      outcomes under `SPN-41` and `SPN-51` on their own applicable inputs. (`CHN-35`, `SPN-25`, `SPN-50`,
      `SPN-51`, `API-13`, `API-24`, `WTC-2`, `WTC-24`, `WTC-25`)

      With earlier user-signed Escape, Clawback and Refresh material, exercise an exact retry
      under a fresh nonce where the eligible key is still retained. Then use a fresh nonce
      with a still-valid changed expiry or admissible padding. Verify the exact retry reuses
      its charge and the miss commits its charge at principal signature verification without
      a PIN, including a case that fails a later class check. A same-bytes fresh-nonce retry
      of an uncached later refusal undergoes fresh evaluation if the earlier gates still pass.
      At capacity,
      observe each role's `HISTORY_CAPACITY` gate and verify earlier exact replay and authorized
      rows remain subject to their own gates. Force fresh quorum shortage with nodes still online
      and verify the operator procedure follows `OPS-22`'s “plan for Recovery under `OPS-26` for
      coins no permitted Normal-path spend can still move”. (`SEC-21`, `STO-7`, `OPS-15`, `OPS-30`)

## Manifest, configuration, ceremony

- [ ] **CNF-76** Changing any one preimage field — including the network byte, `policy_version`,
      the ladder ceiling, either fire-time selector, and the allowlist's exclusion of the escape
      descriptor, and both refresh bounds — changes `manifest_hash`, and a node whose recomputed
      hash differs from `expected_manifest_hash` fails to start. A manifest at any earlier schema
      revision MUST NOT be loadable: `MAN-3` makes that a version error before any other schema
      check, and states that no vault was ever sealed below revision 4, so an implementation
      refuses 1-3 rather than carrying encoders for them. (`MAN-2`, `MAN-3`, `MAN-11`)
- [ ] **CNF-77** An endorsement that does not verify is refused at finalize and, if smuggled
      past it, at every node's startup; the wire carries none. (`MAN-6`, `NCH-5`)
- [ ] **CNF-78** The ceremony accepts a valid independent 2-of-3 escape bundle supplied through
      the bundle path and a valid independent single-sig escape. It accepts both single-sig
      representations in `MAN-26`, whose compatibility rule is "Assembly MUST normalize it to the
      one-entry array before checking independence". Also accept an otherwise valid independent
      bundle with the schematic policy `wsh(or_i(pk(A),and_v(v:pk(B),pk(C))))`, substituting valid
      ranged extended public keys with origins for A, B and C and supplying the matching
      inventory. These letters are policy placeholders, not executable key strings. The case
      permits A alone or B and C together, with no single threshold over those keys. Its
      acceptance exercises `MAN-26`: "Subject to these bundle preconditions and all other ceremony
      validation requirements, including `MAN-27`, `POL-8` and all of `MAN-28`, the ceremony MUST
      accept any escape descriptor in the public grammar; it MUST NOT require a single numeric
      threshold, classify the spending policy, or add a policy-eligibility test".
      Require evidence for every cosigner under
      `MAN-28`: "every compared key and its role, the scanned range and branches, the per-cosigner
      verdict and the overall verdict, and the residual limits of the check".
      Each negative case starts from an otherwise valid independent multisig bundle, changes
      only the condition under test, and places the offending cosigner beyond the first array
      entry and first distinct descriptor key expression. Refuse a later cosigner sharing a
      master fingerprint with an earlier one; a later cosigner's derived key equal to a node key;
      and a later cosigner sharing a hot-wallet fingerprint. Retain cases for equality with the
      user, recovery and coordinator auth keys, for available ancestor-key overlap, and for
      derived or ancestor overlap with the hot wallet. Exercise overlap at the inclusive upper
      bound and on a non-first multipath branch. Update matching bundle metadata when changing
      a descriptor so that these cases fail independence, not inventory validation.
      Refuse a mixed descriptor whose first key is ranged with origin and a later key is definite
      or origin-less; also refuse wholly definite and key-less descriptors, and equal escape/hot
      descriptors. These whole-descriptor cases use otherwise suitable inputs wherever the
      targeted defect permits them. A shared-seed case MUST exhibit a detectable key equality or
      fingerprint match, not demand detection of unrelated paths. The report carries `MAN-28`'s
      limit: "The evidence MUST NOT claim seed independence or physical device separation".
      (`DOM-11`, `MAN-26`, `MAN-27`, `MAN-28`)
- [ ] **CNF-79** The ceremony refuses a federation shape other than `t ≥ 2, n = 2t − 1, n ≤ 15`
      — 9-of-17 and 1-of-1 by name — a ranged vault key, a zero-port endpoint or one outside the
      stage's transport form, two nodes on one port, and an escape bundle of the wrong role or
      without a descriptor. Refuse a cosigner inventory with missing, extra, repeated or
      mismatched entries, including a later entry's fingerprint inconsistent with its origin;
      a scalar fingerprint on a multisig descriptor; and a bundle carrying both fingerprint
      forms. Each case is otherwise valid. (`CHN-2`, `MAN-4`, `MAN-26`, `MAN-27`)
- [ ] **CNF-80** A zero ladder ceiling seals; a non-zero ceiling seals only inside `MAN-13`'s
      three bounds and only for a vault whose operator program composes rungs (`OPR-40`); a
      ceiling above the fee cap, above the coverage headroom, or above one fifth of it is
      refused with its own reason at assemble and again at finalize. (`MAN-13`, `MAN-31`)
- [ ] **CNF-81** Only `bitcoin`, `signet` and `regtest` are accepted as the network, with every
      alias, testnet and custom signet refused naming the allowed set; the code bytes are `1`,
      `2`, `3`. (`MAN-14`, `WIR-27`)
- [ ] **CNF-82** `finalize` interrupted before any artifact leaves a directory with no sealed set,
      interrupted after leaves one complete set, refuses an existing `sealed/` even when
      byte-identical, and two overlapping runs cannot publish each other's remnant. (`MAN-32`)
      *(reference: the staging fail-point seam)*
- [ ] **CNF-83** Every secret artifact is owner-only from its first byte and a looser existing
      file is never written in place; `independence.txt` is the only file read back from disk.
      (`MAN-33`, `MAN-34`)
- [ ] **CNF-84** The preimage is read with echo suppressed on a terminal, must be exactly 16 hex
      characters, is never re-prompted, and a derived key absent from the descriptor is a fatal
      startup error naming the cause. (`MAN-16`, `MAN-18`)
- [ ] **CNF-85** PIN digest validation refuses each case of `MAN-21`, including equal salts, and
      the Carrier KDF uses the maximum parameters of both slots with a fresh per-boot salt.
      (`MAN-21`, `MAN-22`)
- [ ] **CNF-86** Every load-time inequality of `MAN-9` is refused at its boundary and accepted one
      unit inside it, including the channel-gated ones only when `[channel]` is present.
      (`MAN-9`)
- [ ] **CNF-137** `policy_version` is manifest-sealed: the ceremony writes one value into every
      `node-<id>.toml`, and a node whose configured value differs from the federation's recomputes
      a different `manifest_hash` and refuses to start, before binding a socket. Demonstrate the
      reason it exists separately, and note that the obvious test does not reach it: once
      `policy_version` is sealed, two nodes differing in it also differ in `manifest_hash`, so a
      relay between them is rejected `WRONG_MANIFEST` at the envelope (`NCH-18`) long before any
      candidate lookup. To exercise the underlying failure, hold the channel's manifest identity
      constant and perturb only the value each node bakes into the commitment: the two then
      compute different `commitment_id`s for identical transaction bytes, both answer `Accepted`,
      and each one's partials draw `UNKNOWN_CANDIDATE` until the sender's message deadline lapses,
      so quorum forms only inside a group that shares a value and reaches `t`. Arming and Lockdown
      at `T` still work throughout, because a relay is matched to its Carrier by coordinator nonce
      (`NCH-32`). (`MAN-2`, `MAN-11`, `MAN-27`, `CHN-24`, `API-15`, `NCH-24`)
- [ ] **CNF-138** Both refresh bounds are manifest-sealed: a node whose `refresh_min_interval_secs`
      or `refresh_max_feerate` differs from the federation's refuses to start, and
      `refresh_max_feerate = 0` is refused at load rather than silently stranding the vault.
      Neither `REFRESH_FEE_EXCEEDS_CAP` nor `REFRESH_TOO_SOON` propagates — both are read from
      state every honest node shares — and `REFRESH_SUBORDINATED` still does, because the pending
      log and the in-flight marker are the per-node inputs the refresh path has left. The ceremony writes one value for
      each bound into every node config rather than defaulting it. (`MAN-2`, `MAN-7`, `MAN-9`,
      `MAN-27`, `SPN-43`, `SPN-46`, `SPN-47`)
- [ ] **CNF-139** Refresh age is read from the chain and from nothing else, and a node holds no
      refresh log. With every node at the same tip: a coin whose creating transaction confirmed
      one second of MTP short of `refresh_min_interval_secs` ago is `REFRESH_TOO_SOON` on every
      node and admissible on every node at equality; an unconfirmed input is refused; and the
      alternation trace `BtcPolicy.RefreshAge.alternation` (`ADR-0019`, `F52`) — one compromised
      signer rotating which honest node co-signs —
      stops at its second link on every honest node, because the first link's output is younger
      than the interval on the chain they all read. A refresh signed but never confirmed leaves no
      chain trace, so its higher-fee replacement over the same inputs is accepted, assembled over
      the resident as a replacement (`WTC-25`), and enters the mempool by BIP125 (`CHN-18`): that
      is the bump path end to end, and an implementation that keeps a private acceptance record
      and refuses it, or reads the resident's inputs as spent and cannot assemble it, has
      reintroduced the defect. The replacement's inputs read ABSENT from a mempool-inclusive
      prevout fetch while the resident is in the mempool; the age is nonetheless read from the
      creating transaction's confirming block by txid and the replacement is admitted — an
      implementation that reads age off the prevout fetch's confirmed flag refuses it
      `REFRESH_TOO_SOON` and has made the verdict depend on its own mempool. Any transaction
      with more vault-derived outputs than inputs is refused as having no class (`CHN-30`), and a
      refresh with more than 24 inputs is refused (`SPN-44`). (`SPN-46`, `SPN-47`, `WTC-1`, `ADR-0019`, `F52`)

## Chain and watchtower

- [ ] **CNF-87** A backend on the wrong chain, on a custom signet, on signet with no challenge, or
      reporting a challenge on a non-signet chain is refused at startup before any other check;
      initial block download, a missing or unsynced transaction index, and an incremental relay
      fee above 1 000 sat/kvB are refused after it. (`WTC-3`)
- [ ] **CNF-88** A Recovery-path spend is classified from the empty branch selector in the
      witness and takes precedence even when its txid is authorized; a vault spend the node
      REFUSED alerts as unrecognised; a spend the node accepted does not. (`WTC-17`–`WTC-19`)
- [ ] **CNF-89** A spend re-landing at or below the cursor after a reorg is still classified; the
      cursor rewinds to the fork point; a reorg deeper than 100 re-scans from genesis; each of
      the three chain proofs discards the pass on failure; a block arriving on top during a scan
      keeps the pass while a replaced block at the captured tip height discards it; and a panic
      anywhere in a pass resets the cursor to genesis. (`WTC-12`–`WTC-14`, `DEF-6`)
      *(reference: `reorg-watchtower-cursor`)*
- [ ] **CNF-90** A package is the candidate alone, its unconfirmed ancestors are resident and
      authorized, more than 24 ancestors is refused, a replacement spends exactly the resident
      rung's outpoints, and only `txn-already-in-mempool` is tolerated. (`WTC-23`–`WTC-26`)
- [ ] **CNF-91** The wallet birthday covers every output a reorg that leaves the settled block
      active can make live; the settled block is re-proved before the descriptors and again
      before the marker are imported; a repair never starts later than the wallet already
      covers; a wallet read is discarded unless the tip captured before it is still the tip after
      the reconciliation; a delta walk covers every height above the cache's anchor through the
      lesser of the tip captured when the walk starts and 32 blocks above that anchor, so that a
      block arriving during a discarded wallet read is walked, and a walk that covers less — a
      walk of no block below that tip included — is discarded for the cold scan; a refresh that
      finds the repair latch set and no cold scan published since it set cold-scans and starts an
      attempt, whatever cache it holds,
      and while the latch is set no wallet read replaces the cache; a refresh that finds an
      attempt in progress starts no second one; an attempt whose cold scan or wallet call fails
      or times out, before the re-import or during it, ends and leaves any latch set, and the
      next attempt starts only from a cold scan the cache itself needs, so a build or repair that
      keeps failing costs no scan of its own; a wallet holding no completion marker is not
      latched; and the fire path never scans the UTXO set. (`WTC-5`–`WTC-9`, `DEF-21`)
- [ ] **CNF-92** The vault-unspent snapshot is discarded if the tip or the mempool sequence
      moved, retried once, then fails closed. Change authorization order and eligibility for
      the retry, including a new txid first, and assert that both looks stay within the original
      capped enumeration and shared call allowance, counting failed confirmation and scan calls.
      (`WTC-10`)
- [ ] **CNF-93** Against a live backend: exercise the whole-inventory refusal for a scanned
      mempool-spent coin outside the Spend, named claw-back and replacement cases of
      `OPR-39`, `OPR-68` and `OPR-69`, and leave an immature coinbase out
      of confirmed composition instead of refusing (`OPR-33`):
      with one coinbase paying the vault script at 1, 99, 100 and 101 confirmations, and across a
      reorg that takes it from 100 back below 100, the coinbase is validated, then left out of a
      spend, its Escape and `clawback --all` below 100 and spent like any coin from 100; below
      100 a spend passes or refuses on `OPR-38`'s second coverage check, refusing with the height at which every
      counted coin has 100 confirmations, a claw-back naming the coinbase refuses, one naming
      only other coins succeeds, and refresh neither selects it nor refuses; over a scan holding
      only that coinbase, below 100 a spend and `clawback --all` refuse and refresh is the no-op,
      exit `0` with no authorization and the coin counted as held back; it
      prices both shapes at their preflighted vsizes, and leaves the backend's UTXO set and
      mempool unchanged. Exercise `OPR-32`'s "closed, read-only set of exactly ten calls"
      using its method inventory. For spend and claw-back, exercise `OPR-33`'s "no
      composer omits a scanned coin from that validation"; preserve the named-set
      and replacement cases; Spend selection is in `CNF-157`. For refresh, exercise its "The entire stable confirmed inventory
      MUST be validated before any refresh filtering"; eligibility scenarios live in `CNF-151`.
      Exercise `OPR-33`'s "rejects duplicates, off-script records and an empty set", "runs the
      zero-amount two-shape preflight", and "every closing value and script equals its opening
      read". Named claw-back preflights its single sweep shape. `clawback --all` measures
      `OPR-35`'s vsize bound on its one sweep over `U` once the accepted pass has fixed `U`,
      never one shape over the scan; its boundary case is in `CNF-122`. Refresh measures `OPR-35`'s
      vsize bound per batch, never one shape over the whole scan; its large-inventory case is in
      `CNF-151`. Named confirmed claw-back matches only its named set at opening and closing.
      Shared evidence, retry and initial-block-download cases live in `CNF-151`.
      On the confirmed path a correct header must not bypass a missing mempool-inclusive candidate, an opening-value
      mismatch or a closing-value change; `OPR-34` requires "refuse the WHOLE inventory".
      For `OPR-39`, spend a 1,000,000-sat root whose resident authorized Hot parent pays an
      external destination and leaves a 900,000-sat vault leaf. Exercise the same shape with
      a Normal witness and a zero-block relative sequence. Include a verified 1,000-sat
      immature coinbase and count it under `OPR-38` without spending it. Assert that one
      targeted mempool-only lookup returns the complete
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
      confirmed, all-coins claw-back, named confirmed claw-back, replacement and Refresh paths
      do not call the lookup. Exercise the only other permitted caller in `CNF-122`.

      Mine the verified parent between the spender lookup and leaf read. The positive leaf
      now has one confirmation and a different tip. Assert that the composer discards the
      whole bracket without a closing or diagnostic read and starts a complete fresh
      confirmed bracket. Verify that the confirmed inputs, full previous transactions and
      values all come from that new bracket, including a second mature coin that confirmed
      in the new block. Use only the newly checked confirmed inventory. Exercise the same
      retry with a different-tip leaf that is still unconfirmed. Then interleave an observed
      chain-read tip change with positive leaf tip changes. Exhaust the shared budget on
      the third bracket with a leaf mismatch, report `unconfirmed vault view changed` and
      exit `1` before signature, PIN or ingress. There is no fourth scan. For a null leaf, or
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
      `OPR-65`, `OPR-68`)
      *(reference: the `core-view` CI leg)*
- [ ] **CNF-157** Against a live backend at 2-of-3 with a 95% coverage seal and an Escape rate
      equal to the fee rate, exercise bounded selection: forty confirmed 100,000-sat coins at
      1 sat/vB select all forty; one 100,000,000-sat coin and 100 deposits of 330 sat at
      232 sat/vB select the large coin alone, and the 33,000 sat left out still count in the
      floor; one 10,000,000-sat coin and 699 deposits of 546 sat at 1 sat/vB, whose all-input
      set exceeds 100 000 vB, select 598 inputs when the wire projection passes. Assert the
      required pending change is in every candidate, the base pair, every rung and the
      signer's group, and that equal-delivery candidates break ties by input count and then
      canonical outpoint list. With 700 coins of 100,000 sat, refuse with `no covering set
      exists`; with a payment above the whole inventory, `the payment cannot be funded`; with
      1,025 scanned rows, the budget refusal naming the row limit before any per-coin read.
      Charge every budget before its call or allocation and refuse before the preview, the
      user key, the PIN and ingress, naming no outpoint. Exercise a fresh bracket after tip
      movement that selects different inputs and previews only the final bracket. Check each
      Spend-notice condition, including item 17 for a left-out former change below 10
      confirmations, item 19 and the wallet-floor counts-once sentence on a Spend that requires
      pending change (the sentence alone when nothing is left out and no immature value is
      present), and the absent items; the notice sits in the checked preview flush and
      outside the byte-for-byte comparison. (`OPR-35`, `OPR-38`, `OPR-39`, `OPR-43`, `OPR-46`,
      `OPR-83`, `OPR-84`, `OPR-85`)
- [ ] **CNF-154** With one coinbase output paying the vault script at 1, 99, 100 and 101
      confirmations, and across a reorg that takes it from 100 back below 100, the wallet path,
      the delta walk and the cold scan each serve the same vault-unspent cache, holding that
      coinbase whenever it is confirmed, and the same `DUR-24` verdict on one Escape. The wallet
      listing is exercised whole, its since-block reconciliation included. (`WTC-3`, `WTC-5`,
      `WTC-6`, `WTC-12`, `DUR-22`)

## State and secrets

- [ ] **CNF-94** A node on a non-volatile filesystem refuses to start without the override, a
      second process on the same config inode fails the generation claim, and a non-empty
      Lockdown attribute is adopted as locked at load. (`STO-3`, `STO-4`)
- [ ] **CNF-95** Secret buffers are zeroized on drop, redacted from every debug rendering, and
      never reallocate after a secret is written into them, asserted in a debug build; no PIN
      appears in any log, alert, replay entry or trace. (`STO-11`, `STO-12`)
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
- [ ] **CNF-109** Ancestry validation of a candidate with `K` unconfirmed parents issues exactly
      one mempool membership read, asserted by call count and not by timing. (`WTC-24`)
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
      containing the value, recorded in `ceremony-state.json` while the manifest carries only
      the value as `MAN-5`'s convenience field; the ceremony
      displays the duration and earliest maturity in human units; the timelock and the ladder
      ceiling are one prompt. (`OPR-78`, `OPR-79`)
- [ ] **CNF-115** The ceremony writes `refresh_min_interval_secs`, `refresh_max_feerate` and
      `[pin_attempt_budget]` identically into every node config; it refuses a group- or
      other-writable parent directory, and proceeds on a mode-less filesystem only under the
      recorded flag. (`MAN-35`, `MAN-40`)
- [ ] **CNF-147** The implementation's trace adapter emits only entries of `BtcPolicy.Trace`'s
      alphabet at its published version; it replays the synthetic trace `ADR-0023` publishes
      through the formal layer pinned as its lake dependency and reproduces the decided verdict,
      the final world and each step's effects; it refuses each malformed shape the negative
      exhibits name: a wrong version byte, an entry tag no constructor carries, a truncated
      entry, bytes after the last entry, and an effect on any step but the one that emitted it;
      and, because the alphabet carries a spend's witness as the class `CHN-9`'s selector yields
      and never as bytes, the adapter's own reading of that selector from a real witness is
      demonstrated by a test over the Normal, Recovery, other and short-stack shapes, since the
      replay cannot check it. (`ADR-0023`, `CHN-9`, `OVR-17`)

## The operator program

- [ ] **CNF-116** Exit status is `0`, `1` or `2` exactly as `OPR-4` assigns; no secret byte
      appears in `argv`, the environment, a log or an artifact; `--help` performs no file or
      network access; a non-UTF-8 name and a malformed socket exit `2`; the PIN reader refuses
      cap+1 without authenticating the prefix and restores the terminal on every exit path; a
      peer's `check` and `detail` and a backend-chosen txid never appear in output, and a
      `PSBT_INCONSISTENT` explanation never says "recompose"; no production path from a spend,
      escape or refresh command can reach a broadcast call, and no HTTP response is reported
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
- [ ] **CNF-118** The signer never returns a partially signed group: the `(Hot, Escape)` pair
      signs, a self-paired pair and an `(Escape, Escape)` pair refuse before any signature, a
      Clawback arm's single member must classify escape-class and carries `0xfffffffd` on every
      input, and the Escape base and every rung satisfy `CHN-15`'s "every input's `nSequence`
      to `0xfffffffd`" with an empty or nonempty ladder; a sequence fault refuses the whole
      group before signing. A rung one satoshi over the sealed
      ceiling refuses while the base is exempt, an equal-fee rung is named as such, a caller's
      `wallet_id` hint does not prevent a cross-vault refusal, the seam receives no PIN, and an
      input not the vault's is a refusal, not a skip. (`OPR-20`, `OPR-21`, `OPR-22`, `OPR-23`,
      `OPR-24`, `OPR-25`, `OPR-27`, `OPR-28`, `OPR-30`)
- [ ] **CNF-119** The display renders without a key file open, no output line contains the
      word "transaction", `outflow` excludes vault change, the recorded execution order holds
      with composition refusal before the user key, `SPEND` is accepted only exactly and end of
      input is not acceptance, and a substitution between preview and authorization aborts
      before the PIN through the display-and-txids binding; when the ceiling admits rungs the
      rung count, fees and top-rung share are shown before signing. (`OPR-29`, `OPR-40`,
      `OPR-42`, `OPR-43`, `OPR-44`, `OPR-45`)
- [ ] **CNF-120** Every endpoint receives byte-identical bytes under `min(now + 60 s,
      aggregate)`; `400` and `413` advance the delivery state and continue; `NONCE_REPLAYED`
      stops only after a possible delivery; a mismatched `accepted` continues; `NotSent` occurs
      only when connect fails; the wire PSBTs carry no `non_witness_utxo` and an oversize
      request is refused locally before ingress; the clocks are sampled once and the expected
      commitment id is computed locally; a response crossing the cap is an ambiguous failure
      that keeps a valid status. For every refresh batch, the signer receives each input's full
      previous transaction, the wire PSBT carries none, the expected commitment id is computed
      over the stripped wire PSBT, and a batch whose worst-case shell or actual request is
      oversize is refused locally before its first request byte. (`OPR-46`, `OPR-47`, `OPR-48`,
      `OPR-49`, `OPR-50`, `OPR-65`)
- [ ] **CNF-121** The pre-ingress warning is written and flushed before the first request byte;
      all endpoints `NotSent` yields the definite-no-delivery report and no watch; a
      pre-deadline null continues; exactly one final poll runs at the deadline; a report-sink
      failure after possible delivery latches exit `1` without skipping the final poll; a
      claw-back carries no ladder. (`OPR-41`, `OPR-51`)
- [ ] **CNF-122** `clawback` refuses an empty selection, a duplicate, an unknown, spent or
      off-vault outpoint, and an unstable scan, before signing and the network; it accepts a
      one-coin vault and a selection covering every coin; the transaction's inputs are exactly
      the named set, it pays one output to the escape descriptor, no vault change, every
      `nSequence` at `0xfffffffd`; it reads no PIN and opens no credential before the user key
      is dropped; it is watched on its output 0 and reaches exit `0` when it appears; run again
      with `--replace` while the first is resident and its inputs are confirmed and mature.
      Verify the recorded input order, fresh scan, opening and closing nulls and
      full previous transactions at the signer. A higher fee that passes the existing node and
      backend checks replaces the first sweep. With `--outpoint` and
      `--all` together it exits `2`; help text states that the sweep is pin-less, the bump path
      and the coercion ordering; `rotate` orders its steps by trigger.
      (`OPR-66`, `OPR-67`, `OPR-68`, `OPR-69`, `OPR-76`)

      At 2-of-3 with a 34-byte escape output script (a 44-byte output section, where 620 inputs
      fit within 100 000 vB and 621 do not: `BtcPolicy.Exhibits.Feasibility.vsize_capacity`), run
      `clawback --all` over 620 mature confirmed coins and one verified immature coinbase paying
      the vault script, with values at which the dust, fee and `POL-12` checks pass. Assert
      that every scanned coin's evidence is checked, that the sweep's
      inputs are exactly the 620, that it reports one coin left out and that no size refusal
      occurs: `OPR-33` says "An immature coinbase refuses no command by being present". This
      run asserts composition, not broadcast: a node at `NCH-15`'s default quota releases
      nothing of a 620-input sweep (`OPR-35`, `SPN-38`). Repeat
      with 621 mature confirmed coins beside the same coinbase: every scanned coin's evidence is
      still checked, then the request refuses on `OPR-35`'s vsize bound before signing and the
      network, exit `1`. In that run, a failed evidence read or a mempool-spent coin is reported
      as that refusal, not as a size refusal. (`OPR-33`, `OPR-34`, `OPR-35`, `OPR-68`, `OPR-82`,
      `SPN-38`)

      With a resident authorized parent spending a 1,000,000-sat root to a 900,000-sat
      change leaf, `--all` and a request naming the root refuse. Add a distinct confirmed
      500,000-sat coin. Naming only that coin passes with a named-only notice alongside
      the preview before approval, and no mempool-inclusive read for the root or spender
      lookup. Compare the canonical preview with the bound signer display under `OPR-45`.
      A notice sink failure opens no signing key. Naming both confirmed coins
      refuses. Require independent chain evidence for both coins even in the passing case.
      Separately, add enough unnamed coins that a sweep over the whole scan would exceed
      the vsize cap, with all other evidence and bounds passing. Preflight only the named
      sweep and assert the independent chain evidence is still checked for all scanned coins.
      Test a named null at opening and at closing, and named reads with wrong amount,
      script, maturity or shape. Refuse the whole request before signing and dispatch,
      with reconciliation guidance and without retrying a terminal failure.

      With only the root mature, name the 900,000-sat leaf. Read the spent root once
      at opening, the targeted spender once and the exact unspent leaf positively at the
      same tip, then read the closing tip. Verify full parent evidence reaches the signer
      and the sweep prices its own maximum finalized vsize only, at an explicit rate
      and separately at the fee snapshot. Assert the separate named-only notice in this
      mode as well. Add a verified 200,000-sat immature coinbase and verify its required
      opening and closing reads, while the same named sweep still passes with the leaf
      as its only input. Add a mature 546-sat coin read live and, separately, a second root
      spent by the same parent; the same named sweep passes with the leaf as its only input,
      and its notice carries the pending-change lines of `OPR-85`. Check dust, size and
      fee-cap refusal. Test a mixed request, a wrong named outpoint, no spender,
      invalid parent proof, null leaf, same-tip wrong value or script, and positive leaf
      evidence at a different tip. Assert terminal refusal where specified and a wholly
      fresh bracket for tip movement, including acceptance when it proves the exact named
      coin has since confirmed.

      Make the first claw-back over the unconfirmed 900,000-sat leaf resident at a
      2,150-sat fee. Reopen the program and attempt `--replace` from its authorization record.
      The scan before parent confirmation must refuse the bump before any target read or signing,
      even if a scripted target read would report a positive reply at a later tip. Confirm the
      parent while the sweep stays resident and add an unrelated mature 546-sat deposit.
      Require a fresh scan and independently ground both coins. Read mempool liveness only
      for the recorded leaf and observe null twice. Send a 10,750-sat bump with the full
      verified parent at authorization and no parent on the wire. Assert no targeted lookup.
      Exercise a replacement over multiple recorded confirmed coins and compare input order.
      Refuse a missing, ambiguous, malformed or older record with no ordered input list.
      Refuse an absent explicit rate, an unchanged absolute fee and a fee above the cap.
      Compare the same two local nulls when a different resident hides the input and the
      backend refuses the bump. No local spender identity follows from those reads.
      Make the first sweep resident at the program's backend and at no node, with its
      recorded inputs confirmed, mature and unspent in every node's view. After the two
      local nulls, each node evaluates the bump as a fresh claw-back and answers
      `accepted`; a node that refuses it `UNKNOWN_INPUT` fails.
      (`API-24`, `CHN-22`, `OPR-32`, `OPR-35`, `OPR-39`, `OPR-68`, `OPR-69`, `OPR-82`, `POL-12`,
      `SPN-50`, `WTC-25`)

      Exercise refresh batch outcomes under `OPR-65`: "Batch k+1 MUST be sent only after batch
      k's watch observed it" and "The first unobserved batch MUST stop the run and leave all
      later batches unsent". Use a valid inventory composing three batches. Observe all batches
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
      view after node polling stops, then claw them back once they meet the existing composer
      contract; `OPR-66` requires "Retirement MUST preserve the locally held artifacts and
      signing access" and "Discovery MUST use the program's own chain view". Inspect that
      rotation imposed no Lockdown. Check the documented deletion limit, `OPR-66`'s "not backups
      or notifications already delivered", with those external copies left outside the cleanup
      assertion. Check that no forensic-erasure or restored-SILENCE claim is made. Repeat with
      an ordinary rotation and a live vault to demonstrate that their polling and retention
      duties continue (`OPR-66`: "Routine rotations and live-vault monitoring retain their
      ordinary polling and retention duties").
- [ ] **CNF-123** `status` reports an unreachable node rather than dropping it and does not
      hang; `pending` shows per-node divergence; both diff against the authorization record,
      which every authorizing command writes before its first request byte; help states that a
      pending id is insufficient to identify coins. Verify that Spend and claw-back write
      the versioned list in the exact approved input order, with 36 raw bytes per input
      plus framing. Refresh does not add the field. Restart and use the local list to
      distinguish two equal-value outputs without exposing the field in diagnostics.
      Verify the field carries only the outpoints and an inconclusive watch stays inconclusive.
      The watch makes no second read and does not authorize a reissue from the record.
      (`OPR-45`, `OPR-51`, `OPR-52`, `OPR-53`, `OPR-54`, `OPR-55`)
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
      persistence neither re-processes nor skips an event, queue overflow during consumer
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
      at composition before maturity with a clear message, broadcasts itself without touching
      a node, and completes with three holders on three machines exchanging the PSBT file; a
      vault sealed before the live commands existed is documented as exiting through Recovery.
      (`OPR-72`, `OPR-73`, `OPR-74`, `OPR-75`, `OPR-77`)

      Demonstrate maturity reporting and recovery using `OPR-62`'s "from the descriptor backup
      (`OPS-23`) and a chain view alone" and `OPR-74`'s "no manifest at all", including with the coordinator
      absent. Trace `OPR-82` independently of composer prerequisites: "This contract makes no
      mempool-inclusive `gettxout` call and requires no composer empty-set refusal or Escape
      preflight." Population and empty-balance cases are in `CNF-124` and `CNF-125`.
      A premature recovery still fails before broadcast,
      per `OPR-72`: "A premature attempt MUST fail at composition with a clear message".
      Exercise `balance`, maturity reporting and `recover` without a manifest using only the
      emitted `descriptor-backup.json` and a chain view, with recovery keys for signing.
      Exercise both `assemble`'s output and the backup regenerated by `finalize`
      (`MAN-29`, `MAN-33`), with no other ceremony artifact or separate network input. Take
      both the descriptor and network from that file (`OPS-23`, `OPR-74`). For each accepted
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
      For named confirmed claw-back inject bad chain evidence for an unnamed coin while
      every named read passes. Refuse before signing. For a named leaf, interleave chain
      tip changes with positive moved-tip leaf reads and exhaust the shared third bracket.
      A null at the named leaf never triggers a fourth scan or a diagnostic tip read.
      For `--replace`, inject bad block-qualified evidence for an unrecorded scanned coin
      after an opening null. Script a moved-tip positive reply if the program tries to close
      the target. Refuse after the bad evidence without making the closing read. Assert the
      same order when the independent evidence makes a recorded coin immature. At opening and closing,
      a well-formed positive target read at a different tip discards the bracket. Interleave
      that trigger with chain-read movement and exhaust the same three-bracket allowance.
      Assert no diagnostic or closing read after the refusal or invalidation and no reuse
      of the discarded evidence. A same-tip positive or malformed reply is terminal before
      signing. Nulls pass only the target-read check and supply no retry evidence.
      (`OPR-68`, `OPR-69`)

      Check `OPR-82`'s "At `h = 0`, use the confirming genesis block itself" without a negative
      predecessor-height lookup. Reorg between the scan, parent/header reads and closing tip
      read; reject a mismatched scan anchor or mixed view under `OPR-82`'s "the chain info's
      tip, the scan's anchor, the captured before-tip, every other tip read and the closing tip
      MUST agree". For composition and independent balance, maturity and recovery callers
      separately, exercise a coherent fresh bracket after observed movement and movement
      exhausting `OPR-82`'s "at most three brackets per invocation, with no sleep, backoff or
      scheduler". Assert the actual bracket count and no delay or scheduling. An erroneous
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
      failures do not authorize dropping dust. Add a young coin while keeping the eligible set
      unchanged: the same batches proceed and the held-back report gives exactly one, with no
      outpoint or other chain identifier (`OPR-65`: "Coins held back for age or margin MUST be
      reported only by count").

      At 2-of-3, supply 621 eligible coins, one more than an all-input shape with one output can
      hold within 100 000 vB (`BtcPolicy.Exhibits.Feasibility.vsize_capacity`). Assert that
      every scanned coin is validated, that no size refusal occurs, and that twenty-five batches
      of 24 and one of 21 are composed from one accepted pass in age order: `OPR-35` says "the
      number of scanned or eligible coins is not measured against it".

      The zero-eligible no-op is exercised in `CNF-116`, batch outcomes and stopping in
      `CNF-122`, and fault-list independence in `CNF-150`.
      (`OPR-4`, `OPR-8`, `OPR-33`, `OPR-35`, `OPR-58`, `OPR-62`, `OPR-63`, `OPR-65`, `OPR-72`,
      `OPR-82`, `CHN-18`, `SPN-44`, `SPN-47`)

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
- [ ] **CNF-130** A regtest migration from a five-node vault with one dead node completes; the
      successor check refuses a shorter timelock and a reused key; the audit record reconstructs
      the event unaided; exercise duress and disclosure of a compromised node release as
      separate triggers for `OPS-30`'s "sweeps FIRST and builds the successor after", and an
      ordinary patch without a compromise signal for "verifies the successor FIRST". Check the
      guidance for every rotation against `OPS-30`: "the Operator MUST enroll successor PINs such
      that neither new PIN verifies against either predecessor digest", including a role swap, and
      "neither is enrolled in any other vault, in either role". Verify that enrollment performs no
      predecessor-digest comparison, adds no ceremony refusal for PIN reuse and requires no old PINs
      for rotation; `OPS-30` says "Enrollment tooling does not check this duty" and "the rotation
      does not require the old PINs". Check a rollout stage's two vaults against `OPS-34`: "MUST NOT
      share recovery keys" and "MUST NOT share either PIN, in either role, with each other or with
      any other vault"; `OPS-34` says "enrollment tooling does not check this". Nothing provisioned
      under the waiver, the coordinator host included, is carried into stage 6. (`OPS-30`, `OPS-32`,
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
      under the supplied descriptor". Assess whether a coercer holding the user can reach any
      such set through keys or usable backups within the sweep's window. For a `k`-of-`m`
      wallet, record `k` and `m` and demonstrate restoration of enough distinct keys to reach
      `k`; `SEC-54` limits this formula: "The numeric threshold formulas apply only to a
      `k`-of-`m` escape wallet". Include the single-sig case and a 2-of-3 assignment where
      reaching one key does not reach the threshold; a backup of that key MUST NOT count as
      another key. Also exercise the other-policy case in `CNF-78`, using the Operator's
      identified spending key sets without demanding a numeric threshold or ceremony analysis:
      assess both the one-key and the two-key spending alternatives and record the actual
      restoration drill. Losing the one-key alternative alone need not destroy authority;
      restoring only one key of the two-key alternative does not restore that alternative.
      The check also covers the coordinator-auth-key combination in `OPS-33`, which names
      "the coordinator auth key together with any escape spending key set". Each recovery
      holder is confirmed reachable; the stage's recovery-holder realism is recorded.
      (`DOM-10`, `SEC-54`, `OPS-33`, `OPS-58`, `OPS-60`, `OPS-61`)
- [ ] **CNF-132** The lifecycle drill of `OPS-63` is performed and records what broke, and is
      re-run by someone who did not design it; the lifecycle ADR names one model and every
      losing document it supersedes. (`OPS-62`, `OPS-63`)
- [ ] **CNF-133** The freeze's artifact set names one commit and contains the matrix run, the
      fresh public-chain spend and the commit statement; the Path suite is invocable,
      parameterised by network and vault, and returns pass or fail; no rung is climbed with a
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
`CNF-144`, `CNF-155`, `CNF-156`, `CNF-158`), **silence broken** (`CNF-40`–`CNF-44`,
`CNF-55`, `CNF-63`, `CNF-66`, `CNF-150`, `CNF-152`), **a wrong
transaction agreed** (`CNF-5`–`CNF-12`, `CNF-50`–`CNF-52`, `CNF-59`, `CNF-76`, `CNF-77`,
`CNF-102`–`CNF-106`, `CNF-108`–`CNF-112`, `CNF-136`–`CNF-138`, `CNF-141`, `CNF-142`), **a theft
admitted** (`CNF-13`–`CNF-25`, `CNF-27`–`CNF-30`, `CNF-34`, `CNF-38`, `CNF-58`, `CNF-139`,
`CNF-146`), **a
secret escaped** (`CNF-78`, `CNF-83`–`CNF-85`, `CNF-95`, `CNF-116`, `CNF-117`), **the chain
misread** (`CNF-87`–`CNF-92`, `CNF-151`, `CNF-154`), **the exit lost** (`CNF-96`, `CNF-126`, `CNF-140`, `CNF-149`), **a coin spent
twice or a sweep under-covered by the coordinator** (`CNF-118`–`CNF-122`), the ingress and claim
invariants (`CNF-107`, `CNF-110`, `CNF-111`), and the epistemic pair without which every other
tick is testimony (`CNF-1`, `CNF-3`, `CNF-4`).

**PRE-SCALE** — failures the Operator absorbs at one-vault scale by watching every request and
reading every alert by hand: `CNF-26`, `CNF-31`–`CNF-33`, `CNF-35`, `CNF-36`, `CNF-39`,
`CNF-54`, `CNF-57`, `CNF-60`–`CNF-62`, `CNF-64`, `CNF-65`, `CNF-67`–`CNF-75`, `CNF-79`–`CNF-82`,
`CNF-86`, `CNF-93`, `CNF-94`, `CNF-97`, `CNF-99`, `CNF-100`, `CNF-101`, `CNF-108`, `CNF-109`,
`CNF-112`–`CNF-115`, `CNF-123`–`CNF-125`, `CNF-127`, `CNF-128`, `CNF-130`–`CNF-132`, `CNF-145`,
`CNF-147`, `CNF-148`, `CNF-153`, `CNF-157`.
The trigger is whichever comes first: a second vault; a vault the Operator does not personally
watch; or a second independent implementation, at which point the wire items (`CNF-59`,
`CNF-70`–`CNF-75`, `CNF-145`) and the replay items (`CNF-147`, `CNF-148`) graduate to BLOCKING
because the wire contract and the trace both implementations replay against the formal layer
are then the only things shared.

**DEFERRED** — `CNF-2`, `CNF-98`, `CNF-129`, `CNF-133`–`CNF-135`: real, and gating the sealed
rungs, the lift of the dust caps and the alpha rather than the first sealed vault.

**The blocking count** is derived from the lists above, not written here; a number in prose is
wrong the first time either end moves.
