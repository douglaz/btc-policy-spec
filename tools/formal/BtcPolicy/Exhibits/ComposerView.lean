import BtcPolicy.ComposerView
import BtcPolicy.Exhibits.Fixtures

namespace BtcPolicy.Exhibits.ComposerView
open BtcPolicy.ComposerView

private def root : Coin := ⟨1, 1000000, 8⟩
private def leaf : Coin := ⟨2, 900000, 8⟩
private def smallDeposit : Coin := ⟨3, 546, 8⟩
private def coinbase : Coin := ⟨6, 1000, 8⟩
private def payment : Coin := ⟨9, 98000, 10⟩
private def secondRoot : Coin := ⟨11, 500000, 8⟩
private def parent : Spender := ⟨root.outpoint, 4, 4, [root.outpoint], [payment, leaf], 500, true, true⟩
private def anchor : LeafRead := ⟨leaf, 7, 0⟩
private def view : Observations := ⟨[⟨root, true, true⟩], true, 7, 7, 7, true, some parent, some anchor⟩
private def twoParent : Spender := { parent with inputs := [secondRoot.outpoint, root.outpoint] }
private def twoRoots : Observations :=
  { view with scan := [⟨root, true, true⟩, ⟨secondRoot, true, true⟩], spender := some twoParent }
private def liveDeposit : Observations := { view with scan := view.scan ++ [⟨smallDeposit, true, false⟩] }

@[req "OPR-32"]
theorem tenth_read_is_targeted :
    (methods currentMethods).length = 10 ∧
      (methods currentMethods).getLast? = some .mempoolSpender ∧
      (methods currentMethods).Nodup := by decide

@[req "OPR-32"]
theorem old_inventory_has_nine_reads :
    (methods .confirmedOnly).length = 9 ∧ .mempoolSpender ∉ methods .confirmedOnly := by decide

@[req "OPR-32"]
theorem targeted_read_callers :
    mayReadSpender .spendChange = true ∧ mayReadSpender .namedClawChange = true ∧
    mayReadSpender .other = false := by decide

@[req "OPR-39"]
theorem one_root_one_change : change currentView view = some ⟨leaf, 0, []⟩ := by decide

@[req "OPR-39"]
theorem old_view_refuses_this_change : change .confirmedOnly view = none := by decide

@[req "OPR-39"]
theorem immature_value_is_kept_for_coverage :
    change currentView { view with scan := view.scan ++ [⟨coinbase, false, false⟩] } =
      some ⟨leaf, coinbase.value, []⟩ := by decide

@[req "OPR-39"]
theorem wrong_tip_cannot_witness_change :
    change currentView { view with leaf := some { anchor with tip := 6 } } = none := by decide

@[req "OPR-39"]
theorem extra_mature_coin_is_optional :
    change currentView { view with scan := view.scan ++ [⟨smallDeposit, true, false⟩] } =
      some ⟨leaf, 0, [smallDeposit]⟩ := by decide

@[req "OPR-39"]
theorem several_roots_one_parent :
    change currentView twoRoots = some ⟨leaf, 0, []⟩ := by decide

@[req "OPR-39"]
theorem old_shape_refuses_extra_coin_and_second_root :
    change currentView { view with scan := view.scan ++ [⟨smallDeposit, true, false⟩] } .oneRoot =
      none ∧
    change currentView twoRoots .oneRoot = none := by decide

@[req "OPR-39"]
theorem parent_must_spend_exactly_the_null_roots :
    change currentView { twoRoots with spender := some parent } = none ∧
    change currentView { liveDeposit with spender := some { parent with inputs := [root.outpoint, smallDeposit.outpoint] } } = none ∧
    change currentView { twoRoots with spender := some { parent with echoedRoot := secondRoot.outpoint, inputs := [root.outpoint, secondRoot.outpoint] } } = none ∧
    change currentView { view with scan := [⟨root, true, false⟩] } = none := by decide

@[req "OPR-39"]
theorem unsupported_change_evidence_refuses :
    change currentView { view with completeScan := false } = none ∧
    change currentView { view with spender := none } = none ∧
    change currentView { view with spender := some { parent with echoedRoot := 5 } } = none ∧
    change currentView { view with spender := some { parent with announcedTxid := 5 } } = none ∧
    change currentView { view with spender := some { parent with emptyScriptSig := false } } = none ∧
    change currentView { view with spender := some { parent with normalWitness := false } } = none ∧
    change currentView { view with spender := some { parent with inputs := [root.outpoint, 5] } } = none ∧
    change currentView { view with spender := some { parent with outputs := [payment, leaf, smallDeposit] } } = none ∧
    change currentView { view with spender := some { parent with replyBytes := 16777217 } } = none ∧
    change currentView { view with leaf := none } = none ∧
    change currentView { view with leaf := some { anchor with coin := smallDeposit } } = none ∧
    change currentView { view with leaf := some { anchor with confirmations := 1 } } = none := by decide

private def parentConfirmed : Bracket :=
  .unconfirmed { view with leaf := some { anchor with tip := 8, confirmations := 1 } }

private def mismatchedValue : LeafRead :=
  { anchor with coin := { leaf with value := 900001 } }

private def mismatchedScript : LeafRead :=
  { anchor with coin := { leaf with script := payment.script } }

@[req "OPR-39"]
theorem old_retry_treats_moved_leaf_as_terminal :
    compose .chainOnly [parentConfirmed, .confirmed [leaf, smallDeposit]] =
      .refuse := by decide

@[req "OPR-39"]
theorem retrying_null_can_reach_another_bracket :
    compose .changedLeafOrNull [.unconfirmed { view with leaf := none, closingTip := 8 },
      .confirmed [leaf]] = .accept (.confirmed [leaf]) := by decide

@[req "OPR-39"]
theorem moved_leaf_retries_only_within_shared_bracket_limit :
    compose currentRetry [.unconfirmed { view with leaf := some { anchor with tip := 8 } },
      .unconfirmed view] = .accept (.unconfirmed ⟨leaf, 0, []⟩) ∧
    compose currentRetry [.chainMoved, parentConfirmed, .confirmed [leaf, smallDeposit]] =
      .accept (.confirmed [leaf, smallDeposit]) ∧
    compose currentRetry [.chainMoved, parentConfirmed, parentConfirmed, .confirmed [leaf]] =
      .exhausted := by decide

@[req "OPR-39"]
theorem terminal_leaf_does_not_try_another_bracket :
    compose currentRetry [.unconfirmed { view with leaf := none, closingTip := 8 },
      .confirmed [leaf]] = .refuse ∧
    compose currentRetry [.unconfirmed { view with closingTip := 8, leaf := some { anchor with confirmations := 1 } },
      .confirmed [leaf]] = .refuse ∧
    compose currentRetry [.unconfirmed { view with spender := none, closingTip := 8 },
      .confirmed [leaf]] = .refuse ∧
    compose currentRetry [.chainMoved, .unconfirmed { view with leaf := some mismatchedValue },
      .confirmed [leaf]] = .refuse ∧
    compose currentRetry [.chainMoved, .unconfirmed { view with leaf := some mismatchedScript },
      .confirmed [leaf]] = .refuse ∧
    compose currentRetry [.refused, .confirmed [leaf]] = .refuse := by decide

@[req "OPR-82"]
theorem passing_leaf_still_checks_closing_tip :
    compose currentRetry [.unconfirmed { view with closingTip := 8 }, .confirmed [leaf]] =
      .accept (.confirmed [leaf]) := by decide

@[req "OPR-68"]
theorem clawback_requires_the_exact_named_leaf :
    composeClawLeaf currentRetry [leaf.outpoint] [.unconfirmed view] =
      .accept (.unconfirmed ⟨leaf, 0, []⟩) ∧
    composeClawLeaf currentRetry [smallDeposit.outpoint] [.unconfirmed view] = .refuse ∧
    composeClawLeaf currentRetry [leaf.outpoint, smallDeposit.outpoint] [.unconfirmed view] =
      .refuse ∧
    composeClawLeaf currentRetry [leaf.outpoint]
      [.unconfirmed { view with scan := view.scan ++ [⟨smallDeposit, true, false⟩] }] =
      .accept (.unconfirmed ⟨leaf, 0, [smallDeposit]⟩) ∧
    composeClawLeaf currentRetry [leaf.outpoint] [.unconfirmed twoRoots] =
      .accept (.unconfirmed ⟨leaf, 0, []⟩) := by decide

@[req "OPR-68"]
theorem clawback_retry_keeps_the_exact_target :
    composeClawLeaf currentRetry [leaf.outpoint] [.chainMoved, parentConfirmed, .confirmed [leaf]] =
      .accept (.confirmed [leaf]) ∧
    composeClawLeaf currentRetry [leaf.outpoint] [parentConfirmed, .confirmed [smallDeposit]] =
      .refuse ∧
    composeClawLeaf currentRetry [leaf.outpoint]
      [.chainMoved, parentConfirmed, parentConfirmed, .confirmed [leaf]] = .exhausted ∧
    composeClawLeaf currentRetry [leaf.outpoint]
      [.unconfirmed {view with leaf := none}, .confirmed [leaf]] = .refuse := by decide

@[req "OPR-69"]
theorem replacement_positive_reads_obey_shared_retry :
    let evidence := Bracket.confirmed [leaf]
    let moved := replacementBracket currentReplacementRetry 7 true [.null] evidence [.positive 8] none
    let terminal := replacementBracket currentReplacementRetry 7 true [.positive 7] evidence
      [.positive 8] none
    let malformed := replacementBracket currentReplacementRetry 7 true [.malformed] evidence
      [.positive 8] none
    let clear := replacementBracket currentReplacementRetry 8 true [.null] evidence [.null] (some 8)
    compose currentRetry [.chainMoved, moved, clear] = .accept (.confirmed [leaf]) ∧
    compose currentRetry [.chainMoved, moved, moved, clear] = .exhausted ∧
    compose currentRetry [terminal, clear] = .refuse ∧
    compose currentRetry [malformed, clear] = .refuse := by decide

@[req "OPR-69"]
theorem replacement_chain_evidence_precedes_closing_reads :
    let failed := replacementBracket currentReplacementRetry 7 true [.null] .refused
      [.positive 8] none
    let moved := replacementBracket currentReplacementRetry 7 true [.null] .chainMoved
      [.positive 7] none
    let absent := replacementBracket currentReplacementRetry 7 false [.positive 8] .refused [] none
    let clear := replacementBracket currentReplacementRetry 8 true [.null] (.confirmed [leaf])
      [.null] (some 8)
    compose currentRetry [failed, clear] = .refuse ∧
    compose currentRetry [absent, clear] = .refuse ∧
    compose currentRetry [moved, clear] = .accept (.confirmed [leaf]) := by decide

end BtcPolicy.Exhibits.ComposerView
