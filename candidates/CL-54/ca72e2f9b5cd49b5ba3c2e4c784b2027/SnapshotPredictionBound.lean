import Phase3_0160.GenesisRegionalReduction

/-!
# CL-54 — optimal lower bound 1/6 for scalar snapshot predictors (P57)

`Phase3_0160.GenesisRegionalReduction` exhibits two normalized states with the same regional view,
the entry unit state and its swapped partner, whose next left dual weights are `4/9` and `1/9`
(`ff_regional_swapped_unit_same_view`, `ff_entry_unit_registered_weights`,
`ff_regional_swapped_unit_weights`), and concludes that no function of the view equals the next
weight (`ff_regional_no_normalized_weight_update`).  This file makes the obstruction quantitative.

* `ff_regional_snapshot_error_lower`: if a scalar predictor `F` of the regional view is within `ε`
  of the next left weight on both states of the pair, then `1/6 ≤ ε`.
* `ff_regional_snapshot_error_lower_normalized`: the same bound for any `ε` that bounds the error
  of `F` on every normalized state.
* `ff_regional_snapshot_error_attained`: the constant predictor `5/18` has error exactly `1/6` on
  both states of the pair, so `1/6` is optimal on the pair.

Scope: the stated pair only; the optimality statement says nothing about the worst case over all
normalized states, and the quantity is a scalar weight, not a stochastic law.
-/

open CSR CRing TField TOField TreeR LocalStar.SComplex

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => ffAutoDual
local notation "R" => bankRatQ
local notation "of" => TreeR.ofQ
local notation "F" => TreeR QStar

private abbrev nThree : TreeN := TreeN.succ TreeN.two
private abbrev nFour : TreeN := TreeN.succ nThree
private abbrev nFive : TreeN := TreeN.succ nFour
private abbrev nSix : TreeN := TreeN.succ nFive
private abbrev nEight : TreeN := TreeN.succ (TreeN.succ nSix)
private abbrev nNine : TreeN := TreeN.succ nEight
private abbrev n17 : TreeN := nEight + nNine
private abbrev nEighteen : TreeN := TreeN.succ n17

/-- The optimal error level `1/6`. -/
def ffRegionalSnapshotSixth : F := of (R TreeN.one nSix)

/-- The optimal constant predictor `5/18`, the midpoint of `4/9` and `1/9`. -/
def ffRegionalSnapshotMidpoint : F := of (R nFive nEighteen)

private theorem cl54_nonneg (a b : TreeN) : (𝟘 : QStar) ≤ R a (TreeN.succ b) :=
  mul_nonneg (natCast_nonneg a) (TOField.le_of_lt (inv_pos (natCast_pos (TreeN.zero_lt_succ b))))

/-- `1/6 = 3/18`. -/
private theorem cl54_sixth_18 : R TreeN.one nSix = R nThree nEighteen := by
  have h := bankRat_rescale TreeN.one nFive nThree n17 (by decide)
  rw [show TreeN.one * nThree = nThree by decide] at h
  exact h

private theorem cl54_sixth_twice :
    R TreeN.one nSix + R TreeN.one nSix = R nFour nNine + -(R TreeN.one nNine) := by
  rw [bankRat_add, bankRat_sub nFour TreeN.one nThree nNine (by decide),
    bankRat_rescale (TreeN.one + TreeN.one) nFive nThree n17 (by decide),
    bankRat_rescale nThree nEight TreeN.two n17 (by decide)]
  exact congrArg (fun n => R n nEighteen) (by decide)

private theorem cl54_mid_left :
    abs (R nFive nEighteen + -(R nFour nNine)) = R TreeN.one nSix := by
  rw [bankRat_rescale nFour nEight TreeN.two n17 (by decide), ← neg_sub',
    bankRat_sub (nFour * TreeN.two) nFive nThree nEighteen (by decide), abs_neg,
    abs_of_zero_le (cl54_nonneg nThree n17), cl54_sixth_18]

private theorem cl54_mid_right :
    abs (R nFive nEighteen + -(R TreeN.one nNine)) = R TreeN.one nSix := by
  rw [bankRat_rescale TreeN.one nEight TreeN.two n17 (by decide),
    bankRat_sub nFive (TreeN.one * TreeN.two) nThree nEighteen (by decide),
    abs_of_zero_le (cl54_nonneg nThree n17), cl54_sixth_18]

private theorem cl54_visible : ffCutVisibleRate = of (R nFour nNine) := rfl

private theorem cl54_ninth : ffEntryNinth = of (R TreeN.one nNine) := rfl

private theorem cl54_half_le {x y : F} (h : x + x ≤ y + y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hyx
  have h1 : y + y < x + x :=
    TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right y hyx) (TreeR.add_le_add_left x (TreeR.le_of_lt hyx))
  exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le h1 h)

/-- The gap between the two next weights is twice the error level: `4/9 - 1/9 = 1/6 + 1/6`. -/
theorem ff_regional_snapshot_gap :
    ffCutVisibleRate + -ffEntryNinth = ffRegionalSnapshotSixth + ffRegionalSnapshotSixth := by
  rw [cl54_visible, cl54_ninth, ffRegionalSnapshotSixth, ← TreeR.ofQ_neg, ← TreeR.ofQ_add,
    ← TreeR.ofQ_add, cl54_sixth_twice]

/-- **Lower bound (CL-54).**  A scalar predictor of the regional view that is within `ε` of the
next left dual weight on both the entry unit state and its swapped partner forces `1/6 ≤ ε`. -/
theorem ff_regional_snapshot_error_lower (z : TreeZ) (P : FFRegionalView z → F) (ε : F)
    (hl : absR (P (ffRegionalView z (ffEntryUnitState z)) +
      -ffDualWeight z false TreeN.one (A z (ffEntryUnitState z))) ≤ ε)
    (hr : absR (P (ffRegionalView z (ffRegionalSwappedUnit z)) +
      -ffDualWeight z false TreeN.one (A z (ffRegionalSwappedUnit z))) ≤ ε) :
    ffRegionalSnapshotSixth ≤ ε := by
  rw [(ff_entry_unit_registered_weights z).1] at hl
  rw [(ff_regional_swapped_unit_weights z).1,
    ← ff_regional_swapped_unit_same_view z] at hr
  rw [absR_sub_comm] at hl
  have h := TreeR.le_trans (le_absR _)
    (TreeR.le_trans (absR_sub_triangle ffCutVisibleRate (P (ffRegionalView z (ffEntryUnitState z)))
      ffEntryNinth) (TreeR.add_le_add hl hr))
  rw [ff_regional_snapshot_gap] at h
  exact cl54_half_le h

/-- **Worst-case form.**  Any uniform error bound of a scalar view predictor over all normalized
states is at least `1/6`. -/
theorem ff_regional_snapshot_error_lower_normalized (z : TreeZ) (P : FFRegionalView z → F) (ε : F)
    (h : ∀ x : H (O z), B (O z) x x = 𝟙 →
      absR (P (ffRegionalView z x) + -ffDualWeight z false TreeN.one (A z x)) ≤ ε) :
    ffRegionalSnapshotSixth ≤ ε :=
  ff_regional_snapshot_error_lower z P ε (h _ (ff_entry_unit_state_energy z))
    (h _ (ff_regional_swapped_unit_energy z))

/-- **Optimality on the pair.**  The constant predictor `5/18` has error exactly `1/6` on both
states of the pair. -/
theorem ff_regional_snapshot_error_attained (z : TreeZ) :
    absR ((fun _ : FFRegionalView z => ffRegionalSnapshotMidpoint) (ffRegionalView z (ffEntryUnitState z)) +
      -ffDualWeight z false TreeN.one (A z (ffEntryUnitState z))) = ffRegionalSnapshotSixth ∧
    absR ((fun _ : FFRegionalView z => ffRegionalSnapshotMidpoint) (ffRegionalView z (ffRegionalSwappedUnit z)) +
      -ffDualWeight z false TreeN.one (A z (ffRegionalSwappedUnit z))) = ffRegionalSnapshotSixth := by
  rw [(ff_entry_unit_registered_weights z).1, (ff_regional_swapped_unit_weights z).1]
  constructor
  · show absR (ffRegionalSnapshotMidpoint + -ffCutVisibleRate) = _
    rw [ffRegionalSnapshotMidpoint, cl54_visible, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, absR_ofQ,
      cl54_mid_left]
    rfl
  · show absR (ffRegionalSnapshotMidpoint + -ffEntryNinth) = _
    rw [ffRegionalSnapshotMidpoint, cl54_ninth, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, absR_ofQ,
      cl54_mid_right]
    rfl

/-- **Optimal bound on the pair (CL-54, P57).**  `1/6` is a lower bound for the two-state error of
every scalar view predictor, and some predictor attains it. -/
theorem ff_regional_snapshot_optimal (z : TreeZ) :
    (∀ (P : FFRegionalView z → F) (ε : F),
      absR (P (ffRegionalView z (ffEntryUnitState z)) +
        -ffDualWeight z false TreeN.one (A z (ffEntryUnitState z))) ≤ ε →
      absR (P (ffRegionalView z (ffRegionalSwappedUnit z)) +
        -ffDualWeight z false TreeN.one (A z (ffRegionalSwappedUnit z))) ≤ ε →
      ffRegionalSnapshotSixth ≤ ε) ∧
    ∃ P : FFRegionalView z → F,
      absR (P (ffRegionalView z (ffEntryUnitState z)) +
        -ffDualWeight z false TreeN.one (A z (ffEntryUnitState z))) ≤ ffRegionalSnapshotSixth ∧
      absR (P (ffRegionalView z (ffRegionalSwappedUnit z)) +
        -ffDualWeight z false TreeN.one (A z (ffRegionalSwappedUnit z))) ≤ ffRegionalSnapshotSixth := by
  refine ⟨ff_regional_snapshot_error_lower z, fun _ => ffRegionalSnapshotMidpoint, ?_, ?_⟩
  · rw [(ff_regional_snapshot_error_attained z).1]; exact TreeR.le_refl _
  · rw [(ff_regional_snapshot_error_attained z).2]; exact TreeR.le_refl _

end LocalStar.Rootless
