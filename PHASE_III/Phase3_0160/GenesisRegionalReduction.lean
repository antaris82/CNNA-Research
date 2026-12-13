import Phase3_0159.GenesisEntryObstruction

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "M" => ffAutoDualMark
local notation "A" => ffAutoDual

abbrev FFRegionalView (z : TreeZ) :=
    (Bool → H (O z)) × (Bool → TreeN → TreeR QStar) × TreeR QStar

def ffRegionalView (z : TreeZ) (x : H (O z)) : FFRegionalView z :=
    (fun b => P (O z) (ffSharedCut (O z) b) x,
     fun b n => B (O z) x (M z b n),
     B (O z) x x)

theorem ff_regional_view_equal_dark (z : TreeZ) (x y : H (O z))
    (hx : ffFirstFullInitialDark z x) (hy : ffFirstFullInitialDark z y)
    (he : B (O z) x x = B (O z) y y) : ffRegionalView z x = ffRegionalView z y := by
    unfold ffRegionalView
    rw [show (fun b => P (O z) (ffSharedCut (O z) b) x) =
        (fun b => P (O z) (ffSharedCut (O z) b) y) from
        funext (fun b => (hx.1 b).trans (hy.1 b).symm)]
    rw [show (fun b n => B (O z) x (M z b n)) =
        (fun b n => B (O z) y (M z b n)) from
        funext (fun b => funext (fun n => (hx.2 b n).trans (hy.2 b n).symm)),he]

def ffRegionalIter (z : TreeZ) : TreeN → H (O z) → H (O z)
    | [], x => x
    | _ :: n, x => ffRegionalIter z n (A z x)

private theorem ff_regional_native_repeat_head (z : TreeZ) (n : TreeN) (x : H (O z)) :
    ffAutoDualRepeat z n (A z x) = A z (ffAutoDualRepeat z n x) := by
    induction n with
    | nil => rfl
    | cons c n ih =>
        exact congrArg (A z) ih

theorem ff_regional_iter_is_native_repeat (z : TreeZ) (n : TreeN) (x : H (O z)) :
    ffRegionalIter z n x = ffAutoDualRepeat z n x := by
    induction n generalizing x with
    | nil => rfl
    | cons c n ih =>
        exact (ih (A z x)).trans (ff_regional_native_repeat_head z n x)


def FFRegionalFutureEq (z : TreeZ) (x y : H (O z)) : Prop :=
    ∀ n : TreeN, ffRegionalView z (ffRegionalIter z n x) =
        ffRegionalView z (ffRegionalIter z n y)

theorem ff_regional_future_step (z : TreeZ) {x y : H (O z)}
    (h : FFRegionalFutureEq z x y) : FFRegionalFutureEq z (A z x) (A z y) :=
    fun n => h (TreeN.succ n)

theorem ff_regional_future_coarsest (z : TreeZ) (R : H (O z) → H (O z) → Prop)
    (hobs : ∀ {x y}, R x y → ffRegionalView z x = ffRegionalView z y)
    (hstep : ∀ {x y}, R x y → R (A z x) (A z y))
    {x y : H (O z)} (hxy : R x y) : FFRegionalFutureEq z x y := by
    intro n
    induction n generalizing x y with
    | nil => exact hobs hxy
    | cons c n ih => exact ih (hstep hxy)

def ffRegionalFutureSetoid (z : TreeZ) : Setoid (H (O z)) where
    r := FFRegionalFutureEq z
    iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h k n => (h n).trans (k n)⟩

abbrev FFRegionalFuture (z : TreeZ) := Quotient (ffRegionalFutureSetoid z)

def ffRegionalName (z : TreeZ) (x : H (O z)) : FFRegionalFuture z :=
    Quotient.mk _ x

def ffRegionalAdvance (z : TreeZ) : FFRegionalFuture z → FFRegionalFuture z :=
    Quotient.lift (fun x => ffRegionalName z (A z x))
        (fun _ _ h => Quotient.sound (ff_regional_future_step z h))

def ffRegionalRead (z : TreeZ) : FFRegionalFuture z → FFRegionalView z :=
    Quotient.lift (ffRegionalView z) (fun _ _ h => h TreeN.zero)

theorem ff_regional_advance_read (z : TreeZ) (x : H (O z)) :
    ffRegionalRead z (ffRegionalAdvance z (ffRegionalName z x)) = ffRegionalView z (A z x) :=
    rfl

theorem ff_regional_record_from_view (z : TreeZ) {x y : H (O z)}
    (h : ffRegionalView z (A z x) = ffRegionalView z (A z y)) (b : Bool) :
    ffFirstEntry z b x = ffFirstEntry z b y := by
    have h' := congrArg (fun s : FFRegionalView z => s.2.1 b TreeN.zero) h
    change B (O z) (A z x) (M z b TreeN.zero) = B (O z) (A z y) (M z b TreeN.zero) at h'
    unfold ffFirstEntry
    rw [omegaHaarCompletion_pair_comm (O z) (M z b TreeN.zero) (A z x),
        omegaHaarCompletion_pair_comm (O z) (M z b TreeN.zero) (A z y)]
    exact h'

theorem ff_regional_one_sided_energy (z : TreeZ) (a : Bool) :
    B (O z) (ffFirstSideUnit z a) (ffFirstSideUnit z a) = ffDarkRateInv := by
    unfold ffFirstSideUnit
    rw [(ff_first_joint_exact z (fun b => if b = a then 𝟙 else 𝟘)).2.2]
    cases a <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
        mul_one, zero_mul, zero_add, add_zero]

theorem ff_regional_current_not_future (z : TreeZ) :
    let l := ffFirstSideUnit z false
    let r := ffFirstSideUnit z true
    ffRegionalView z l = ffRegionalView z r ∧
        ffRegionalView z (A z l) ≠ ffRegionalView z (A z r) := by
    dsimp only
    have l := ff_first_side_unit_reads z false
    have r := ff_first_side_unit_reads z true
    refine ⟨ff_regional_view_equal_dark z _ _ l.1 r.1
        ((ff_regional_one_sided_energy z false).trans (ff_regional_one_sided_energy z true).symm), ?_⟩
    intro h
    have he := ff_regional_record_from_view z h false
    rw [l.2.1] at he
    have hr : ffFirstEntry z false (ffFirstSideUnit z true) = 𝟘 := r.2.2
    rw [hr] at he
    exact TreeR.zero_ne_one he.symm

theorem ff_regional_no_snapshot_update (z : TreeZ) :
    ¬ ∃ F : FFRegionalView z → FFRegionalView z,
        ∀ x, F (ffRegionalView z x) = ffRegionalView z (A z x) := by
    rintro ⟨F,hF⟩
    have h := ff_regional_current_not_future z
    exact h.2 ((hF _).symm.trans ((congrArg F h.1).trans (hF _)))

def ffRegionalSwappedUnit (z : TreeZ) : H (O z) :=
    ffFirstJointInput z (fun b => ffEntryUnitAmplitudes (!b))

theorem ff_regional_swapped_unit_energy (z : TreeZ) :
    B (O z) (ffRegionalSwappedUnit z) (ffRegionalSwappedUnit z) = 𝟙 := by
    unfold ffRegionalSwappedUnit
    rw [(ff_first_joint_exact z (fun b => ffEntryUnitAmplitudes (!b))).2.2]
    change ffDarkRateInv * (ffEntryUnitAmplitudes true * ffEntryUnitAmplitudes true +
        ffEntryUnitAmplitudes false * ffEntryUnitAmplitudes false) = 𝟙
    rw [add_comm]
    exact ((ff_first_joint_exact z ffEntryUnitAmplitudes).2.2).symm.trans (ff_entry_unit_state_energy z)

theorem ff_regional_swapped_unit_same_view (z : TreeZ) :
    ffRegionalView z (ffEntryUnitState z) = ffRegionalView z (ffRegionalSwappedUnit z) :=
    ff_regional_view_equal_dark z _ _ (ff_first_input_full_dark z ffEntryUnitAmplitudes)
        (ff_first_input_full_dark z (fun b => ffEntryUnitAmplitudes (!b)))
        ((ff_entry_unit_state_energy z).trans (ff_regional_swapped_unit_energy z).symm)

theorem ff_regional_swapped_unit_weights (z : TreeZ) :
    ffDualWeight z false TreeN.one (A z (ffRegionalSwappedUnit z)) = ffEntryNinth ∧
    ffDualWeight z true TreeN.one (A z (ffRegionalSwappedUnit z)) = ffCutVisibleRate := by
    have h (b : Bool) : ffFirstEntry z b (ffRegionalSwappedUnit z) = ffEntryUnitAmplitudes (!b) :=
        (ff_first_joint_exact z (fun c => ffEntryUnitAmplitudes (!c))).2.1 b
    obtain ⟨hl,hr⟩ := ff_entry_unit_registered_weights z
    have q (b : Bool) : ffFirstEntry z b (ffEntryUnitState z) = ffEntryUnitAmplitudes b :=
        (ff_first_joint_exact z ffEntryUnitAmplitudes).2.1 b
    rw [ff_entry_weight_identification,q false] at hl
    rw [ff_entry_weight_identification,q true] at hr
    constructor
    · rw [ff_entry_weight_identification,h false]
      exact hr
    · rw [ff_entry_weight_identification,h true]
      exact hl

theorem ff_regional_weights_distinct : ffCutVisibleRate ≠ ffEntryNinth := by
    let nFour := TreeN.succ (TreeN.succ TreeN.two)
    let nEight := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ nFour)))
    let nNine := TreeN.succ nEight
    intro h
    change TreeR.ofQ (bankRatQ nFour nNine) = TreeR.ofQ (bankRatQ TreeN.one nNine) at h
    have hq := congrArg (fun a : QStar => a * natCast nNine) (TreeR.ofQ_injective h)
    change bankRatQ nFour (TreeN.succ nEight) * natCast (TreeN.succ nEight) =
        bankRatQ TreeN.one (TreeN.succ nEight) * natCast (TreeN.succ nEight) at hq
    rw [bankRat_times,bankRat_times] at hq
    exact (by decide : nFour ≠ TreeN.one) (TOField.natCast_injective hq)

theorem ff_regional_no_normalized_weight_update (z : TreeZ) :
    ¬ ∃ F : FFRegionalView z → TreeR QStar,
        ∀ x : H (O z), B (O z) x x = 𝟙 →
            F (ffRegionalView z x) = ffDualWeight z false TreeN.one (A z x) := by
    rintro ⟨F,hF⟩
    have hl := hF (ffEntryUnitState z) (ff_entry_unit_state_energy z)
    have hr := hF (ffRegionalSwappedUnit z) (ff_regional_swapped_unit_energy z)
    rw [(ff_entry_unit_registered_weights z).1] at hl
    rw [(ff_regional_swapped_unit_weights z).1] at hr
    exact ff_regional_weights_distinct
        (hl.symm.trans ((congrArg F (ff_regional_swapped_unit_same_view z)).trans hr))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_regional_view_equal_dark
#print axioms LocalStar.Rootless.ff_regional_future_step
#print axioms LocalStar.Rootless.ff_regional_future_coarsest
#print axioms LocalStar.Rootless.ff_regional_advance_read
#print axioms LocalStar.Rootless.ff_regional_record_from_view
#print axioms LocalStar.Rootless.ff_regional_one_sided_energy
#print axioms LocalStar.Rootless.ff_regional_current_not_future
#print axioms LocalStar.Rootless.ff_regional_no_snapshot_update

#print axioms LocalStar.Rootless.ff_regional_swapped_unit_energy
#print axioms LocalStar.Rootless.ff_regional_swapped_unit_same_view
#print axioms LocalStar.Rootless.ff_regional_swapped_unit_weights
#print axioms LocalStar.Rootless.ff_regional_weights_distinct
#print axioms LocalStar.Rootless.ff_regional_no_normalized_weight_update

#print axioms LocalStar.Rootless.ff_regional_iter_is_native_repeat

-- CL-54 (claim ca72e2f9b5cd49b5ba3c2e4c784b2027): accepted candidate SnapshotPredictionBound.lean, body verbatim (import line omitted), appended after the existing #print axioms lines.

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
