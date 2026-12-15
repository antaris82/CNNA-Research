import Bridge.MarkedForm.MarkedFormStabilizer
import Bridge.ScalarChartPort
import Rootless_Global.G730HaarWordRotationObstruction
import Rootless_Global.G731HaarRotationIntertwining
-- CL-58 (claim 60f39f09b1884627890c7d6deee1fb9c): accepted candidate ActualMarkedResponse.lean, body verbatim; integrated as comparison module Bridge.MarkedForm.ActualMarkedResponse.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.MarkedStabilizer

open LocalStar LocalStar.Rootless Energy CSR CRing TField TOField
open Matrix
open scoped Matrix

noncomputable section

def chartVector : ClassicalFrame ≃ (ChartIndex → ℝ) where
  toFun x := Sum.elim (fun _ => x.1) ![x.2.1, x.2.2.1, x.2.2.2]
  invFun v := (v (.inl 0), v (.inr 0), v (.inr 1), v (.inr 2))
  left_inv _ := rfl
  right_inv v := by
    funext j
    rcases j with i | i
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · fin_cases i <;> rfl

theorem chartVector_positive (x y : ClassicalFrame) :
    chartVector x ⬝ᵥ chartVector y = euclidean x y := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, _root_.add_zero]
  change x.1*y.1+(x.2.1*y.2.1+(x.2.2.1*y.2.2.1+x.2.2.2*y.2.2.2)) = _
  unfold euclidean
  ring

theorem mark_chartVector (x : ClassicalFrame) :
    mark *ᵥ chartVector x = chartVector (x.1,-x.2.1,-x.2.2.1,-x.2.2.2) := by
  rw [mark, fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, _root_.add_zero, _root_.zero_add, Matrix.neg_mulVec]
  funext j
  rcases j with i | i
  · rfl
  · fin_cases i <;> rfl

theorem chartVector_signed (x y : ClassicalFrame) :
    chartVector x ⬝ᵥ (mark *ᵥ chartVector y) = signed x y := by
  rw [mark_chartVector, chartVector_positive]
  unfold euclidean signed
  dsimp only
  ring

def actualChartEmbed (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x : ChartIndex → ℝ) : OmegaHaarNamedEnergyCompletion o :=
  r175Embed o (p3fFrame4 o b c ρ) (frameEquiv.symm (chartVector.symm x))

abbrev actualChartCut (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) : OmegaHaarAnchorIndex := r249Deep o b (b + TreeN.one) (c :: ρ)

theorem actualChart_positive (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x y : ChartIndex → ℝ) :
    realValue (omegaHaarCompletion_pair o (actualChartEmbed o b c ρ x) (actualChartEmbed o b c ρ y)) =
      x ⬝ᵥ y := by
  unfold actualChartEmbed
  rw [frame_pair, frameEquiv.apply_symm_apply, frameEquiv.apply_symm_apply, ← chartVector_positive,
    chartVector.apply_symm_apply, chartVector.apply_symm_apply]

theorem actualChart_signed (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x y : ChartIndex → ℝ) :
    realValue (r176TwistedPair o (omegaHaarCompletion_reflection o (actualChartCut o b c ρ))
      (actualChartEmbed o b c ρ x) (actualChartEmbed o b c ρ y)) = x ⬝ᵥ (mark *ᵥ y) := by
  change realValue (r176TwistedPair o
      (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
      (r175Embed o (p3fFrame4 o b c ρ) (frameEquiv.symm (chartVector.symm x)))
      (r175Embed o (p3fFrame4 o b c ρ) (frameEquiv.symm (chartVector.symm y)))) = _
  rw [frame_signed, frameEquiv.apply_symm_apply, frameEquiv.apply_symm_apply, ← chartVector_signed,
    chartVector.apply_symm_apply, chartVector.apply_symm_apply]

theorem actualChart_injective (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) : Function.Injective (actualChartEmbed o b c ρ) := by
  intro x y h
  have hh := congrArg (r175Coords o (p3fFrame4 o b c ρ)) h
  unfold actualChartEmbed at hh
  rw [r175Coords_embed, r175Coords_embed] at hh
  exact chartVector.symm.injective (frameEquiv.symm.injective hh)

theorem actualChart_reflection (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x : ChartIndex → ℝ) :
    omegaHaarCompletion_reflection o (actualChartCut o b c ρ) (actualChartEmbed o b c ρ x) =
      actualChartEmbed o b c ρ (mark *ᵥ x) := by
  change r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one)
      (r175Embed o (p3fFrame4 o b c ρ) (frameEquiv.symm (chartVector.symm x))) =
    r175Embed o (p3fFrame4 o b c ρ) (frameEquiv.symm (chartVector.symm (mark *ᵥ x)))
  rw [r177Lorentz_frame_diagonal]
  · congr 1
    apply frameEquiv.injective
    rw [frameEquiv.apply_symm_apply]
    apply chartVector.injective
    rw [chartVector.apply_symm_apply]
    have h := mark_chartVector (chartVector.symm x)
    rw [chartVector.apply_symm_apply] at h
    rw [h]
    congr 1
    let u := chartVector.symm x
    change (realValue (𝟙 * realInput u.1), realValue (-𝟙 * realInput u.2.1),
      realValue (-𝟙 * realInput u.2.2.1), realValue (-𝟙 * realInput u.2.2.2)) = _
    simp only [real_mul,realInput_spec,real_one,real_neg,_root_.one_mul,_root_.neg_mul]
    rfl
  · exact omegaHaarCompletion_reminimize_selfAdjoint o _
  · exact p3f_unit_projector_fixed o b (c::ρ) _ _ (by decide)
  · exact p3f_unit_projector_killed o b (c::ρ) _ _ (by decide)
  · exact p3f_unit_projector_killed o b (c::ρ) _ _ (by decide)
  · exact p3f_unit_projector_killed o b (c::ρ) _ _ (by decide)

def ActualPreserver (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (A : ChartMatrix) : Prop :=
  (∀ x y,
    omegaHaarCompletion_pair o (actualChartEmbed o b c ρ (A *ᵥ x))
      (actualChartEmbed o b c ρ (A *ᵥ y)) =
    omegaHaarCompletion_pair o (actualChartEmbed o b c ρ x) (actualChartEmbed o b c ρ y)) ∧
  (∀ x y,
    r176TwistedPair o (omegaHaarCompletion_reflection o (actualChartCut o b c ρ))
      (actualChartEmbed o b c ρ (A *ᵥ x)) (actualChartEmbed o b c ρ (A *ᵥ y)) =
    r176TwistedPair o (omegaHaarCompletion_reflection o (actualChartCut o b c ρ))
      (actualChartEmbed o b c ρ x) (actualChartEmbed o b c ρ y))

theorem actual_iff_both_forms (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (A : ChartMatrix) :
    ActualPreserver o b c ρ A ↔ Aᵀ * A = 1 ∧ Preserves A mark := by
  have hI : Preserves A 1 ↔ Aᵀ * A = 1 := by unfold Preserves; rw [_root_.mul_one]
  rw [← hI, preserves_iff_pair A 1, preserves_iff_pair A mark]
  constructor
  · rintro ⟨hp,hs⟩
    constructor
    · intro x y
      simp only [one_mulVec]
      rw [← actualChart_positive o b c ρ, ← actualChart_positive o b c ρ, hp]
    · intro x y
      rw [← actualChart_signed o b c ρ, ← actualChart_signed o b c ρ, hs]
  · rintro ⟨hp,hs⟩
    constructor
    · intro x y
      apply real_injective
      rw [actualChart_positive, actualChart_positive]
      simpa only [one_mulVec] using hp x y
    · intro x y
      apply real_injective
      rw [actualChart_signed, actualChart_signed]
      exact hs x y


theorem actual_commutes_iff (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (A : ChartMatrix) :
    mark * A = A * mark ↔ ∀ x,
      omegaHaarCompletion_reflection o (actualChartCut o b c ρ)
        (actualChartEmbed o b c ρ (A *ᵥ x)) =
      actualChartEmbed o b c ρ (A *ᵥ (mark *ᵥ x)) := by
  constructor
  · intro h x
    rw [actualChart_reflection, mulVec_mulVec, h, ← mulVec_mulVec]
  · intro h
    apply Matrix.ext
    intro i j
    have eq := h (Pi.single j (1 : ℝ))
    rw [actualChart_reflection, mulVec_mulVec, mulVec_mulVec] at eq
    have eq' := congrFun (actualChart_injective o b c ρ eq) i
    simpa only [mulVec_single_one, col_apply] using eq'

theorem actual_preserver_iff_positive_commutes (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (A : ChartMatrix) (h : Aᵀ * A = 1) :
    ActualPreserver o b c ρ A ↔ ∀ x,
      omegaHaarCompletion_reflection o (actualChartCut o b c ρ)
        (actualChartEmbed o b c ρ (A *ᵥ x)) =
      actualChartEmbed o b c ρ (A *ᵥ (mark *ᵥ x)) := by
  rw [actual_iff_both_forms, ← actual_commutes_iff o b c ρ A, ← preserves_mark_iff_commutes A h]
  exact ⟨And.right, fun hs => ⟨h,hs⟩⟩

theorem actual_stabilizer_blocks (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (A : ChartMatrix) :
    ActualPreserver o b c ρ A ↔
      ∃ (C : Matrix.orthogonalGroup TimeIndex ℝ) (D : Matrix.orthogonalGroup SpaceIndex ℝ),
        A = fromBlocks C.val 0 0 D.val := by
  rw [actual_iff_both_forms, both_forms_iff_block]
  constructor
  · rintro ⟨C,D,hC,hD,h⟩
    exact ⟨⟨C,(Matrix.mem_orthogonalGroup_iff' _ _).mpr hC⟩,
      ⟨D,(Matrix.mem_orthogonalGroup_iff' _ _).mpr hD⟩,h⟩
  · rintro ⟨C,D,h⟩
    exact ⟨C.val,D.val,(Matrix.mem_orthogonalGroup_iff' _ _).mp C.prop,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp D.prop,h⟩


theorem actual_crossMarkSwap_obstruction (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) : ¬ ActualPreserver o b c ρ crossMarkSwap := by
  intro h
  exact crossMarkSwap_not_signed ((actual_iff_both_forms o b c ρ _).mp h).2


theorem actual_signedAxialBoost_countercheck (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) :
    (∀ x y, r176TwistedPair o (omegaHaarCompletion_reflection o (actualChartCut o b c ρ))
      (actualChartEmbed o b c ρ (signedAxialBoost *ᵥ x))
      (actualChartEmbed o b c ρ (signedAxialBoost *ᵥ y)) =
      r176TwistedPair o (omegaHaarCompletion_reflection o (actualChartCut o b c ρ))
        (actualChartEmbed o b c ρ x) (actualChartEmbed o b c ρ y)) ∧
      ¬ ActualPreserver o b c ρ signedAxialBoost := by
  constructor
  · intro x y
    apply real_injective
    rw [actualChart_signed, actualChart_signed]
    exact (preserves_iff_pair _ _).mp signedAxialBoost_signed x y
  · intro h
    exact signedAxialBoost_not_positive ((actual_iff_both_forms o b c ρ _).mp h).1

theorem actual_mem_stabilizer_iff (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (A : Matrix.orthogonalGroup ChartIndex ℝ) :
    A ∈ simultaneousSubgroup ↔ ActualPreserver o b c ρ A.val := by
  rw [mem_simultaneous_iff, actual_iff_both_forms]
  exact ⟨fun h => ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mp A.prop,h⟩, And.right⟩

theorem actual_future_proper_iff (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (A : ChartMatrix) :
    (ActualPreserver o b c ρ A ∧ 0 < A (Sum.inl 0) (Sum.inl 0) ∧ A.det = 1) ↔
      ∃ D : Matrix.specialOrthogonalGroup SpaceIndex ℝ,
        A = fromBlocks (1 : Matrix TimeIndex TimeIndex ℝ) 0 0 D.val := by
  constructor
  · rintro ⟨h,hpos,hdet⟩
    have hh := (actual_iff_both_forms o b c ρ A).mp h
    let B : Matrix.orthogonalGroup ChartIndex ℝ :=
      ⟨A,(Matrix.mem_orthogonalGroup_iff' _ _).mpr hh.1⟩
    let C : simultaneousSubgroup := ⟨B,(mem_simultaneous_iff B).mpr hh.2⟩
    exact (future_proper_iff C).mp ⟨hpos,hdet⟩
  · rintro ⟨D,rfl⟩
    let B := orthogonalBlocks (1 : Matrix.orthogonalGroup TimeIndex ℝ)
      ⟨D.val,(Matrix.mem_specialOrthogonalGroup_iff.mp D.prop).1⟩
    have h := (future_proper_iff B).mpr ⟨D,rfl⟩
    exact ⟨(actual_mem_stabilizer_iff o b c ρ B.val).mp B.prop,h⟩

end
end CNNAComparison.MarkedStabilizer
