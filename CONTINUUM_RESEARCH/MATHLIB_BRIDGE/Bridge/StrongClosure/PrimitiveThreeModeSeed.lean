import Bridge.StrongClosure.PrimitiveNativeComparison
import Mathlib.Tactic.LinearCombination
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveThreeModeSeed.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveThreeModeSeed.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open CSR CRing TField TOField TreeR ListOps
open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "pair" => omegaHaarCompletion_pair
local notation "e" => fun o => p3daBinaryMode o []
local notation "b₀" => TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ternaryChildCut (o : N) (c : Child (r248Arity b₀)) :
    OmegaHaarAnchorIndex := r249Deep o b₀ (TreeN.succ b₀) [c]

theorem ternary_child_weight (o : N) (c : Child (r248Arity b₀)) :
    realValue (pair o (e o) (P o (ternaryChildCut o c) (e o))) = 1/8 := by
    change realValue (pair o (e o) (P o (r249Deep o b₀ (TreeN.succ b₀) (appL [] [c])) (e o))) = _
    rw [p3ss_crossed_root_weight, r248C_energy_binary, r244C_lambda_q3,
        p3ss_binary_coeff_sq, real_ofQ]
    change rationalValue (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) *
        (𝟙 * 𝟙)) = _
    rw [CSR.mul_one, CSR.mul_one]
    have h₁ := congrArg rationalValue (eps_succ_add (K := QStar) b₀)
    have h₂ := congrArg rationalValue (eps_succ_add (K := QStar) TreeN.one)
    have h₃ := congrArg rationalValue (eps_succ_add (K := QStar) (TreeN.succ TreeN.one))
    rw [rational_add, eps_zero, rational_one] at h₁
    rw [rational_add] at h₂ h₃
    change rationalValue (eps (K := QStar) TreeN.one) +
        rationalValue (eps (K := QStar) TreeN.one) = 1 at h₁
    linarith

theorem ternary_sibling_disjoint (o : N) : R251EdgeDisjoint
    (ternaryChildCut o c₀) (ternaryChildCut o c₁) := by
    have hn : (c₀).idx ≠ (c₁).idx := by decide +kernel
    apply r251_disjoint_of_no_reach
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      exact hn (r252C_sibling o (c₀).idx (c₁).idx (ArityEmbedding.wordOmega w) [] hw)
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      exact hn (r252C_sibling o (c₁).idx (c₀).idx (ArityEmbedding.wordOmega w) [] hw).symm

theorem ternary_reflected_overlap (o : N) (c : Child (r248Arity b₀)) :
    realValue (pair o (e o) (R o (ternaryChildCut o c) (e o))) = -(3/4 : ℝ) := by
    rw [omegaHaarCompletion_pair_reflection_right, real_add, real_mul, real_neg,
        p3da_binary_mode_unit, real_one, ternary_child_weight]
    change realValue ((𝟙 : TreeR QStar) + 𝟙) * _ + _ = _
    rw [real_add, real_one]
    norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {o : N} (ρ : CompatibleWords E o)

noncomputable def ternaryProjection (c : Child (r248Arity b₀)) : E :=
    ρ.embed (P o (ternaryChildCut o c) (e o))

noncomputable def ternaryResidual (c : Child (r248Arity b₀)) : E :=
    ternaryProjection ρ c - (1/8 : ℝ) • ρ.embed (e o)

theorem projection_root (c : Child (r248Arity b₀)) :
    inner ℝ (ρ.embed (e o)) (ternaryProjection ρ c) = 1/8 := by
    rw [ternaryProjection, ρ.embed_pair, ternary_child_weight]

theorem projection_self (c : Child (r248Arity b₀)) :
    inner ℝ (ternaryProjection ρ c) (ternaryProjection ρ c) = 1/8 := by
    rw [ternaryProjection, ρ.embed_pair, omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_idem, ternary_child_weight]

theorem projection_sibling :
    inner ℝ (ternaryProjection ρ c₀) (ternaryProjection ρ c₁) = 0 := by
    rw [ternaryProjection, ternaryProjection, ρ.embed_pair, omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_disjoint_zero o _ _ _ (ternary_sibling_disjoint o),
        omegaHaarCompletion_pair_zero_right, real_zero]

theorem residual_root (c : Child (r248Arity b₀)) :
    inner ℝ (ρ.embed (e o)) (ternaryResidual ρ c) = 0 := by
    rw [ternaryResidual, inner_sub_right, real_inner_smul_right, projection_root, ρ.seed_unit]
    norm_num

theorem residual_self (c : Child (r248Arity b₀)) :
    inner ℝ (ternaryResidual ρ c) (ternaryResidual ρ c) = 7/64 := by
    simp only [ternaryResidual, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, projection_self, projection_root, ρ.seed_unit,
        real_inner_comm (ρ.embed (e o)) (ternaryProjection ρ c)]
    norm_num

theorem residual_sibling :
    inner ℝ (ternaryResidual ρ c₀) (ternaryResidual ρ c₁) = -(1/64 : ℝ) := by
    simp only [ternaryResidual, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, projection_sibling, projection_root, ρ.seed_unit,
        real_inner_comm (ρ.embed (e o)) (ternaryProjection ρ c₀)]
    norm_num

theorem residual_non_dependent (a b : ℝ)
    (h : a • ternaryResidual ρ c₀ + b • ternaryResidual ρ c₁ = 0) : a = 0 ∧ b = 0 := by
    have hl := congrArg (inner ℝ (ternaryResidual ρ c₀)) h
    have hr := congrArg (inner ℝ (ternaryResidual ρ c₁)) h
    simp only [inner_add_right, real_inner_smul_right, residual_self, residual_sibling,
        inner_zero_right] at hl
    simp only [inner_add_right, real_inner_smul_right, residual_self,
        real_inner_comm (ternaryResidual ρ c₀) (ternaryResidual ρ c₁),
        residual_sibling, inner_zero_right] at hr
    constructor <;> linarith

theorem root_and_residuals_non_dependent (a b c : ℝ)
    (h : a • ρ.embed (e o) + (b • ternaryResidual ρ c₀ + c • ternaryResidual ρ c₁) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
    have h₀ := congrArg (inner ℝ (ρ.embed (e o))) h
    simp only [inner_add_right, real_inner_smul_right, ρ.seed_unit, residual_root,
        _root_.mul_one, MulZeroClass.mul_zero, _root_.add_zero, inner_zero_right] at h₀
    rw [h₀, zero_smul, _root_.zero_add] at h
    exact ⟨h₀, residual_non_dependent ρ b c h⟩

theorem reflected_seed_eq (hd : DenseRange ρ.embed) (c : Child (r248Arity b₀)) :
    ρ.generator (ternaryChildCut o c) (ρ.embed (e o)) =
        (-(3/4) : ℝ) • ρ.embed (e o) + (2 : ℝ) • ternaryResidual ρ c := by
    rw [ρ.embed_generator, omegaHaarCompletion_reflection, ρ.embed_difference hd,
        ρ.embed_scale hd]
    change realValue ((𝟙 : TreeR QStar) + 𝟙) • ternaryProjection ρ c - ρ.embed (e o) = _
    rw [real_add, real_one]
    unfold ternaryResidual
    change (1 + 1 : ℝ) • ternaryProjection ρ c - ρ.embed (e o) =
        -(3/4 : ℝ) • ρ.embed (e o) + (2 : ℝ) •
            (ternaryProjection ρ c - (1/8 : ℝ) • ρ.embed (e o))
    module

theorem ternary_cut_circle (hd : DenseRange ρ.embed) (c : Child (r248Arity b₀)) :
    ∃ v, inner ℝ v v = 1 ∧ inner ℝ (ρ.embed (e o)) v = 0 ∧
        (∃ t : ℝ, (-(3/4) : ℝ) • ρ.embed (e o) + (2 : ℝ) • ternaryResidual ρ c =
            Real.cos t • ρ.embed (e o) + Real.sin t • v) ∧
        ∀ t : Real.Angle, planeAction (ρ.embed (e o)) v t ∈
            closure (Set.range (fun g : ρ.primitivePerms => (g.1 : E → E))) := by
    have hc : inner ℝ (ρ.embed (e o)) (ρ.generator (ternaryChildCut o c) (ρ.embed (e o))) =
        -(3/4 : ℝ) := by
        rw [ρ.embed_generator, ρ.embed_pair, ternary_reflected_overlap]
    have h := ρ.native_cut_circle hd (ternaryChildCut o c) (by rw [hc]; norm_num)
        (by rw [hc]; norm_num)
    rw [reflected_seed_eq ρ hd c] at h
    exact h

end CNNAComparison.PrimitiveClosure
