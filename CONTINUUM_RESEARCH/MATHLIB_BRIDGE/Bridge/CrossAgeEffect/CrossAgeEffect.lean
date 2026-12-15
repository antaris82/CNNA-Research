import Phase3_0176.GenesisPhaseStationarity
import Bridge.RealEvaluation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
-- CL-52 (claim 8af113b8b2224cc6a841d73d218ed17d): accepted candidate CrossAgeEffect.lean, body verbatim; integrated as comparison module Bridge.CrossAgeEffect.CrossAgeEffect.
-- No import line was renamed; all other lines are unchanged.

open scoped RealInnerProductSpace
open LocalStar.Rootless

namespace CNNAComparison.CrossAgeEffect

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def weight (F : V →ₗ[ℝ] V) (x : V) : ℝ := ⟪x,F x⟫

def IsEffect (F : V →ₗ[ℝ] V) : Prop :=
    ∀ x, 0 ≤ weight F x ∧ weight F x ≤ ⟪x,x⟫

def floorError : ℝ := (2-Real.sqrt 3)/4

def sumMode (c : ℝ) (u v : V) : V := u+v+c • (u-v)

private theorem mode_sq (u v : V) (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1)
    (huv : ⟪u,v⟫ = 1/2) (c : ℝ) (hc : c^2 = 3) :
    ⟪sumMode c u v,sumMode c u v⟫ = 6 := by
    have hvu : ⟪v,u⟫ = 1/2 := (real_inner_comm u v).trans huv
    simp only [sumMode, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hu, hv, huv, hvu]
    nlinarith only [hc]

private theorem mode_weight_difference (F : V →ₗ[ℝ] V) (u v : V) (c : ℝ) :
    weight F (sumMode c u v) - weight F (sumMode (-c) u v) =
      4*c*(weight F u - weight F v) := by
    simp only [weight, sumMode, map_add, map_sub, map_smul, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring

theorem effect_error_sum (F : V →ₗ[ℝ] V) (hF : IsEffect F) (u v : V)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 1/2) :
    2*floorError ≤ (1-weight F u) + weight F v := by
    let c : ℝ := Real.sqrt 3
    have hc : 0 < c := by unfold c; positivity
    have hc2 : c^2 = 3 := Real.sq_sqrt (by norm_num)
    have hW := (hF (sumMode c u v)).2
    rw [mode_sq u v hu hv huv c hc2] at hW
    have hT := (hF (sumMode (-c) u v)).1
    have hd := mode_weight_difference F u v c
    have hz : c*(weight F u-weight F v) ≤ c*(c/2) := by
      nlinarith only [hc2,hW,hT,hd]
    have hb := (mul_le_mul_iff_of_pos_left hc).mp hz
    unfold floorError
    change 2*((2-c)/4) ≤ _
    linarith

theorem effect_error_max (F : V →ₗ[ℝ] V) (hF : IsEffect F) (u v : V)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 1/2) :
    floorError ≤ max (1-weight F u) (weight F v) := by
    have h := effect_error_sum F hF u v hu hv huv
    have h1 := le_max_left (1-weight F u) (weight F v)
    have h2 := le_max_right (1-weight F u) (weight F v)
    linarith

def lineEffect (w : V) : V →ₗ[ℝ] V where
    toFun x := (⟪w,x⟫ / 6) • w
    map_add' x y := by rw [inner_add_right, add_div, add_smul]
    map_smul' c x := by rw [real_inner_smul_right, smul_smul, mul_div_assoc]; rfl

private theorem line_weight (w x : V) : weight (lineEffect w) x = ⟪w,x⟫^2/6 := by
    unfold weight
    change ⟪x,(⟪w,x⟫/6) • w⟫ = _
    rw [real_inner_smul_right, real_inner_comm w x]
    ring

theorem line_effect (w : V) (hw : ⟪w,w⟫ = 6) : IsEffect (lineEffect w) := by
    intro x
    rw [line_weight]
    constructor
    · positivity
    · have hCS := abs_real_inner_le_norm w x
      have hs := mul_self_le_mul_self (abs_nonneg _) hCS
      rw [← sq, sq_abs, ← sq, mul_pow, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hw] at hs
      linarith

theorem sharp_effect (u v : V)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 1/2) :
    ∃ F : V →ₗ[ℝ] V, IsEffect F ∧ 1-weight F u = floorError ∧ weight F v = floorError := by
    let c : ℝ := Real.sqrt 3
    let w := sumMode c u v
    have hc2 : c^2 = 3 := Real.sq_sqrt (by norm_num)
    have hvu : ⟪v,u⟫ = 1/2 := (real_inner_comm u v).trans huv
    have hwu : ⟪w,u⟫ = (3+c)/2 := by
      simp only [w, sumMode, inner_add_left, inner_sub_left, real_inner_smul_left, hu, hvu]
      ring
    have hwv : ⟪w,v⟫ = (3-c)/2 := by
      simp only [w, sumMode, inner_add_left, inner_sub_left, real_inner_smul_left, hv, huv]
      ring
    refine ⟨lineEffect w,line_effect w (mode_sq u v hu hv huv c hc2),?_,?_⟩
    · rw [line_weight, hwu]
      change 1 - ((3+c)/2)^2/6 = (2-c)/4
      nlinarith only [hc2]
    · rw [line_weight, hwv]
      change ((3-c)/2)^2/6 = (2-c)/4
      nlinarith only [hc2]

theorem line_effect_idempotent (w : V) (hw : ⟪w,w⟫ = 6) (x : V) :
    lineEffect w (lineEffect w x) = lineEffect w x := by
    change (⟪w,(⟪w,x⟫/6) • w⟫/6) • w = (⟪w,x⟫/6) • w
    rw [real_inner_smul_right, hw]
    congr 1
    ring

theorem line_effect_symmetric (w x y : V) :
    ⟪x,lineEffect w y⟫ = ⟪lineEffect w x,y⟫ := by
    change ⟪x,(⟪w,y⟫/6) • w⟫ = ⟪(⟪w,x⟫/6) • w,y⟫
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm w x]
    ring

section Packets

open CSR CRing TField TOField TreeR
local notation "Pair" => omegaHaarCompletion_pair

theorem native_packet_self (p : OmegaNode TreeN.zero) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) :
    Pair p (ffPersistentPhasePacket p g n t) (ffPersistentPhasePacket p g n t) = 𝟙+t*t := by
    have hg : ffCycleGram p (ffLateralOut p g) := ff_buffer_arm_gram p g.node g.arity g.out
    have hne : n ≠ TreeN.succ n := fun h =>
        TreeN.lt_irrefl (TreeN.succ n) (h ▸ TreeN.lt_succ_self n)
    unfold ffPersistentPhasePacket
    simp only [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
      hg.1, hg.2 n (TreeN.succ n) hne, hg.2 (TreeN.succ n) n hne.symm,
      CSR.mul_zero, CSR.zero_add, CSR.add_zero, CSR.mul_one]

def normalizedPacket (p : OmegaNode TreeN.zero) (J : OmegaHaarNamedEnergyCompletion p → V)
    (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) : V :=
    (Real.sqrt 2)⁻¹ • J (ffPersistentPhasePacket p g n t)

theorem normalized_native_gram (p : OmegaNode TreeN.zero)
    (J : OmegaHaarNamedEnergyCompletion p → V)
    (hJ : ∀ a b, ⟪J a,J b⟫ = realValue (Pair p a b))
    (g : FFLateralSite) (n : TreeN) :
    let u := normalizedPacket p J g n 𝟙
    let v := normalizedPacket p J g (TreeN.succ n) (-𝟙)
    ⟪u,u⟫ = 1 ∧ ⟪v,v⟫ = 1 ∧ ⟪u,v⟫ = 1/2 := by
    have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    have hInv : (Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹ = 1/2 := by
      rw [← sq, inv_pow, hsq]
      norm_num
    dsimp only [normalizedPacket]
    simp only [real_inner_smul_left, real_inner_smul_right, hJ, native_packet_self,
      ff_stationarity_cross_age, real_add, real_mul, real_neg, real_one]
    simp only [← _root_.mul_assoc, hInv]
    norm_num

theorem cross_age_obstruction (p : OmegaNode TreeN.zero)
    (J : OmegaHaarNamedEnergyCompletion p → V)
    (hJ : ∀ a b, ⟪J a,J b⟫ = realValue (Pair p a b))
    (g : FFLateralSite) (n : TreeN) :
    let u := normalizedPacket p J g n 𝟙
    let v := normalizedPacket p J g (TreeN.succ n) (-𝟙)
    (∀ F : V →ₗ[ℝ] V, IsEffect F →
      2*floorError ≤ 1-weight F u+weight F v ∧
        floorError ≤ max (1-weight F u) (weight F v)) ∧
      ∃ F : V →ₗ[ℝ] V, IsEffect F ∧ 1-weight F u = floorError ∧ weight F v = floorError := by
    dsimp only
    obtain ⟨hu,hv,huv⟩ := normalized_native_gram p J hJ g n
    exact ⟨fun F hF => ⟨effect_error_sum F hF _ _ hu hv huv,
      effect_error_max F hF _ _ hu hv huv⟩, sharp_effect _ _ hu hv huv⟩

end Packets

#print axioms line_effect_idempotent
#print axioms line_effect_symmetric
#print axioms native_packet_self
#print axioms normalized_native_gram
#print axioms cross_age_obstruction

#print axioms effect_error_sum
#print axioms effect_error_max
#print axioms line_effect
#print axioms sharp_effect

end
end CNNAComparison.CrossAgeEffect
