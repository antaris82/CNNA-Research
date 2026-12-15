import Mathlib.NumberTheory.Niven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveCircleDensity.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveCircleDensity.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.PrimitiveClosure

theorem irrational_angle_ratio_of_overlap {t : ℝ} (q : ℚ)
    (hq : Real.cos t = (q : ℝ)) (hl : -1 < Real.cos t)
    (hu : Real.cos t < -(1/2 : ℝ)) : Irrational (t / Real.pi) := by
    by_contra hn
    obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hn
    have ht : t = (r : ℝ) * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hr
    have h := niven ⟨r, ht⟩ ⟨q, hq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h <;> linarith

theorem dense_primitive_angle_powers {t : ℝ} (q : ℚ)
    (hq : Real.cos t = (q : ℝ)) (hl : -1 < Real.cos t)
    (hu : Real.cos t < -(1/2 : ℝ)) :
    DenseRange (fun n : ℤ => n • ((2 * t : ℝ) : Real.Angle)) := by
    change DenseRange (fun n : ℤ => n • ((2 * t : ℝ) : AddCircle (2 * Real.pi)))
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact irrational_angle_ratio_of_overlap q hq hl hu

theorem primitive_angle_circle_of_closed
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {f : Real.Angle → X} (hf : Continuous f) {t : ℝ} (q : ℚ)
    (hq : Real.cos t = (q : ℝ)) (hl : -1 < Real.cos t)
    (hu : Real.cos t < -(1/2 : ℝ))
    (hword : ∀ n : ℤ, f (n • ((2 * t : ℝ) : Real.Angle)) ∈ K) :
    ∀ a : Real.Angle, f a ∈ K := by
    intro a
    have hd := dense_primitive_angle_powers q hq hl hu
    have hr : Set.range (fun n : ℤ => n • ((2 * t : ℝ) : Real.Angle)) ⊆ f ⁻¹' K := by
        rintro _ ⟨n, rfl⟩
        exact hword n
    have hh := closure_minimal hr (hK.preimage hf)
    exact hh (hd a)

theorem ternary_seed_angle_powers :
    DenseRange (fun n : ℤ => n • ((2 * Real.arccos (-(3/4 : ℝ)) : ℝ) : Real.Angle)) := by
    have hc : Real.cos (Real.arccos (-(3/4 : ℝ))) = -(3/4 : ℝ) :=
        Real.cos_arccos (by norm_num) (by norm_num)
    exact dense_primitive_angle_powers (-3/4) (by rw [hc]; norm_num)
        (by rw [hc]; norm_num) (by rw [hc]; norm_num)

end CNNAComparison.PrimitiveClosure
