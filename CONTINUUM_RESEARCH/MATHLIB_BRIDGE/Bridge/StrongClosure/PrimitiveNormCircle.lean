import Bridge.StrongClosure.PrimitivePlaneClosure
import Mathlib.Analysis.InnerProductSpace.LinearMap
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveNormCircle.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveNormCircle.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open InnerProductSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def planeActionOp (u v : E) (t : Real.Angle) : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E +
        (t.cos - 1) • (rankOne ℝ u u + rankOne ℝ v v) +
        t.sin • (rankOne ℝ v u - rankOne ℝ u v)

theorem planeActionOp_apply (u v : E) (t : Real.Angle) (x : E) :
    planeActionOp u v t x = planeAction u v t x := by
    simp only [planeActionOp, add_apply, ContinuousLinearMap.id_apply,
        smul_apply, sub_apply,
        rankOne_def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, planeAction]
    module

theorem planeActionOp_continuous (u v : E) : Continuous (planeActionOp u v) := by
    unfold planeActionOp
    exact (continuous_const.add
        ((Real.Angle.continuous_cos.sub continuous_const).smul continuous_const)).add
        (Real.Angle.continuous_sin.smul continuous_const)

theorem planeActionOp_circle_in_normClosure (u v : E) {t : ℝ} (q : ℚ)
    (hq : Real.cos t = (q : ℝ)) (hl : -1 < Real.cos t) (ht : Real.cos t < -(1/2 : ℝ))
    (W : Set (E →L[ℝ] E))
    (hword : ∀ n : ℤ, ∃ A ∈ W, ∀ x : E, A x = planeAction u v (n • ((2 * t : ℝ) : Real.Angle)) x) :
    ∀ a : Real.Angle, planeActionOp u v a ∈ closure W := by
    apply primitive_angle_circle_of_closed isClosed_closure (planeActionOp_continuous u v) q hq hl ht
    intro n
    obtain ⟨A, hA, he⟩ := hword n
    have h : planeActionOp u v (n • ((2 * t : ℝ) : Real.Angle)) = A := by
        ext x
        rw [planeActionOp_apply, he]
    exact h ▸ subset_closure hA

end CNNAComparison.PrimitiveClosure
