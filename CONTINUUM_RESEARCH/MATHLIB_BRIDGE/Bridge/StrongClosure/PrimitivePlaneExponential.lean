import Bridge.StrongClosure.PrimitiveNormCircle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitivePlaneExponential.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitivePlaneExponential.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open InnerProductSpace NormedSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def planeWedge (u v : E) : E →L[ℝ] E :=
    rankOne ℝ v u - rankOne ℝ u v

theorem planeWedge_apply (u v x : E) :
    planeWedge u v x = (inner ℝ u x) • v - (inner ℝ v x) • u := by
    rfl

theorem planeActionOp_generator {u v : E} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (t : Real.Angle) :
    planeWedge u v * planeActionOp u v t =
        (-t.sin) • (rankOne ℝ u u + rankOne ℝ v v) + t.cos • planeWedge u v := by
    have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
    ext x
    trans planeWedge u v (planeActionOp u v t x)
    · rfl
    rw [planeActionOp_apply, planeWedge_apply, planeAction_u_coord hu huv, planeAction_v_coord hv hvu]
    simp only [add_apply, smul_apply, rankOne_def, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, planeWedge_apply]
    module

theorem planeActionOp_hasDerivAt {u v : E}
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => planeActionOp u v (s : Real.Angle))
        (planeWedge u v * planeActionOp u v (t : Real.Angle)) t := by
    rw [planeActionOp_generator hu hv huv, Real.Angle.sin_coe, Real.Angle.cos_coe]
    have hc := ((Real.hasDerivAt_cos t).sub_const 1).smul_const
        (rankOne ℝ u u + rankOne ℝ v v)
    have hs := (Real.hasDerivAt_sin t).smul_const (planeWedge u v)
    have hd := (hc.const_add (ContinuousLinearMap.id ℝ E)).add hs
    change HasDerivAt
        (((fun s : ℝ => ContinuousLinearMap.id ℝ E +
            (Real.cos s - 1) • (rankOne ℝ u u + rankOne ℝ v v)) +
          fun s : ℝ => Real.sin s • planeWedge u v))
        ((-Real.sin t) • (rankOne ℝ u u + rankOne ℝ v v) +
          Real.cos t • planeWedge u v) t
    simpa only [zero_add] using hd

variable [CompleteSpace E]

theorem exp_planeWedge_eq_planeActionOp {u v : E}
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) (t : ℝ) :
    exp (t • planeWedge u v) = planeActionOp u v (t : Real.Angle) := by
    let J := planeWedge u v
    let F : ℝ → E →L[ℝ] E := fun s => exp (s • (-J)) * planeActionOp u v (s : Real.Angle)
    have hd (s : ℝ) : HasDerivAt F 0 s := by
        have h := (hasDerivAt_exp_smul_const (-J) s).mul (planeActionOp_hasDerivAt hu hv huv s)
        have hz : exp (s • (-J)) * (-J) * planeActionOp u v (s : Real.Angle) +
            exp (s • (-J)) * (J * planeActionOp u v (s : Real.Angle)) = 0 := by
            noncomm_ring
        exact hz ▸ h
    have hF := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
    have h0 : planeActionOp u v ((0 : ℝ) : Real.Angle) = 1 := by
        ext x
        rw [planeActionOp_apply]
        change planeAction u v 0 x = x
        exact planeAction_zero x
    have hprod : exp (t • (-J)) * planeActionOp u v (t : Real.Angle) = 1 := by
        change F t = 1
        rw [hF]
        change exp ((0 : ℝ) • (-J)) * planeActionOp u v ((0 : ℝ) : Real.Angle) = 1
        rw [zero_smul, exp_zero, h0, mul_one]
    have hinv : exp (t • J) * exp (t • (-J)) = 1 := by
        let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
        rw [smul_neg, ← exp_add_of_commute ((Commute.refl (t • J)).neg_right), add_neg_cancel, exp_zero]
    change exp (t • J) = _
    rw [← mul_one (exp (t • J)), ← hprod, ← mul_assoc, hinv, one_mul]

end CNNAComparison.PrimitiveClosure
