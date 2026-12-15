import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitivePlaneAction.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitivePlaneAction.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def unitLineMirror (u x : E) : E :=
    (2 * inner ℝ u x) • u - x

noncomputable def planeAction (u v : E) (t : Real.Angle) (x : E) : E :=
    x + ((t.cos - 1) * inner ℝ u x - t.sin * inner ℝ v x) • u
      + (t.sin * inner ℝ u x + (t.cos - 1) * inner ℝ v x) • v

variable {u v : E}

theorem planeAction_u_coord (hu : inner ℝ u u = 1) (huv : inner ℝ u v = 0)
    (t : Real.Angle) (x : E) :
    inner ℝ u (planeAction u v t x) =
        t.cos * inner ℝ u x - t.sin * inner ℝ v x := by
    simp only [planeAction, inner_add_right, real_inner_smul_right, hu, huv]
    ring

theorem planeAction_v_coord (hv : inner ℝ v v = 1) (hvu : inner ℝ v u = 0)
    (t : Real.Angle) (x : E) :
    inner ℝ v (planeAction u v t x) =
        t.sin * inner ℝ u x + t.cos * inner ℝ v x := by
    simp only [planeAction, inner_add_right, real_inner_smul_right, hv, hvu]
    ring

theorem planeAction_apply_of_orthogonal (t : Real.Angle) {x : E}
    (hu : inner ℝ u x = 0) (hv : inner ℝ v x = 0) : planeAction u v t x = x := by
    simp only [planeAction, hu, hv, mul_zero, sub_zero, add_zero, zero_smul]

theorem planeAction_zero (x : E) : planeAction u v 0 x = x := by
    simp only [planeAction, Real.Angle.cos_zero, Real.Angle.sin_zero, sub_self,
        zero_mul, add_zero, zero_smul]

theorem planeAction_add (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (t s : Real.Angle) (x : E) :
    planeAction u v (t + s) x = planeAction u v t (planeAction u v s x) := by
    have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
    simp only [planeAction, inner_add_right, real_inner_smul_right,
        hu, hv, huv, hvu, Real.Angle.cos_add, Real.Angle.sin_add]
    module

theorem planeAction_continuous (u v : E) :
    Continuous (fun t : Real.Angle => (planeAction u v t : E → E)) := by
    apply continuous_pi
    intro x
    unfold planeAction
    have hc := Real.Angle.continuous_cos
    have hs := Real.Angle.continuous_sin
    have h₁ : Continuous (fun t : Real.Angle =>
        (t.cos - 1) * inner ℝ u x - t.sin * inner ℝ v x) :=
        ((hc.sub continuous_const).mul continuous_const).sub (hs.mul continuous_const)
    have h₂ : Continuous (fun t : Real.Angle =>
        t.sin * inner ℝ u x + (t.cos - 1) * inner ℝ v x) :=
        (hs.mul continuous_const).add ((hc.sub continuous_const).mul continuous_const)
    exact (continuous_const.add (h₁.smul continuous_const)).add
        (h₂.smul continuous_const)

theorem unitLineMirror_pair_eq_planeAction
    (hu : inner ℝ u u = 1) (huv : inner ℝ u v = 0)
    (t : ℝ) (x : E) :
    unitLineMirror (Real.cos t • u + Real.sin t • v) (unitLineMirror u x) =
        planeAction u v ((2 * t : ℝ) : Real.Angle) x := by
    have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
    simp only [unitLineMirror, planeAction, Real.Angle.cos_coe, Real.Angle.sin_coe,
        inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hu, hvu, mul_one, mul_zero,
        Real.cos_two_mul, Real.sin_two_mul]
    have ha := congrArg (fun z : ℝ => z * inner ℝ u x) (Real.cos_sq_add_sin_sq t)
    have hb := congrArg (fun z : ℝ => z * inner ℝ v x) (Real.cos_sq_add_sin_sq t)
    match_scalars <;> first | ring1 | nlinarith [ha, hb]

end CNNAComparison.PrimitiveClosure
