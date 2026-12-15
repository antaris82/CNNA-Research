import Bridge.StrongClosure.ResponseFrameLift
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate ResponseFrameUniqueness.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.ResponseFrameUniqueness.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped Matrix

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem frameMatrixAction_injective {b : Fin 3 → E} (hb : FrameGram b) :
    Function.Injective (frameMatrixAction b) := by
    intro A B he
    ext i j
    have H := congrArg (fun T : E →L[ℝ] E => frameCoordinates b (T (b j)) i) he
    rw [frameMatrixAction_coordinates hb, frameMatrixAction_coordinates hb,
        frameCoordinates_basis hb, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at H
    exact H

theorem frameMatrixAction_one (b : Fin 3 → E) :
    frameMatrixAction b 1 = 1 := by
    ext x
    rw [frameMatrixAction_apply, Matrix.one_mulVec, sub_self, map_zero, add_zero]
    rfl

theorem supported_matrixAction_unique {b : Fin 3 → E} (hb : FrameGram b)
    (A : Mat3) (T : E →L[ℝ] E)
    (hcol : ∀ j, T (b j) = ∑ i, A i j • b i)
    (hfix : ∀ x, (∀ i, inner ℝ (b i) x = 0) → T x = x) :
    T = frameMatrixAction b A := by
    ext x
    let a := frameCoordinates b x
    let p := frameSynthesis b a
    let r := x - p
    have hp : frameCoordinates b p = a := frameCoordinates_synthesis hb a
    have hr (i : Fin 3) : inner ℝ (b i) r = 0 := by
        change inner ℝ (b i) (x - p) = 0
        rw [inner_sub_right]
        change a i - frameCoordinates b p i = 0
        rw [hp, sub_self]
    have hc : T p = frameMatrixAction b A p := by
        change T (∑ i, a i • b i) = frameMatrixAction b A (∑ i, a i • b i)
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, map_smul, hcol, frameMatrixAction_on_frame hb]
    have hx : p+r=x := add_sub_cancel p x
    calc
        T x = T p + T r := by rw [← map_add, hx]
        _ = frameMatrixAction b A p + frameMatrixAction b A r := by
            rw [hc, hfix r hr, frameMatrixAction_fixes_orthogonal b A hr]
        _ = frameMatrixAction b A x := by rw [← map_add, hx]

end CNNAComparison.PrimitiveClosure
