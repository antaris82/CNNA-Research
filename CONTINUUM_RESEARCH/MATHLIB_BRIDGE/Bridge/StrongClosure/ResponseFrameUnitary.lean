import Bridge.StrongClosure.ResponseFrameUniqueness
import Bridge.StrongClosure.BoundedWedgeExtension
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate ResponseFrameUnitary.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.ResponseFrameUnitary.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open NormedSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem supported_plane_unitary {b : Fin 3 → E} (hb : FrameGram b)
    {i j : Fin 3} (hij : i ≠ j) (t : ℝ) :
    planeActionOp (b i) (b j) (t : Real.Angle) ∈ unitary (E →L[ℝ] E) := by
    have hu : inner ℝ (b i) (b i) = 1 := (hb i i).trans (ite_eq_left rfl)
    have hv : inner ℝ (b j) (b j) = 1 := (hb j j).trans (ite_eq_left rfl)
    have huv : inner ℝ (b i) (b j) = 0 := (hb i j).trans (ite_eq_right hij)
    rw [← exp_planeWedge_eq_planeActionOp hu hv huv]
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    apply exp_mem_unitary_of_mem_skewAdjoint
    apply skewAdjoint.mem_iff.mpr
    rw [star_smul, star_trivial, planeWedge_skew, smul_neg]

theorem supported_so3_is_unitary {b : Fin 3 → E} (hb : FrameGram b)
    (A : Mat3) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    frameMatrixAction b A ∈ unitary (E →L[ℝ] E) :=
    controlled_frameSO3 hb (unitary (E →L[ℝ] E))
        (supported_plane_unitary hb (by decide : (0 : Fin 3) ≠ 1))
        (supported_plane_unitary hb (by decide : (0 : Fin 3) ≠ 2))
        (supported_plane_unitary hb (by decide : (1 : Fin 3) ≠ 2)) A hA

end CNNAComparison.PrimitiveClosure
