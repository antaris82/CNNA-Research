import Bridge.StrongClosure.ResponseEulerFactor
import Bridge.StrongClosure.PrimitiveNormCircle
import Mathlib.LinearAlgebra.UnitaryGroup
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate ResponseFrameLift.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.ResponseFrameLift.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open InnerProductSpace
open scoped Matrix

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def FrameGram (b : Fin 3 → E) : Prop :=
    ∀ i j, inner ℝ (b i) (b j) = if i = j then 1 else 0

noncomputable def responseFrame (u v z : E) : Fin 3 → E := ![u,v,z]

theorem responseFrame_gram {u v z : E}
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (hz : inner ℝ z z = 1)
    (huv : inner ℝ u v = 0) (huz : inner ℝ u z = 0) (hvz : inner ℝ v z = 0) :
    FrameGram (responseFrame u v z) := by
    have hvu := (real_inner_comm u v).trans huv
    have hzu := (real_inner_comm u z).trans huz
    have hzv := (real_inner_comm v z).trans hvz
    intro i j
    fin_cases i <;> fin_cases j <;>
        first
        | exact hu
        | exact hv
        | exact hz
        | exact huv
        | exact huz
        | exact hvz
        | exact hvu
        | exact hzu
        | exact hzv

noncomputable def frameCoordinates (b : Fin 3 → E) (x : E) : Fin 3 → ℝ :=
    fun i => inner ℝ (b i) x

noncomputable def frameSynthesis (b : Fin 3 → E) : (Fin 3 → ℝ) →ₗ[ℝ] E where
    toFun a := ∑ i, a i • b i
    map_add' a d := by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' c a := by
        simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum, RingHom.id_apply]

theorem frameCoordinates_synthesis {b : Fin 3 → E} (hb : FrameGram b) (a : Fin 3 → ℝ) :
    frameCoordinates b (frameSynthesis b a) = a := by
    funext j
    change inner ℝ (b j) (∑ i, a i • b i) = a j
    unfold FrameGram at hb
    simp only [inner_sum, real_inner_smul_right, hb, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      exact ite_eq_right hi.symm
    · simp

theorem frameCoordinates_basis {b : Fin 3 → E} (hb : FrameGram b) (j : Fin 3) :
    frameCoordinates b (b j) = Pi.single j 1 := by
    funext i
    change inner ℝ (b i) (b j) = (Pi.single j 1 : Fin 3 → ℝ) i
    rw [hb]
    by_cases h : i = j
    · subst j
      simp
    · simp only [ite_eq_right h, Pi.single_eq_of_ne h]

noncomputable def frameMatrixAction (b : Fin 3 → E) (A : Mat3) : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + ∑ i, ∑ j, (A - 1) i j • rankOne ℝ (b i) (b j)

theorem frameMatrixAction_apply (b : Fin 3 → E) (A : Mat3) (x : E) :
    frameMatrixAction b A x = x + frameSynthesis b (A *ᵥ frameCoordinates b x - frameCoordinates b x) := by
    unfold frameMatrixAction
    rw [add_apply, ContinuousLinearMap.id_apply]
    apply congrArg (fun y : E => x+y)
    rw [← show (A - 1) *ᵥ frameCoordinates b x =
        A *ᵥ frameCoordinates b x - frameCoordinates b x by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
    simp only [sum_apply, smul_apply, rankOne_apply, smul_smul]
    change (∑ i, ∑ j, ((A - 1) i j * inner ℝ (b j) x) • b i) =
        ∑ i, ((A - 1) *ᵥ frameCoordinates b x) i • b i
    simp only [Matrix.mulVec, dotProduct, frameCoordinates, Finset.sum_smul]

theorem frameMatrixAction_coordinates {b : Fin 3 → E} (hb : FrameGram b) (A : Mat3) (x : E) :
    frameCoordinates b (frameMatrixAction b A x) = A *ᵥ frameCoordinates b x := by
    rw [frameMatrixAction_apply]
    funext i
    rw [frameCoordinates, inner_add_right]
    change frameCoordinates b x i +
        frameCoordinates b (frameSynthesis b (A *ᵥ frameCoordinates b x - frameCoordinates b x)) i = _
    rw [frameCoordinates_synthesis hb, Pi.sub_apply]
    abel

theorem frameMatrixAction_mul {b : Fin 3 → E} (hb : FrameGram b) (A B : Mat3) :
    frameMatrixAction b (A * B) = frameMatrixAction b A * frameMatrixAction b B := by
    ext x
    change frameMatrixAction b (A * B) x = frameMatrixAction b A (frameMatrixAction b B x)
    rw [frameMatrixAction_apply b (A * B), frameMatrixAction_apply b A,
        frameMatrixAction_coordinates hb, frameMatrixAction_apply b B, ← Matrix.mulVec_mulVec,
        map_sub, map_sub, map_sub]
    abel

theorem frameMatrixAction_fixes_orthogonal (b : Fin 3 → E) (A : Mat3) {x : E}
    (hx : ∀ i, inner ℝ (b i) x = 0) : frameMatrixAction b A x = x := by
    have h : frameCoordinates b x = 0 := funext hx
    rw [frameMatrixAction_apply, h, Matrix.mulVec_zero, sub_zero, map_zero, add_zero]

theorem frameMatrixAction_on_frame {b : Fin 3 → E} (hb : FrameGram b)
    (A : Mat3) (j : Fin 3) : frameMatrixAction b A (b j) = ∑ i, A i j • b i := by
    rw [frameMatrixAction_apply, map_sub]
    rw [frameCoordinates_basis hb, Matrix.mulVec_single_one]
    have hs : frameSynthesis b (Pi.single j 1) = b j := by
        change (∑ i, (Pi.single j 1 : Fin 3 → ℝ) i • b i) = _
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, zero_smul]
        · simp
    rw [hs]
    change b j + ((∑ i, A i j • b i) - b j) = _
    abel

theorem frameMatrixAction_givens01 (b : Fin 3 → E) (t : ℝ) :
    frameMatrixAction b (givens01 (Real.cos t) (Real.sin t)) =
        planeActionOp (b 0) (b 1) (t : Real.Angle) := by
    ext x
    rw [frameMatrixAction_apply, planeActionOp_apply]
    simp [frameSynthesis, frameCoordinates, planeAction, Matrix.vecHead, Matrix.vecTail, dotProduct,
        Fin.sum_univ_three, givens01]
    module

theorem frameMatrixAction_givens02 (b : Fin 3 → E) (t : ℝ) :
    frameMatrixAction b (givens02 (Real.cos t) (Real.sin t)) =
        planeActionOp (b 0) (b 2) (t : Real.Angle) := by
    ext x
    rw [frameMatrixAction_apply, planeActionOp_apply]
    simp [frameSynthesis, frameCoordinates, planeAction, Matrix.vecHead, Matrix.vecTail, dotProduct,
        Fin.sum_univ_three, givens02]
    module

theorem frameMatrixAction_givens12 (b : Fin 3 → E) (t : ℝ) :
    frameMatrixAction b (givens12 (Real.cos t) (Real.sin t)) =
        planeActionOp (b 1) (b 2) (t : Real.Angle) := by
    ext x
    rw [frameMatrixAction_apply, planeActionOp_apply]
    simp [frameSynthesis, frameCoordinates, planeAction, Matrix.vecHead, Matrix.vecTail, dotProduct,
        Fin.sum_univ_three, givens12]
    module

theorem controlled_frameSO3 {b : Fin 3 → E} (hb : FrameGram b)
    (M : Submonoid (E →L[ℝ] E))
    (h01 : ∀ t : ℝ, planeActionOp (b 0) (b 1) (t : Real.Angle) ∈ M)
    (h02 : ∀ t : ℝ, planeActionOp (b 0) (b 2) (t : Real.Angle) ∈ M)
    (h12 : ∀ t : ℝ, planeActionOp (b 1) (b 2) (t : Real.Angle) ∈ M)
    (A : Mat3) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    frameMatrixAction b A ∈ M := by
    obtain ⟨hO, hD⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hA
    have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hO
    obtain ⟨i,j,k,heq⟩ := so3_angle_factor A h hD
    rw [heq, frameMatrixAction_mul hb, frameMatrixAction_mul hb,
        frameMatrixAction_givens01, frameMatrixAction_givens02, frameMatrixAction_givens12]
    exact M.mul_mem (M.mul_mem (h01 i) (h02 j)) (h12 k)

end CNNAComparison.PrimitiveClosure
