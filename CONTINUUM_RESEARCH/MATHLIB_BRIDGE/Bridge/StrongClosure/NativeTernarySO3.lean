import Bridge.StrongClosure.ResponseFrameUniqueness
import Bridge.StrongClosure.PrimitiveActualThreePlane
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate NativeTernarySO3.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.NativeTernarySO3.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless NormedSpace

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "e" => fun o => p3daBinaryMode o []

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]

theorem actual_ternary_supported_so3 {o : N} (ρ : CompatibleWords E o) (hd : DenseRange ρ.embed) :
    ∃ b : Fin 3 → E, b 0 = ρ.embed (e o) ∧ FrameGram b ∧
        ∀ A : Mat3, A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
            frameMatrixAction b A ∈ primitiveControlClosure ρ := by
    obtain ⟨v,z,hv,hz,huv,huz,hvz,h₁,h₂,h₃⟩ := actual_ternary_three_coordinate_controls ρ hd
    let u := ρ.embed (e o)
    let b := responseFrame u v z
    have hb : FrameGram b := responseFrame_gram ρ.seed_unit hv hz huv huz hvz
    refine ⟨b,rfl,hb,?_⟩
    apply controlled_frameSO3 hb
    · intro t
      change planeActionOp u v (t : Real.Angle) ∈ primitiveControlClosure ρ
      rw [← exp_planeWedge_eq_planeActionOp ρ.seed_unit hv huv]
      exact h₁ t
    · intro t
      change planeActionOp u z (t : Real.Angle) ∈ primitiveControlClosure ρ
      rw [← exp_planeWedge_eq_planeActionOp ρ.seed_unit hz huz]
      exact h₂ t
    · intro t
      change planeActionOp v z (t : Real.Angle) ∈ primitiveControlClosure ρ
      rw [← exp_planeWedge_eq_planeActionOp hv hz hvz]
      exact h₃ t

theorem actual_ternary_supported_so3_approx {o : N} (ρ : CompatibleWords E o)
    (hd : DenseRange ρ.embed) :
    ∃ b : Fin 3 → E, b 0 = ρ.embed (e o) ∧ FrameGram b ∧
        ∀ (A : Mat3), A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
          ∀ ε : ℝ, 0 < ε → ∃ w : List OmegaHaarAnchorIndex,
            ‖frameMatrixAction b A - (ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap‖ < ε := by
    obtain ⟨b,hb,hg,H⟩ := actual_ternary_supported_so3 ρ hd
    refine ⟨b,hb,hg,?_⟩
    intro A hA ε hε
    have h : frameMatrixAction b A ∈ closure (primitiveOperators ρ) := H A hA
    obtain ⟨T,⟨w,rfl⟩,hT⟩ := Metric.mem_closure_iff.mp h ε hε
    exact ⟨w, by simpa only [dist_eq_norm, norm_sub_rev] using hT⟩

end CNNAComparison.PrimitiveClosure
