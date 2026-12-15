import Bridge.StrongClosure.PrimitiveNativeNormCircle
import Bridge.StrongClosure.BoundedWedgeExtension
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveControlClosure.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveControlClosure.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless NormedSpace

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "e" => fun o => p3daBinaryMode o []

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {o : N} (ρ : CompatibleWords E o)

theorem wordEquiv_append_apply (v w : List OmegaHaarAnchorIndex) (x : E) :
    ρ.wordEquiv (v ++ w) x = ρ.wordEquiv w (ρ.wordEquiv v x) := by
    induction v generalizing x with
    | nil => rfl
    | cons a v h =>
        exact h (ρ.generator a x)

noncomputable def primitiveOperatorMonoid : Submonoid (E →L[ℝ] E) where
    carrier := primitiveOperators ρ
    one_mem' := ⟨[], rfl⟩
    mul_mem' := by
        rintro _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
        refine ⟨v ++ w, ?_⟩
        ext x
        exact wordEquiv_append_apply ρ v w x

noncomputable def primitiveControlClosure : Submonoid (E →L[ℝ] E) :=
    (primitiveOperatorMonoid ρ).topologicalClosure

theorem primitiveControlClosure_closed : IsClosed (primitiveControlClosure ρ : Set (E →L[ℝ] E)) :=
    (primitiveOperatorMonoid ρ).isClosed_topologicalClosure

variable [CompleteSpace E]

theorem native_cut_exponential_control (hd : DenseRange ρ.embed) (a : OmegaHaarAnchorIndex)
    (hl : -1 < inner ℝ (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o))))
    (hh : inner ℝ (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o))) < -(1/2 : ℝ)) :
    ∃ v, inner ℝ v v = 1 ∧ inner ℝ (ρ.embed (e o)) v = 0 ∧
        (∃ t : ℝ, ρ.generator a (ρ.embed (e o)) =
            Real.cos t • ρ.embed (e o) + Real.sin t • v) ∧
        ExpControlled (primitiveControlClosure ρ) (planeWedge (ρ.embed (e o)) v) := by
    obtain ⟨v, hv, huv, hangle, hc⟩ := native_cut_norm_circle ρ hd a hl hh
    refine ⟨v, hv, huv, hangle, fun t => ?_⟩
    rw [exp_planeWedge_eq_planeActionOp ρ.seed_unit hv huv]
    exact hc (t : Real.Angle)

end CNNAComparison.PrimitiveClosure
