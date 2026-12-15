import Bridge.StrongClosure.ResponseMirrorPairControl
import Bridge.StrongClosure.PrimitiveStrongTopology
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate NativeStrongClosureLower.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.NativeStrongClosureLower.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
variable {o : N} (ρ : CompatibleWords E o)

noncomputable def normControlledUnitaryGroup (M : Submonoid (E →L[ℝ] E)) :
    Subgroup (E ≃ₗᵢ[ℝ] E) where
    carrier := {g | (g : E →L[ℝ] E) ∈ M ∧ (g.symm : E →L[ℝ] E) ∈ M}
    one_mem' := ⟨M.one_mem,M.one_mem⟩
    mul_mem' {a b} ha hb := by
        change ((a : E →L[ℝ] E) * (b : E →L[ℝ] E)) ∈ M ∧
            ((b.symm : E →L[ℝ] E) * (a.symm : E →L[ℝ] E)) ∈ M
        exact ⟨M.mul_mem ha.1 hb.1, M.mul_mem hb.2 ha.2⟩
    inv_mem' {a} h := ⟨h.2,h.1⟩

omit [Nontrivial E] in
theorem normalMirrorPair_mem_normControlledUnitaryGroup (M : Submonoid (E →L[ℝ] E))
    (hM : ∀ x y, ExpControlled M (planeWedge x y)) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    normalMirror a * normalMirror b ∈ normControlledUnitaryGroup M := by
    refine ⟨normalMirror_arbitrary_pair_control M hM hb ha,?_⟩
    change (((normalMirror a * normalMirror b)⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) ∈ M
    rw [mul_inv_rev]
    unfold normalMirror
    rw [Submodule.reflection_inv, Submodule.reflection_inv]
    exact normalMirror_arbitrary_pair_control M hM ha hb

theorem primitive_strong_lower_of_total (hd : DenseRange ρ.embed)
    (ht : primitiveClosedSpan ρ = ⊤) (hinf : ¬FiniteDimensional ℝ E)
    (T : E →ₗᵢ[ℝ] E) (s : Finset E) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : List OmegaHaarAnchorIndex, ∀ x ∈ s, dist (ρ.wordEquiv w x) (T x) < ε := by
    let M := primitiveControlClosure ρ
    let G := normControlledUnitaryGroup M
    have hcontrol : ∀ x y, ExpControlled M (planeWedge x y) :=
        all_wedges_of_native_orbit_total ρ hd ht
    have hG : ∀ a b : E, a ≠ 0 → b ≠ 0 → normalMirror a * normalMirror b ∈ G :=
        fun _ _ ha hb => normalMirrorPair_mem_normControlledUnitaryGroup M hcontrol ha hb
    obtain ⟨g,hg⟩ := exact_probe_match_from_reflectionPairs hinf G hG T s
    let K := 1 + ∑ x ∈ s, ‖x‖
    have hK : 0 < K := by
        have h : 0 ≤ ∑ x ∈ s, ‖x‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        change 0 < 1 + ∑ x ∈ s, ‖x‖
        linarith
    have hc : (g.1 : E →L[ℝ] E) ∈ closure (primitiveOperators ρ) := g.2.1
    obtain ⟨U,⟨w,rfl⟩,hU⟩ := Metric.mem_closure_iff.mp hc (ε/K) (div_pos hε hK)
    have hN : ‖(ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap - (g.1 : E →L[ℝ] E)‖ < ε/K := by
        rw [← dist_eq_norm, dist_comm]
        exact hU
    refine ⟨w,?_⟩
    intro x hx
    have h₀ : ‖x‖ ≤ K := by
        have h := Finset.single_le_sum (fun y (_ : y ∈ s) => norm_nonneg y) hx
        change ‖x‖ ≤ 1 + ∑ y ∈ s, ‖y‖
        linarith
    have hL := ((ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap - (g.1 : E →L[ℝ] E)).le_opNorm x
    have hb :
        ‖(ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap - (g.1 : E →L[ℝ] E)‖ * ‖x‖ < ε := by
        calc
            _ ≤ ‖(ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap - (g.1 : E →L[ℝ] E)‖ * K :=
                mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)
            _ < ε := (lt_div_iff₀ hK).mp hN
    rw [← hg x hx, dist_eq_norm]
    exact hL.trans_lt hb

theorem primitive_strongStar_lower_of_total (hd : DenseRange ρ.embed)
    (ht : primitiveClosedSpan ρ = ⊤) (hinf : ¬FiniteDimensional ℝ E)
    (T : E ≃ₗᵢ[ℝ] E) (s t : Finset E) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : List OmegaHaarAnchorIndex,
        (∀ x ∈ s, dist (ρ.wordEquiv w x) (T x) < ε) ∧
        (∀ x ∈ t, dist ((ρ.wordEquiv w).symm x) (T.symm x) < ε) := by
    classical
    obtain ⟨w,hw⟩ := primitive_strong_lower_of_total ρ hd ht hinf T.toLinearIsometry
        (s ∪ t.image T.symm) ε hε
    refine ⟨w, fun x hx => hw x (Finset.mem_union_left _ hx), ?_⟩
    intro x hx
    rw [dist_inverse_probe_eq]
    have h := hw (T.symm x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    simpa only [LinearIsometryEquiv.coe_toLinearIsometry, T.apply_symm_apply] using h

end CNNAComparison.PrimitiveClosure
