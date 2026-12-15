import Bridge.StrongClosure.PrimitiveNormCircle
import Bridge.StrongClosure.PrimitiveNativeComparison
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveNativeNormCircle.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveNativeNormCircle.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "e" => fun o => p3daBinaryMode o []

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {o : N} (ρ : CompatibleWords E o)

noncomputable def primitiveOperators : Set (E →L[ℝ] E) :=
    Set.range (fun w : List OmegaHaarAnchorIndex => (ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap)

theorem native_cut_norm_circle (hd : DenseRange ρ.embed) (a : OmegaHaarAnchorIndex)
    (hl : -1 < inner ℝ (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o))))
    (hh : inner ℝ (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o))) < -(1/2 : ℝ)) :
    ∃ v, inner ℝ v v = 1 ∧ inner ℝ (ρ.embed (e o)) v = 0 ∧
        (∃ t : ℝ, ρ.generator a (ρ.embed (e o)) =
            Real.cos t • ρ.embed (e o) + Real.sin t • v) ∧
        ∀ t : Real.Angle, planeActionOp (ρ.embed (e o)) v t ∈ closure (primitiveOperators ρ) := by
    let u := ρ.embed (e o)
    let f := ρ.generator a
    let A := (ρ.wordEquiv (CompatibleWords.rootMirrorWord o)).toEquiv
    let B := f.toEquiv * A * f.toEquiv⁻¹
    have hu : inner ℝ u u = 1 := ρ.seed_unit
    have hw : inner ℝ (f u) (f u) = 1 := (f.inner_map_map u u).trans hu
    have ha : A ∈ ρ.primitivePerms := ρ.word_perm_mem _
    have hf : f.toEquiv ∈ ρ.primitivePerms := Subgroup.subset_closure ⟨a, rfl⟩
    have hb : B ∈ ρ.primitivePerms :=
        ρ.primitivePerms.mul_mem (ρ.primitivePerms.mul_mem hf ha) (ρ.primitivePerms.inv_mem hf)
    have hAu : ∀ x, A x = unitLineMirror u x := ρ.rootMirrorWord_apply hd
    have hBu (x : E) : B x = unitLineMirror (f u) x := by
        change f (A (f.symm x)) = unitLineMirror (f u) x
        rw [hAu, unitLineMirror, unitLineMirror, map_sub, map_smul, f.apply_symm_apply]
        have h := f.inner_map_map u (f.symm x)
        rw [f.apply_symm_apply] at h
        rw [h]
    obtain ⟨v, t, hv, huv, hc, hwv⟩ :=
        realize_overlap_as_oriented_plane hu hw hl (by linarith)
    have heq : planePermutation u v hu hv huv ((2 * t : ℝ) : Real.Angle) = B * A := by
        ext x
        change planeAction u v ((2 * t : ℝ) : Real.Angle) x = B (A x)
        rw [hBu, hAu, hwv, unitLineMirror_pair_eq_planeAction hu huv]
    have hm : planePermutation u v hu hv huv ((2 * t : ℝ) : Real.Angle) ∈ ρ.primitivePerms :=
        heq ▸ ρ.primitivePerms.mul_mem hb ha
    have hq : ∃ q : ℚ, inner ℝ u (f u) = (q : ℝ) := by
        rcases ρ.native_seed_overlap_cases a with h | h | ⟨q, hq, _, _⟩
        · exact ⟨1, by rw [h]; norm_num⟩
        · exact ⟨-1, by rw [h]; norm_num⟩
        · exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hq
    refine ⟨v, hv, huv, ⟨t, hwv⟩, planeActionOp_circle_in_normClosure u v q
        (hc.trans hq) (hc.symm ▸ hl) (hc.symm ▸ hh) (primitiveOperators ρ) ?_⟩
    intro n
    have hp : planePermutation u v hu hv huv (n • ((2 * t : ℝ) : Real.Angle)) ∈ ρ.primitivePerms := by
        rw [planePermutation_zsmul]
        exact ρ.primitivePerms.zpow_mem hm n
    obtain ⟨w, hw⟩ := (ρ.primitivePerms_iff_finite_word hd _).mp hp
    refine ⟨(ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap, ⟨w, rfl⟩, ?_⟩
    intro x
    exact congrArg (fun p : Equiv.Perm E => p x) hw

end CNNAComparison.PrimitiveClosure
