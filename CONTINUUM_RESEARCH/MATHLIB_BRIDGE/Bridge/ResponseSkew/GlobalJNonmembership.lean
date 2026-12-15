import Bridge.ResponseSkew.FiniteResponseSkew
import Phase3_0054.GlobalProjectorMap
-- CL-21a (claim 1640e28ba357487a8029cfb0097d10e7): accepted candidate GlobalJNonmembership.lean, body verbatim; integrated as comparison module Bridge.ResponseSkew.GlobalJNonmembership.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped InnerProductSpace
open LocalStar LocalStar.Rootless Energy

namespace CNNAComparison
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {p : OmegaNode TreeN.zero}
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "A" => V →L[ℝ] V

theorem globalJ_native_even_to_odd (b : TreeN) (c : Child (r248Arity b))
    (σ : R248Word b) (n : TreeN) :
    p3bdGlobalJ p b c σ (p3fUnitIncrement p b (c::σ) (p3gTwice n)) =
      p3fUnitIncrement p b (c::σ) (TreeN.succ (p3gTwice n)) := by
    rw [← p3i_pair_unit_realize p b c σ (p3gTwice n)]
    unfold p3bdGlobalJ
    rw [p3bd_component_retract, p3i_pair_unit_J_odd, p3i_pair_unit_realize]

theorem globalJ_real_star (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (J : A) (hJ : ∀ x, J (ρ x) = ρ (p3bdGlobalJ p b c σ x)) :
    star J = -J := by
    apply finiteResponse_adjoint_of_native_pair ρ h.dense
    intro x y
    change ⟪J (ρ x),ρ y⟫_ℝ = ⟪ρ x,-J (ρ y)⟫_ℝ
    rw [hJ, hJ, inner_neg_right, ← h.pair, ← h.pair, p3bd_global_J_skew, real_neg]

private theorem count_twice (n : TreeN) : count (p3gTwice n) = 2 * count n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change count (p3gTwice n)+1+1 = 2*(count n+1)
        omega

omit [CompleteSpace V] in
private theorem finite_increment_orthonormal (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    {m : ℕ} (f : Fin m → TreeN) (hf : Function.Injective f) :
    Orthonormal ℝ (fun i => ρ (p3fUnitIncrement p b (c::σ) (f i))) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← h.pair]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, p3f_unit_increment_self, real_one]
    · rw [ite_eq_right hij, p3f_unit_increment_pair_distinct p b _ _ _ (fun h => hij (hf h)),
        real_zero]

omit [CompleteSpace V] in
private theorem orthonormal_span_isometry {m : ℕ} (v : Fin m → V) (J : A)
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ (fun i => J (v i))) :
    ∀ x ∈ Submodule.span ℝ (Set.range v), ‖J x‖ = ‖x‖ := by
    let S := Submodule.span ℝ (Set.range v)
    have hpair : ∀ i j, ⟪J (v i),J (v j)⟫_ℝ = ⟪v i,v j⟫_ℝ := by
        intro i j
        exact ((orthonormal_iff_ite.mp hw) i j).trans (((orthonormal_iff_ite.mp hv) i j).symm)
    have step (i : Fin m) (y : V) (hy : y ∈ S) : ⟪J (v i),J y⟫_ℝ = ⟪v i,y⟫_ℝ := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j,rfl⟩; exact hpair i j
        · rw [map_zero, inner_zero_right, inner_zero_right]
        · intro a b _ _ ha hb; rw [map_add, inner_add_right, inner_add_right, ha, hb]
        · intro r a _ ha; rw [map_smul, inner_smul_right, inner_smul_right, ha]
    have both (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
        ⟪J x,J y⟫_ℝ = ⟪x,y⟫_ℝ := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i,rfl⟩; exact step i y hy
        · rw [map_zero, inner_zero_left, inner_zero_left]
        · intro a b _ _ ha hb; rw [map_add, inner_add_left, inner_add_left, ha, hb]
        · intro r a _ ha; rw [map_smul, real_inner_smul_left, real_inner_smul_left, ha]
    intro x hx
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, both x hx x hx]

omit [CompleteSpace V] in
private theorem has_large_isometric_bank (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (J : A) (hJ : ∀ x, J (ρ x) = ρ (p3bdGlobalJ p b c σ x)) (m : ℕ) :
    ∃ E : Submodule ℝ V, Module.finrank ℝ E = m ∧ ∀ x ∈ E, ‖J x‖ = ‖x‖ := by
    let ev : Fin m → TreeN := fun i => p3gTwice (path i.val)
    let od : Fin m → TreeN := fun i => TreeN.succ (ev i)
    have he : Function.Injective ev := by
        intro i j hij
        have hh := congrArg count hij
        change count (p3gTwice (path i.val)) = count (p3gTwice (path j.val)) at hh
        rw [count_twice, count_twice, count_path, count_path] at hh
        exact Fin.ext (by omega)
    have ho : Function.Injective od := by
        intro i j hij
        have hh := congrArg count hij
        change count (ev i)+1 = count (ev j)+1 at hh
        apply he
        rw [← path_count (ev i), ← path_count (ev j), Nat.add_right_cancel hh]
    let v := fun i => ρ (p3fUnitIncrement p b (c::σ) (ev i))
    have hv := finite_increment_orthonormal ρ P h b c σ ev he
    have hw : Orthonormal ℝ (fun i => J (v i)) := by
        have hw' := finite_increment_orthonormal ρ P h b c σ od ho
        convert hw' using 1
        funext i
        change J (ρ (p3fUnitIncrement p b (c::σ) (p3gTwice (path i.val)))) = _
        rw [hJ, globalJ_native_even_to_odd]
    refine ⟨Submodule.span ℝ (Set.range v), ?_, orthonormal_span_isometry v J hv hw⟩
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]

theorem globalJ_distance_finiteResponse (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (J : A) (hJ : ∀ x, J (ρ x) = ρ (p3bdGlobalJ p b c σ x))
    (L : List OmegaHaarAnchorIndex) (f : A) (hf : f ∈ finiteResponseAlgebra P L) :
    1 ≤ ‖J-f‖ := by
    obtain ⟨S, hfin, _, hh⟩ := finiteResponse_common_skew_range ρ P h L
    let : Module.Finite ℝ S := hfin
    obtain ⟨E, hdim, hi⟩ := has_large_isometric_bank ρ P h b c σ J hJ (Module.finrank ℝ S+1)
    have hJs := globalJ_real_star ρ P h b c σ J hJ
    by_contra! hsmall
    let G : E →ₗ[ℝ] S := ((f-star f).toLinearMap.comp E.subtype).codRestrict S
      (fun x => hh f hf ⟨x.1,rfl⟩)
    have hinj : Function.Injective G := by
        intro u v huv
        let z := u-v
        have hzero : G z = 0 := by
            change G (u-v) = 0
            rw [map_sub, huv, sub_self]
        have he : f (z : V) = star f (z : V) := by
            have hz := congrArg Subtype.val hzero
            exact sub_eq_zero.mp hz
        have hh' : (J-f) (z : V) - star (J-f) (z : V) = (2:ℝ) • J (z : V) := by
            rw [star_sub, hJs]
            change J (z : V) - f (z : V) - (-J (z : V) - star f (z : V)) = _
            rw [← he, two_smul]
            abel
        have hn := norm_sub_le ((J-f) (z : V)) (star (J-f) (z : V))
        rw [hh', norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), hi _ z.2] at hn
        have hk := (ContinuousLinearMap.le_opNorm (J-f) (z : V))
        have hk' := (ContinuousLinearMap.le_opNorm (star (J-f)) (z : V))
        rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map] at hk'
        change ‖star (J-f) (z : V)‖ ≤ ‖J-f‖ * ‖(z : V)‖ at hk'
        have hzz : z = 0 := by
            by_contra hne
            have hpos : 0 < ‖(z : V)‖ := norm_pos_iff.mpr (fun hz => hne (Subtype.ext hz))
            have hless := mul_lt_mul_of_pos_right hsmall hpos
            linarith
        exact sub_eq_zero.mp hzz
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hdim] at hrank
    omega

theorem globalJ_opNorm_eq_one (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (J : A) (hJ : ∀ x, J (ρ x) = ρ (p3bdGlobalJ p b c σ x)) : ‖J‖ = 1 := by
    have hl := globalJ_distance_finiteResponse ρ P h b c σ J hJ []
      (0 : A) ((finiteResponseAlgebra P []).zero_mem)
    rw [sub_zero] at hl
    apply le_antisymm ?_ hl
    apply ContinuousLinearMap.opNorm_le_bound J (by norm_num)
    intro x
    rw [one_mul]
    apply h.dense.induction_on (p := fun v => ‖J v‖ ≤ ‖v‖) x
      (isClosed_le (continuous_norm.comp J.continuous) continuous_norm)
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ, ← h.pair, ← h.pair]
    let B := omegaHaarCompletion_pair p
    let pj := p3bdProjector p b c σ
    let j := p3bdGlobalJ p b c σ
    have hjp : B (j u) (j u) = B u (pj u) := by
        dsimp only [j,pj,B]
        rw [p3bd_global_J_skew, p3bd_global_J_square, omegaHaarCompletion_pair_neg_right, CRing.neg_neg]
    have hpp := p3bd_projector_selfAdjoint p b c σ u (pj u)
    change B (pj u) (pj u) = B u (pj (pj u)) at hpp
    rw [show pj (pj u) = pj u from p3bd_projector_idem p b c σ u] at hpp
    change realValue (B (j u) (j u)) ≤ realValue (B u u)
    rw [hjp, ← hpp]
    have hs := congrArg realValue (p3bd_projector_energy p b c σ u)
    rw [real_add] at hs
    have hn := (real_le _ _).mp (omegaHaarCompletion_pair_nonneg p
      (omegaHaarCompletion_difference p u (pj u)))
    rw [real_zero] at hn
    linarith

theorem globalJ_not_finiteResponse (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (J : A) (hJ : ∀ x, J (ρ x) = ρ (p3bdGlobalJ p b c σ x))
    (L : List OmegaHaarAnchorIndex) : J ∉ finiteResponseAlgebra P L := by
    intro hj
    have bad := globalJ_distance_finiteResponse ρ P h b c σ J hJ L J hj
    rw [sub_self, norm_zero] at bad
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) bad

theorem globalJ_not_normClosure (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (J : A) (hJ : ∀ x, J (ρ x) = ρ (p3bdGlobalJ p b c σ x)) :
    J ∉ closure {f : A | ∃ L, f ∈ finiteResponseAlgebra P L} := by
    have hs : IsClosed {f : A | 1 ≤ ‖J-f‖} :=
      isClosed_le continuous_const (continuous_const.sub continuous_id).norm
    have hh := hs.closure_subset_iff.mpr (show {f : A | ∃ L, f ∈ finiteResponseAlgebra P L} ⊆ _ from by
      rintro f ⟨L,hf⟩
      exact globalJ_distance_finiteResponse ρ P h b c σ J hJ L f hf)
    intro hj
    have bad : 1 ≤ ‖J-J‖ := hh hj
    rw [sub_self, norm_zero] at bad
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) bad

theorem globalJ_not_globalResponse_normClosure (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (J : A) (hJ : ∀ x, J (ρ x) = ρ (p3bdGlobalJ p b c σ x)) :
    J ∉ closure (Algebra.adjoin ℝ (Set.range P) : Set A) := by
    have he : (Algebra.adjoin ℝ (Set.range P) : Set A) =
      {f : A | ∃ L, f ∈ finiteResponseAlgebra P L} :=
      Set.ext (finiteResponse_mem_global_iff P)
    rw [he]
    exact globalJ_not_normClosure ρ P h b c σ J hJ

end
end CNNAComparison
