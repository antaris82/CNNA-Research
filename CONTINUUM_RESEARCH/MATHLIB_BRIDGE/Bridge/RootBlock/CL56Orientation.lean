import Bridge.RootBlock.CL56Circle
import Bridge.StrongClosure.PrimitiveFiniteFrames
import Bridge.StrongClosure.PrimitiveInvolutionWords
import Mathlib.Tactic
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/37eac0dc52eb472bb27186616daf6867/CL56Orientation.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56Orientation.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open InnerProductSpace NormedSpace CNNAComparison.PrimitiveClosure

namespace CL56Closure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def isodet : (E ≃ₗᵢ[ℝ] E) →* ℝ where
    toFun g := LinearMap.det g.toLinearEquiv.toLinearMap
    map_one' := map_one LinearMap.det
    map_mul' f g := map_mul LinearMap.det f.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap

theorem normalMirror_det {u : E} (hu : u ≠ 0) : isodet (normalMirror u) = -1 := by
    change LinearMap.det ((ℝ ∙ u)ᗮ.reflection.toLinearMap) = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton hu, pow_one]

theorem lineMirror_det {u : E} (hu : u ≠ 0) :
    isodet (lineMirror u) = (-1 : ℝ) ^ (Module.finrank ℝ E - 1) := by
    change LinearMap.det ((ℝ ∙ u).reflection.toLinearMap) = _
    rw [Submodule.det_reflection]
    congr 1
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu] at h
    omega

omit [FiniteDimensional ℝ E] in
private theorem normalMirror_zero : normalMirror (0 : E) = 1 := by
    ext x
    apply normalMirror_fixes
    exact inner_zero_left _

omit [FiniteDimensional ℝ E] in
private theorem remove_zero_normals (l : List E) :
    ∃ k : List E, (∀ x ∈ k, x ≠ 0) ∧ (k.map normalMirror).prod = (l.map normalMirror).prod := by
    induction l with
    | nil => exact ⟨[], fun x hx => (List.not_mem_nil hx).elim, rfl⟩
    | cons x l ih =>
        obtain ⟨k,hk,hp⟩ := ih
        by_cases hx : x = 0
        · subst x
          refine ⟨k,hk,?_⟩
          rw [List.map_cons,List.prod_cons,normalMirror_zero,one_mul,hp]
        · refine ⟨x :: k, ?_, ?_⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hx
            · exact hk a ha
          · rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,hp]

private theorem det_normals (l : List E) (hn : ∀ x ∈ l, x ≠ 0) :
    isodet (l.map normalMirror).prod = (-1 : ℝ) ^ l.length := by
    induction l with
    | nil => rw [List.map_nil,List.prod_nil,map_one,List.length_nil,pow_zero]
    | cons x l ih =>
        rw [List.map_cons,List.prod_cons,map_mul,normalMirror_det (hn x (List.mem_cons_self ..)),
            ih (fun y hy => hn y (List.mem_cons_of_mem _ hy)),List.length_cons,pow_succ']

omit [FiniteDimensional ℝ E] in
private theorem even_normal_word_mem
    (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hG : ∀ a b : E, a ≠ 0 → b ≠ 0 → normalMirror a * normalMirror b ∈ G) :
    ∀ l : List E, (∀ x ∈ l, x ≠ 0) → Even l.length → (l.map normalMirror).prod ∈ G
    | [], _, _ => G.one_mem
    | [a], _, h => by
        have hn : ¬ Even (1 : ℕ) := by norm_num
        exact (hn h).elim
    | a :: b :: l, hn, h => by
        have ha := hn a (List.mem_cons_self ..)
        have hb := hn b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hl : Even l.length := by
            rcases h with ⟨k,hk⟩
            refine ⟨k-1,?_⟩
            simp only [List.length_cons] at hk
            omega
        simp only [List.map_cons,List.prod_cons,← mul_assoc]
        exact G.mul_mem (hG a b ha hb)
            (even_normal_word_mem G hG l (fun x hx =>
                hn x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hl)

theorem determinant_one_mem_of_normal_pairs
    (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hG : ∀ a b : E, a ≠ 0 → b ≠ 0 → normalMirror a * normalMirror b ∈ G)
    {g : E ≃ₗᵢ[ℝ] E} (hg : isodet g = 1) : g ∈ G := by
    obtain ⟨l,_,hl⟩ := g.reflections_generate_dim
    obtain ⟨k,hk,hp⟩ := remove_zero_normals l
    have he : g = (k.map normalMirror).prod := hl.trans hp.symm
    rw [he,det_normals k hk] at hg
    have hen : Even k.length := by
        by_contra hn
        rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hg
        norm_num at hg
    rw [he]
    exact even_normal_word_mem G hG k hk hen

end CL56Closure

open InnerProductSpace NormedSpace CNNAComparison.PrimitiveClosure

namespace CL56Closure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem isodet_sign (g : E ≃ₗᵢ[ℝ] E) : isodet g = 1 ∨ isodet g = -1 := by
    obtain ⟨l,_,hl⟩ := g.reflections_generate_dim
    obtain ⟨k,hk,hp⟩ := remove_zero_normals l
    have he : g = (k.map normalMirror).prod := hl.trans hp.symm
    rw [he,det_normals k hk]
    by_cases h : Even k.length
    · exact Or.inl h.neg_one_pow
    · exact Or.inr (Nat.not_even_iff_odd.mp h).neg_one_pow

noncomputable def isoOperator : (E ≃ₗᵢ[ℝ] E) →* (E →L[ℝ] E) where
    toFun g := g
    map_one' := rfl
    map_mul' f g := by ext x; rfl

noncomputable def groupNormClosure (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    Submonoid (E →L[ℝ] E) :=
    (G.toSubmonoid.map isoOperator).topologicalClosure

omit [FiniteDimensional ℝ E] in
theorem mem_groupNormClosure_of_mem {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G) : (g : E →L[ℝ] E) ∈ groupNormClosure G := by
    exact Submonoid.le_topologicalClosure _ ⟨g,hg,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem det_one_of_groupNormClosure
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : ∀ g ∈ G, isodet g = 1)
    {A : E →L[ℝ] E} (hA : A ∈ groupNormClosure G) : A.det = 1 := by
    change A ∈ closure ((G.toSubmonoid.map isoOperator : Submonoid (E →L[ℝ] E)) :
      Set (E →L[ℝ] E)) at hA
    have hclosed : IsClosed { A : E →L[ℝ] E | A.det = 1 } :=
        isClosed_eq ContinuousLinearMap.continuous_det continuous_const
    refine closure_minimal ?_ hclosed hA
    rintro _ ⟨g,hg,rfl⟩
    exact hG g hg

omit [FiniteDimensional ℝ E] in
theorem groupNormClosure_monotone {G H : Subgroup (E ≃ₗᵢ[ℝ] E)} (h : G ≤ H) :
    groupNormClosure G ≤ groupNormClosure H := by
    apply Submonoid.topologicalClosure_mono
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,h hg,rfl⟩

theorem all_components_of_one_reversing (M : Submonoid (E →L[ℝ] E))
    (hM : ∀ g : E ≃ₗᵢ[ℝ] E, isodet g = 1 → (g : E →L[ℝ] E) ∈ M)
    {k : E ≃ₗᵢ[ℝ] E} (hk : isodet k = -1)
    (hkM : (k : E →L[ℝ] E) ∈ M) (g : E ≃ₗᵢ[ℝ] E) :
    (g : E →L[ℝ] E) ∈ M := by
    rcases isodet_sign g with hg | hg
    · exact hM g hg
    · have hki : isodet k⁻¹ = -1 := by
        have h := (isodet (E := E)).map_mul k k⁻¹
        rw [mul_inv_cancel, map_one, hk] at h
        linarith
      have hh : isodet (k⁻¹ * g) = 1 := by rw [map_mul,hki,hg]; norm_num
      have he : k * (k⁻¹ * g) = g := by group
      have hp := M.mul_mem hkM (hM _ hh)
      change isoOperator k * isoOperator (k⁻¹ * g) ∈ M at hp
      rw [← map_mul,he] at hp
      exact hp

end CL56Closure

namespace CL56Closure

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem groupNormClosure_is_orthogonal (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    {A : E →L[ℝ] E} (hA : A ∈ groupNormClosure G) :
    ∃ g : E ≃ₗᵢ[ℝ] E, (g : E →L[ℝ] E) = A := by
    have hn (x : E) : ‖A x‖ = ‖x‖ := by
        have hclose : IsClosed { B : E →L[ℝ] E | ‖B x‖ = ‖x‖ } :=
            isClosed_eq (continuous_eval_const x).norm continuous_const
        have hsub :
          ((G.toSubmonoid.map isoOperator : Submonoid (E →L[ℝ] E)) : Set (E →L[ℝ] E)) ⊆
            { B : E →L[ℝ] E | ‖B x‖ = ‖x‖ } := by
            rintro _ ⟨g,_,rfl⟩
            exact g.norm_map x
        exact closure_minimal hsub hclose hA
    let B : E →ₗᵢ[ℝ] E := ⟨A.toLinearMap,hn⟩
    exact ⟨LinearIsometryEquiv.ofSurjective B
        (LinearMap.injective_iff_surjective.mp B.injective), by ext x; rfl⟩

noncomputable def pairWords {ι : Type*} (e : ι → E) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
    Subgroup.closure (Set.range fun ij : ι × ι => lineMirror (e ij.2) * lineMirror (e ij.1))

noncomputable def allWords {ι : Type*} (e : ι → E) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
    Subgroup.closure (Set.range fun i => lineMirror (e i))

omit [FiniteDimensional ℝ E] in
theorem pairWords_le_allWords {ι : Type*} (e : ι → E) :
    pairWords e ≤ allWords e := by
    apply (Subgroup.closure_le (allWords e)).mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (allWords e).mul_mem (Subgroup.subset_closure ⟨j,rfl⟩)
        (Subgroup.subset_closure ⟨i,rfl⟩)


omit [FiniteDimensional ℝ E] in
theorem lineMirror_square (x : E) : lineMirror x * lineMirror x = 1 :=
    Submodule.reflection_mul_reflection (ℝ ∙ x)

omit [FiniteDimensional ℝ E] in
theorem allWords_iff_finite_mirror_word {ι : Type*} (e : ι → E) (g : E ≃ₗᵢ[ℝ] E) :
    g ∈ allWords e ↔ ∃ w : List ι, involutionWord (fun i => lineMirror (e i)) w = g := by
    unfold allWords
    rw [generated_by_involutions_eq_finite_words _ (fun i => lineMirror_square (e i))]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem even_word_mem_pairWords {ι : Type*} (e : ι → E) :
    ∀ w : List ι, Even w.length → involutionWord (fun i => lineMirror (e i)) w ∈ pairWords e
    | [], _ => (pairWords e).one_mem
    | [_], h => by
        have hn : ¬ Even (1 : ℕ) := by norm_num
        exact (hn h).elim
    | i :: j :: w, h => by
        have hw : Even w.length := by
            rcases h with ⟨k,hk⟩
            refine ⟨k-1,?_⟩
            simp only [List.length_cons] at hk
            omega
        simp only [involutionWord,mul_assoc]
        exact (pairWords e).mul_mem (even_word_mem_pairWords e w hw)
            (Subgroup.subset_closure ⟨(i,j),rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem pairWords_iff_even_mirror_word {ι : Type*} (e : ι → E) (g : E ≃ₗᵢ[ℝ] E) :
    g ∈ pairWords e ↔
      ∃ w : List ι, Even w.length ∧ involutionWord (fun i => lineMirror (e i)) w = g := by
    constructor
    · intro hg
      apply Subgroup.closure_induction (p := fun k _ =>
          ∃ w : List ι, Even w.length ∧ involutionWord (fun i => lineMirror (e i)) w = k) _ _ _ _ hg
      · rintro _ ⟨⟨i,j⟩,rfl⟩
        refine ⟨[i,j],⟨1,rfl⟩,?_⟩
        rw [involutionWord,involutionWord,involutionWord,one_mul]
      · exact ⟨[],⟨0,rfl⟩,rfl⟩
      · rintro a b _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
        refine ⟨v ++ u,?_,involutionWord_append _ v u⟩
        rw [List.length_append]
        exact hv.add hu
      · rintro a _ ⟨w,hw,rfl⟩
        refine ⟨w.reverse,(by rw [List.length_reverse]; exact hw),?_⟩
        exact involutionWord_reverse _ (fun i => lineMirror_square (e i)) w
    · rintro ⟨w,hw,rfl⟩
      exact even_word_mem_pairWords e w hw

end CL56Closure
