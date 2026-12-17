import Bridge.RootBlock.CL56Small
import Bridge.RootBlock.CL56RootBlock
import Bridge.RootBlock.CL56Three
import Mathlib.LinearAlgebra.Alternating.Basic
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/37eac0dc52eb472bb27186616daf6867/CL56NativeCases.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56NativeCases.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison.PrimitiveClosure
open InnerProductSpace NormedSpace
open scoped BigOperators CNNAComparison.OmegaPair

namespace CL56Closure

noncomputable section

def reindexedRoot (o : OmegaNode TreeN.zero) (b : TreeN) {p : ℕ} (h : p = CL56.arity b) :
    Fin p → rootBlock o b := fun i => rootMode o b (Fin.cast h i)

theorem reindexedRoot_range (o : OmegaNode TreeN.zero) (b : TreeN)
    {p : ℕ} (h : p = CL56.arity b) :
    Set.range (reindexedRoot o b h) = Set.range (rootMode o b) := by
    subst p
    rfl

theorem reindexedRoot_span (o : OmegaNode TreeN.zero) (b : TreeN)
    {p : ℕ} (h : p = CL56.arity b) :
    Submodule.span ℝ (Set.range (reindexedRoot o b h)) = ⊤ := by
    rw [reindexedRoot_range,rootMode_span]

theorem reindexedRoot_sum (o : OmegaNode TreeN.zero) (b : TreeN)
    {p : ℕ} (h : p = CL56.arity b) : ∑ i, reindexedRoot o b h i = 0 := by
    subst p
    exact rootMode_sum_zero o b

theorem reindexedRoot_words (o : OmegaNode TreeN.zero) (b : TreeN)
    {p : ℕ} (h : p = CL56.arity b) : allWords (reindexedRoot o b h) = allWords (rootMode o b) := by
    subst p
    rfl

theorem rootBlock_binary (o : OmegaNode TreeN.zero) (b : TreeN) (h : 2 = CL56.arity b) :
    (groupNormClosure (allWords (rootMode o b)) :
        Set (rootBlock o b →L[ℝ] rootBlock o b)) = {1} := by
    rw [← reindexedRoot_words o b h]
    apply binary_closure_trivial _ (fun i => rootMode_unit o b _) _ (reindexedRoot_span o b h)
    have hz := reindexedRoot_sum o b h
    rw [Fin.sum_univ_two] at hz
    exact eq_neg_of_add_eq_zero_right hz

theorem rootBlock_ternary (o : OmegaNode TreeN.zero) (b : TreeN) (h : 3 = CL56.arity b) :
    Nonempty (allWords (rootMode o b) ≃* Equiv.Perm (Fin 3)) ∧
    (groupNormClosure (allWords (rootMode o b)) : Set (rootBlock o b →L[ℝ] rootBlock o b)) =
      Set.range (fun g : allWords (rootMode o b) => (g.1 : rootBlock o b →L[ℝ] rootBlock o b)) := by
    rw [← reindexedRoot_words o b h]
    have hu (i : Fin 3) : inner ℝ (reindexedRoot o b h i) (reindexedRoot o b h i) = 1 :=
        rootMode_unit o b _
    have ho (i j : Fin 3) (hn : i ≠ j) :
        inner ℝ (reindexedRoot o b h i) (reindexedRoot o b h j) = -(1/2 : ℝ) := by
        unfold reindexedRoot
        have hne : Fin.cast h i ≠ Fin.cast h j := fun e =>
          hn (Fin.ext (congrArg (fun k : Fin (CL56.arity b) => k.val) e))
        calc
          _ = -1 / ((CL56.arity b : ℝ) - 1) := rootMode_overlap o b hne
          _ = _ := by rw [← h]; norm_num
    have hs := reindexedRoot_sum o b h
    rw [Fin.sum_univ_three] at hs
    exact ⟨ternary_group_is_D3 _ hu ho hs (reindexedRoot_span o b h),
        ternary_closure_finite_group _ hu ho hs (reindexedRoot_span o b h)⟩


theorem rootBlock_ternary_card (o : OmegaNode TreeN.zero) (b : TreeN) (h : 3 = CL56.arity b) :
    Nat.card (allWords (rootMode o b)) = 6 := by
    obtain ⟨f⟩ := (rootBlock_ternary o b h).1
    rw [Nat.card_congr f.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    try decide

private theorem basis_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : OrthonormalBasis (Fin 7) ℝ E) (i : Fin 7) : B i ≠ 0 := by
    intro h
    have e := B.inner_eq_ite i i
    rw [h,inner_zero_left,ite_eq_left rfl] at e
    exact zero_ne_one e

private theorem normal_axis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : OrthonormalBasis (Fin 7) ℝ E) (i j : Fin 7) :
    normalMirror (B i) (B j) = if j = i then -B j else B j := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl]
      have hu : inner ℝ (B i) (B i) = 1 := by rw [B.inner_eq_ite,ite_eq_left rfl]
      rw [normalMirror_unit hu,unitLineMirror,hu]
      module
    · rw [ite_eq_right h]
      apply normalMirror_fixes
      rw [B.inner_eq_ite,ite_eq_right (Ne.symm h)]

private theorem double_flip_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : OrthonormalBasis (Fin 7) ℝ E) {r s : Fin 7} (hs : r ≠ s) (i : Fin 7) :
    (normalMirror (B r) * normalMirror (B s)) (B i) = CL56.sign7 r s i • B i := by
    change normalMirror (B r) (normalMirror (B s) (B i)) = _
    rw [normal_axis B s i,CL56.sign7]
    by_cases h : i = s
    · subst i
      rw [ite_eq_left rfl,map_neg,normal_axis B r s,ite_eq_right (Ne.symm hs),
          ite_eq_left (Or.inr rfl),neg_one_smul]
    · rw [ite_eq_right h,normal_axis B r i]
      by_cases h' : i = r
      · rw [ite_eq_left h',ite_eq_left (Or.inl h'),neg_one_smul]
      · rw [ite_eq_right h',ite_eq_right (not_or.mpr ⟨h',h⟩),one_smul]

theorem rootBlock_octonary_no_invariant_form (o : OmegaNode TreeN.zero) (b : TreeN)
    (hp : CL56.arity b = 8) (F : AlternatingMap ℝ (rootBlock o b) ℝ (Fin 3))
    (hF : ∀ g : rootBlock o b ≃ₗᵢ[ℝ] rootBlock o b,
        (g : rootBlock o b →L[ℝ] rootBlock o b) ∈ groupNormClosure (allWords (rootMode o b)) →
        ∀ x : Fin 3 → rootBlock o b, F (fun i => g (x i)) = F x) : F = 0 := by
    have hd : Module.finrank ℝ (rootBlock o b) = 7 := by rw [rootBlock_dimension,hp]
    let B : OrthonormalBasis (Fin 7) ℝ (rootBlock o b) :=
        (stdOrthonormalBasis ℝ (rootBlock o b)).reindex (finCongr hd)
    let T (i j k : Fin 7) : ℝ := F ![B i,B j,B k]
    have hrep (i j k : Fin 7) (h : i = j ∨ i = k ∨ j = k) : T i j k = 0 := by
        rcases h with rfl | rfl | rfl
        · exact F.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
        · exact F.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
        · exact F.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    have hi (r s : Fin 7) (hr : r ≠ s) (i j k : Fin 7) :
        CL56.sign7 r s i * CL56.sign7 r s j * CL56.sign7 r s k * T i j k = T i j k := by
        let g := normalMirror (B r) * normalMirror (B s)
        have hdet : isodet g = 1 := by
            rw [show g = normalMirror (B r) * normalMirror (B s) from rfl,map_mul,
                normalMirror_det (basis_ne_zero B r),normalMirror_det (basis_ne_zero B s)]
            norm_num
        have hg := (rootBlock_classify_large o b (by omega) g).2.mpr (fun _ => hdet)
        let v : Fin 3 → Fin 7 := ![i,j,k]
        have e := hF g hg (fun l => B (v l))
        have eh : (fun l => g (B (v l))) = fun l => CL56.sign7 r s (v l) • B (v l) := by
            funext l
            exact double_flip_basis B hr (v l)
        rw [eh,F.map_smul_univ,Fin.prod_univ_three] at e
        have hvec : (fun l => B (v l)) = ![B i,B j,B k] := by
            funext l
            fin_cases l <;> rfl
        rw [hvec] at e
        exact e
    have hz := CL56.alternating_component_zero T hrep hi
    apply B.toBasis.ext_alternating
    intro v _
    have he : (fun l => B (v l)) = ![B (v 0),B (v 1),B (v 2)] := by
        funext l
        fin_cases l <;> rfl
    change F (fun l => B (v l)) = 0
    rw [he]
    exact hz (v 0) (v 1) (v 2)


theorem finite_alternating_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (F : AlternatingMap ℝ E ℝ ι) : Continuous F := by
    classical
    let B := (stdOrthonormalBasis ℝ E).toBasis
    let G (x : ι → E) := ∑ r : ι → Fin (Module.finrank ℝ E),
        (∏ i, B.coord (r i) (x i)) * F (fun i => B (r i))
    have he (x : ι → E) : F x = G x := by
        have hx : (fun i => ∑ j, B.coord j (x i) • B j) = x := by
            funext i
            exact B.sum_repr (x i)
        change F.toMultilinearMap x = G x
        conv_lhs => rw [← hx,F.toMultilinearMap.map_sum]
        apply Finset.sum_congr rfl
        intro r _
        exact F.map_smul_univ _ _
    have hG : Continuous G := by
        unfold G
        apply continuous_finsetSum
        intro r _
        apply Continuous.mul _ continuous_const
        apply continuous_finsetProd
        intro i _
        exact (B.coord (r i)).continuous_of_finiteDimensional.comp (continuous_apply i)
    exact (funext he).symm ▸ hG

theorem rootBlock_octonary_no_word_invariant_form (o : OmegaNode TreeN.zero) (b : TreeN)
    (hp : CL56.arity b = 8) (F : AlternatingMap ℝ (rootBlock o b) ℝ (Fin 3))
    (hF : ∀ g ∈ allWords (rootMode o b),
        ∀ x : Fin 3 → rootBlock o b, F (fun i => g (x i)) = F x) : F = 0 := by
    apply rootBlock_octonary_no_invariant_form o b hp F
    intro g hg x
    let K : Set (rootBlock o b →L[ℝ] rootBlock o b) := { A | F (fun i => A (x i)) = F x }
    have hK : IsClosed K := isClosed_eq ((finite_alternating_continuous F).comp
        (continuous_pi (fun i => continuous_eval_const (x i)))) continuous_const
    refine closure_minimal ?_ hK hg
    rintro _ ⟨k,hk,rfl⟩
    exact hF k hk x


theorem rootBlock_octonary_no_mirror_invariant_form (o : OmegaNode TreeN.zero) (b : TreeN)
    (hp : CL56.arity b = 8) (F : AlternatingMap ℝ (rootBlock o b) ℝ (Fin 3))
    (hF : ∀ i (x : Fin 3 → rootBlock o b), F (fun j => lineMirror (rootMode o b i) (x j)) = F x) :
    F = 0 := by
    apply rootBlock_octonary_no_word_invariant_form o b hp F
    intro g hg
    apply Subgroup.closure_induction (p := fun g _ =>
        ∀ x : Fin 3 → rootBlock o b, F (fun j => g (x j)) = F x) _ _ _ _ hg
    · rintro _ ⟨i,rfl⟩
      exact hF i
    · intro x
      rfl
    · intro a c _ _ ha hc x
      change F (fun j => a (c (x j))) = F x
      rw [ha,hc]
    · intro a _ ha x
      have hh := ha (fun j => a.symm (x j))
      simp only [a.apply_symm_apply] at hh
      exact hh.symm

end
end CL56Closure
