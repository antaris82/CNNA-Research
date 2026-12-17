import Bridge.RootBlock.CL56Actual
import Bridge.RootBlock.CL56Classify
import Bridge.PairDefect.OmegaRealCarrier
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/37eac0dc52eb472bb27186616daf6867/CL56RootBlock.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56RootBlock.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison CNNAComparison.OmegaPair
open CSR CRing TreeR
open CNNAComparison.PrimitiveClosure
open scoped BigOperators InnerProductSpace CNNAComparison.OmegaPair

namespace CL56Closure

noncomputable section

def rootVector (o : OmegaNode TreeN.zero) (b : TreeN) (i : Fin (CL56.arity b)) :
    RealHilbert o := embed o (CL56.eta o b i)

abbrev rootBlock (o : OmegaNode TreeN.zero) (b : TreeN) :=
    Submodule.span ℝ (Set.range (rootVector o b))

instance rootBlockFinite (o : OmegaNode TreeN.zero) (b : TreeN) :
    FiniteDimensional ℝ (rootBlock o b) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

def rootMode (o : OmegaNode TreeN.zero) (b : TreeN) (i : Fin (CL56.arity b)) :
    rootBlock o b := ⟨rootVector o b i, Submodule.subset_span (Set.mem_range_self _)⟩

theorem rootMode_gram (o : OmegaNode TreeN.zero) (b : TreeN) (i j : Fin (CL56.arity b)) :
    inner ℝ (rootMode o b i) (rootMode o b j) = CL56.gram (CL56.arity b : ℝ) i j := by
    change inner ℝ (embed o (CL56.eta o b i)) (embed o (CL56.eta o b j)) = _
    rw [embed_pair,CL56.eta_pair]

theorem arity_ge_two (b : TreeN) : 2 ≤ CL56.arity b := by
    change 2 ≤ IndexPort.count b + 1 + 1
    omega

theorem rootMode_unit (o : OmegaNode TreeN.zero) (b : TreeN) (i : Fin (CL56.arity b)) :
    inner ℝ (rootMode o b i) (rootMode o b i) = 1 := by
    rw [rootMode_gram,CL56.gram,ite_eq_left rfl]
    have h : (2 : ℝ) ≤ CL56.arity b := by exact_mod_cast arity_ge_two b
    rw [← sub_div,div_self (by linarith)]

theorem rootMode_overlap (o : OmegaNode TreeN.zero) (b : TreeN)
    {i j : Fin (CL56.arity b)} (h : i ≠ j) :
    inner ℝ (rootMode o b i) (rootMode o b j) = -1 / ((CL56.arity b : ℝ) - 1) := by
    rw [rootMode_gram,CL56.gram,ite_eq_right h,zero_div,zero_sub,neg_div]

theorem rootMode_span (o : OmegaNode TreeN.zero) (b : TreeN) :
    Submodule.span ℝ (Set.range (rootMode o b)) = ⊤ := by
    apply top_unique
    intro x _
    have hx : (x : RealHilbert o) ∈ rootBlock o b := x.property
    change (x : RealHilbert o) ∈ Submodule.span ℝ (Set.range (rootVector o b)) at hx
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    have he : ∑ i, a i • rootMode o b i = x := by
        apply Subtype.ext
        exact (map_sum (rootBlock o b).subtype _ _).trans ha
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))


private theorem root_embed_add (o : OmegaNode TreeN.zero) (x y : RealCore o) :
    embed o (omegaHaarCompletion_add o x y) = embed o x + embed o y :=
    UniformSpace.Completion.coe_add x y

private theorem root_embed_sub (o : OmegaNode TreeN.zero) (x y : RealCore o) :
    embed o (omegaHaarCompletion_difference o x y) = embed o x - embed o y :=
    UniformSpace.Completion.coe_sub x y

private theorem root_embed_smul (o : OmegaNode TreeN.zero) (t : ℝ) (x : RealCore o) :
    embed o (omegaHaarCompletion_scale o (realInput t) x) = t • embed o x :=
    UniformSpace.Completion.coe_smul t x

theorem embed_weighted_eta (o : OmegaNode TreeN.zero) (b : TreeN)
    (n : ℕ) (f : Fin n → Fin (CL56.arity b)) (a : Fin n → ℝ) :
    embed o (CL56.weightedEta o b n f a) = ∑ i, a i • rootVector o b (f i) := by
    induction n with
    | zero =>
        rw [CL56.weightedEta,Fin.sum_univ_zero]
        exact UniformSpace.Completion.coe_zero
    | succ n ih =>
        rw [CL56.weightedEta,Fin.sum_univ_succ]
        trans (a 0 • rootVector o b (f 0)) +
            embed o (CL56.weightedEta o b n (fun i => f i.succ) (fun i => a i.succ))
        · rw [rootVector,root_embed_add,root_embed_smul]
        · rw [ih]


theorem rootBlock_native_representation (o : OmegaNode TreeN.zero) (b : TreeN) (x : rootBlock o b) :
    ∃ v : OmegaHaarNamedEnergyCompletion o, (x : RealHilbert o) = embed o v := by
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.property
    refine ⟨CL56.weightedEta o b (CL56.arity b) id a,?_⟩
    rw [embed_weighted_eta]
    simpa only [id_eq] using ha.symm

theorem rootMode_sum_zero (o : OmegaNode TreeN.zero) (b : TreeN) :
    ∑ i, rootMode o b i = 0 := by
    apply Subtype.ext
    have hz := (CL56.actual_full_kernel o b (fun _ => 1)).mpr ⟨1,fun _ => rfl⟩
    have h := congrArg (embed o) hz
    rw [embed_weighted_eta] at h
    simp only [one_smul,id_eq] at h
    change (rootBlock o b).subtype (∑ i, rootMode o b i) = 0
    rw [map_sum]
    exact h.trans UniformSpace.Completion.coe_zero

theorem deleted_independent (o : OmegaNode TreeN.zero) (b : TreeN) :
    LinearIndependent ℝ (fun i : Fin (CL56.nminus b) => rootMode o b (CL56.lowerLabel b i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := congrArg (rootBlock o b).subtype ha
    rw [map_sum] at he
    simp only [map_smul,map_zero] at he
    have hz : embed o (CL56.weightedEta o b (CL56.nminus b) (CL56.lowerLabel b) a) =
        embed o (omegaHaarCompletion_zero o) := by
        rw [embed_weighted_eta]
        exact he.trans UniformSpace.Completion.coe_zero.symm
    have h := CL56.actual_deleted_independent o b a (embed_injective o hz)
    exact congrFun h i

theorem deleted_span (o : OmegaNode TreeN.zero) (b : TreeN) :
    Submodule.span ℝ (Set.range (fun i : Fin (CL56.nminus b) =>
        rootMode o b (CL56.lowerLabel b i))) = ⊤ := by
    rw [← rootMode_span o b]
    apply _root_.le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact Set.mem_range_self _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change rootMode o b i ∈ Submodule.span ℝ (Set.range (fun j : Fin (CL56.nminus b) => rootMode o b j.castSucc))
      revert i
      apply Fin.lastCases
      · have e := Fin.sum_univ_castSucc (fun j : Fin (CL56.nminus b + 1) =>
            rootMode o b (Fin.cast (rfl : CL56.nminus b + 1 = CL56.arity b) j))
        have hz := e.symm.trans (rootMode_sum_zero o b)
        have hlast : rootMode o b (Fin.last (CL56.nminus b)) =
            -(∑ j : Fin (CL56.nminus b), rootMode o b j.castSucc) :=
          eq_neg_of_add_eq_zero_right hz
        let W := Submodule.span ℝ (Set.range (fun j : Fin (CL56.nminus b) =>
          rootMode o b (CL56.lowerLabel b j)))
        have hmem : -(∑ j : Fin (CL56.nminus b), rootMode o b j.castSucc) ∈ W :=
          Submodule.neg_mem _ (Submodule.sum_mem _ (fun j _ =>
            Submodule.subset_span (Set.mem_range_self j)))
        exact hlast.symm ▸ hmem
      · intro j
        exact Submodule.subset_span (Set.mem_range_self j)

theorem rootBlock_dimension (o : OmegaNode TreeN.zero) (b : TreeN) :
    Module.finrank ℝ (rootBlock o b) = CL56.arity b - 1 := by
    let B := Module.Basis.mk (deleted_independent o b) (le_of_eq (deleted_span o b).symm)
    rw [Module.finrank_eq_card_basis B,Fintype.card_fin]
    change CL56.nminus b = CL56.nminus b + 1 - 1
    omega

theorem root_lineMirror_native (o : OmegaNode TreeN.zero) (b : TreeN)
    (i : Fin (CL56.arity b)) (x : rootBlock o b) (v : OmegaHaarNamedEnergyCompletion o)
    (hv : (x : RealHilbert o) = embed o v) :
    (lineMirror (rootMode o b i) x : RealHilbert o) =
      embed o (omegaHaarCompletion_difference o
        (omegaHaarCompletion_scale o
          (realInput 2) (CL56.rootProj o b (IndexPort.decode i) v)) v) := by
    rw [lineMirror_apply (rootMode_unit o b i),CL56.rootProj,CL56.eta_rank_one]
    change (2 * inner ℝ (rootVector o b i) (x : RealHilbert o)) • rootVector o b i -
      (x : RealHilbert o) = _
    rw [hv,rootVector,embed_pair]
    let r := omegaHaarCompletion_pair o (CL56.eta o b i) v
    change (2 * realValue r) • embed o (CL56.eta o b i) - embed o v =
      embed o (omegaHaarCompletion_difference o
        (omegaHaarCompletion_scale o (realInput 2)
          (omegaHaarCompletion_scale o r (CL56.eta o b i))) v)
    have hscalar : realInput (2 * realValue r) = realInput 2 * r := by
        apply real_injective
        rw [real_mul,realInput_spec,realInput_spec]
    rw [← root_embed_smul,← root_embed_sub,hscalar,omegaHaarCompletion_scale_mul]

theorem rootBlock_classify_large (o : OmegaNode TreeN.zero) (b : TreeN)
    (hp : 4 ≤ CL56.arity b) (g : rootBlock o b ≃ₗᵢ[ℝ] rootBlock o b) :
    ((g : rootBlock o b →L[ℝ] rootBlock o b) ∈ groupNormClosure (pairWords (rootMode o b)) ↔
        isodet g = 1) ∧
    ((g : rootBlock o b →L[ℝ] rootBlock o b) ∈ groupNormClosure (allWords (rootMode o b)) ↔
        (Even (CL56.arity b) → isodet g = 1)) := by
    have : Nonempty (Fin (CL56.arity b)) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (rootBlock o b) := nontrivial_of_ne
        (rootMode o b ⟨0,by omega⟩) 0 (by
            intro h
            have hh := rootMode_unit o b ⟨0,by omega⟩
            rw [h,inner_zero_left] at hh
            exact zero_ne_one hh)
    let q : ℚ := -1 / ((CL56.arity b : ℚ) - 1)
    have hq : (q : ℝ) = -1 / ((CL56.arity b : ℝ) - 1) := by
        simp only [q,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_sub,Rat.cast_natCast]
    have hpR : (4 : ℝ) ≤ CL56.arity b := by exact_mod_cast hp
    have hd : (0 : ℝ) < (CL56.arity b : ℝ) - 1 := by linarith
    have hl : -(1/2 : ℝ) < (q : ℝ) := by
        rw [hq,lt_div_iff₀ hd]
        linarith
    have hh : (q : ℝ) < 0 := by
        rw [hq]
        exact div_neg_of_neg_of_pos (by norm_num) hd
    have ho (i j : Fin (CL56.arity b)) (h : i ≠ j) :
        inner ℝ (rootMode o b i) (rootMode o b j) = (q : ℝ) := (rootMode_overlap o b h).trans hq.symm
    refine ⟨pairWords_SO_iff_of_small_overlaps _ q hl hh (rootMode_unit o b) ho
        (rootMode_span o b) g,?_⟩
    rw [allWords_iff_of_small_overlaps _ q hl hh (rootMode_unit o b) ho (rootMode_span o b),
        rootBlock_dimension]
    rw [show CL56.arity b - 1 - 1 = CL56.arity b - 2 by omega,
        Nat.even_sub (by omega : 2 ≤ CL56.arity b)]
    norm_num


theorem rootBlock_large_norm_closure_sets (o : OmegaNode TreeN.zero) (b : TreeN)
    (hp : 4 ≤ CL56.arity b) :
    (groupNormClosure (pairWords (rootMode o b)) : Set (rootBlock o b →L[ℝ] rootBlock o b)) =
        {A | ∃ g : rootBlock o b ≃ₗᵢ[ℝ] rootBlock o b, (g : rootBlock o b →L[ℝ] rootBlock o b) = A
          ∧ isodet g = 1} ∧
    (groupNormClosure (allWords (rootMode o b)) : Set (rootBlock o b →L[ℝ] rootBlock o b)) =
        {A | ∃ g : rootBlock o b ≃ₗᵢ[ℝ] rootBlock o b, (g : rootBlock o b →L[ℝ] rootBlock o b) = A
          ∧ (Even (CL56.arity b) → isodet g = 1)} := by
    constructor
    · ext A
      constructor
      · intro hA
        obtain ⟨g,rfl⟩ := groupNormClosure_is_orthogonal (pairWords (rootMode o b)) hA
        exact ⟨g,rfl,(rootBlock_classify_large o b hp g).1.mp hA⟩
      · rintro ⟨g,rfl,hg⟩
        exact (rootBlock_classify_large o b hp g).1.mpr hg
    · ext A
      constructor
      · intro hA
        obtain ⟨g,rfl⟩ := groupNormClosure_is_orthogonal (allWords (rootMode o b)) hA
        exact ⟨g,rfl,(rootBlock_classify_large o b hp g).2.mp hA⟩
      · rintro ⟨g,rfl,hg⟩
        exact (rootBlock_classify_large o b hp g).2.mpr hg

end
end CL56Closure
