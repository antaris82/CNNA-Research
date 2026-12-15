
import Bridge.InverseHaar.OmegaRealModeSpan
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealEigenbasis.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealEigenbasis.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless LocalStar.Energy

noncomputable section

abbrev p96ChildFintype (q : TreeN) : Fintype (Child q) where
  elems := (Child.enum q).toFinset
  complete c := List.mem_toFinset.mpr ((p96_inL_mem c _).mp (Child.mem_enum q c))

local instance (q : TreeN) : Fintype (Child q) := p96ChildFintype q

abbrev p96ModeIndex (b : TreeN) := Word (Child (TreeN.succ (TreeN.succ b))) × Child (TreeN.succ b)

abbrev p96H (b : TreeN) := p96RealMeanFreeCompletion (TreeN.succ (TreeN.succ b))

def p96PivotH (b : TreeN) (u : Word (Child (TreeN.succ (TreeN.succ b)))) (j : Child (TreeN.succ b)) :
    p96H b :=
  p96RealMeanFreeEmbed _ ⟨p3coContrastMode _ u j,p96_pivot_balanced _ u j,p96_pivot_root_zero _ u j⟩

private theorem p96_real_pivot_shift (b : TreeN) (u : Word (Child (TreeN.succ b)))
    (j k : Child b) :
    p96RealPivot b u j (Child.shift UnitChild.only k :: u) =
      if j = k then Real.sqrt (p96RealWeight _ (Child.shift UnitChild.only k :: u)) else 0 := by
  rw [p96RealPivot,p96_real_embed_apply,p96MassCoeff]
  rw [p3cp_contrast_value b u j,
    omegaHaarBlockValue_child u _ (Child.shift UnitChild.only k),
    p3co_contrast_at b j (Child.shift UnitChild.only k),ChildModule.tv_at_shift]
  by_cases h : j = k
  · subst k
    rw [FinSum.delta_self,rational_one,mul_one,ite_eq_left rfl]
    rfl
  · rw [FinSum.delta_ne _ h,rational_zero,mul_zero,ite_eq_right h]

theorem p96_pivot_independent (b : TreeN) (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    LinearIndependent ℝ (p96PivotH b u) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf k
  let q := TreeN.succ (TreeN.succ b)
  let w : Word (Child q) := Child.shift UnitChild.only k :: u
  let E : p96H b →ₗ[ℝ] ℝ := (lp.evalₗ (fun _ : Word (Child q) => ℝ) 2 w).comp (p96H b).subtype
  have he := congrArg E hf
  rw [map_sum,map_zero] at he
  simp only [map_smul,smul_eq_mul] at he
  have hv (j : Child (TreeN.succ b)) :
      E (p96PivotH b u j) = if j = k then Real.sqrt (p96RealWeight q w) else 0 :=
    p96_real_pivot_shift (TreeN.succ b) u j k
  simp only [hv] at he
  rw [Finset.sum_eq_single k] at he
  · rw [ite_eq_left rfl] at he
    exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (Real.sqrt_pos.2
      (p96_weight_pos q (TOField.natCast_pos (TreeN.zero_lt_succ _)) w)))
  · intro j _ hj
    rw [ite_eq_right hj,mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

def p96HaarFibre (b : TreeN) (u : Word (Child (TreeN.succ (TreeN.succ b)))) : Submodule ℝ (p96H b) :=
  Submodule.span ℝ (Set.range (p96PivotH b u))

def p96FibreBasis (b : TreeN) (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    Module.Basis (Child (TreeN.succ b)) ℝ (p96HaarFibre b u) :=
  Module.Basis.span (p96_pivot_independent b u)

def p96FibreONB (b : TreeN) (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    OrthonormalBasis (Child (TreeN.succ b)) ℝ (p96HaarFibre b u) := by
  let B := p96FibreBasis b u
  letI : FiniteDimensional ℝ (p96HaarFibre b u) := B.finiteDimensional_of_finite
  exact (stdOrthonormalBasis ℝ (p96HaarFibre b u)).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_eq_card_basis B]))

theorem p96_fibres_orthogonal (b : TreeN) (u v : Word (Child (TreeN.succ (TreeN.succ b))))
    (huv : u ≠ v) : p96HaarFibre b u ⟂ p96HaarFibre b v := by
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  let q := TreeN.succ (TreeN.succ b)
  let hq : (CSR.zero : QStar) < TField.natCast q := TOField.natCast_pos (TreeN.zero_lt_succ _)
  change ⟪p96RealMassEmbed q (p3coContrastMode _ u i),p96RealMassEmbed q (p3coContrastMode _ v j)⟫_ℝ = 0
  rw [p96_real_embed_weighted_pair q hq]
  have hz : omegaHaarWeightedPair (p3coContrastMode _ u i) (p3coContrastMode _ v j) = CSR.zero := by
    apply omegaHaarWeightedPair_zero_of_product
    intro w
    rw [p3cp_contrast_value,p3cp_contrast_value]
    exact omegaHaarBlockValue_product_zero u v _ _ huv w
  rw [hz,rational_zero]

def p96ONVector (b : TreeN) (i : p96ModeIndex b) : p96H b :=
  (p96FibreONB b i.1 i.2).val

theorem p96_actual_orthonormal (b : TreeN) : Orthonormal ℝ (p96ONVector b) := by
  constructor
  · intro i
    exact (p96FibreONB b i.1).orthonormal.1 i.2
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    by_cases huv : u = v
    · subst v
      exact (p96FibreONB b u).orthonormal.2 (fun he => h (congrArg (Prod.mk u) he))
    · exact (p96_fibres_orthogonal b u v huv).inner_eq (p96FibreONB b u i).property
        (p96FibreONB b v j).property

private theorem p96_pivotH_mem_onSpan (b : TreeN) (i : p96ModeIndex b) :
    p96PivotH b i.1 i.2 ∈ Submodule.span ℝ (Set.range (p96ONVector b)) := by
  let x : p96HaarFibre b i.1 :=
    ⟨p96PivotH b i.1 i.2,Submodule.subset_span (Set.mem_range_self i.2)⟩
  let B := (p96FibreONB b i.1).toBasis
  have he := congrArg (p96HaarFibre b i.1).subtype (B.sum_repr x)
  rw [map_sum] at he
  simp only [map_smul] at he
  change _ = p96PivotH b i.1 i.2 at he
  rw [← he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (i.1,j))))

theorem p96_actual_basis_dense (b : TreeN) :
    ⊤ ≤ (Submodule.span ℝ (Set.range (p96ONVector b))).topologicalClosure := by
  intro x _
  apply closure_subtype.mpr
  let S := Submodule.span ℝ (Set.range (p96ONVector b))
  have hs : ((↑) : p96H b → Coeff (Word (Child (TreeN.succ (TreeN.succ b))))) '' (S : Set (p96H b)) =
      (S.map (p96H b).subtype : Set (Coeff (Word (Child (TreeN.succ (TreeN.succ b)))))) := rfl
  change x.val ∈ closure (((↑) : p96H b → Coeff (Word (Child (TreeN.succ (TreeN.succ b))))) '' (S : Set (p96H b)))
  rw [hs]
  have hl : Submodule.span ℝ (Set.range (fun i : p96ModeIndex b => p96RealPivot (TreeN.succ b) i.1 i.2))
      ≤ S.map (p96H b).subtype := by
    apply Submodule.span_le.2
    rintro _ ⟨i,rfl⟩
    exact ⟨p96PivotH b i.1 i.2,p96_pivotH_mem_onSpan b i,rfl⟩
  apply closure_mono hl
  have hx := x.property
  change x.val ∈ p96RealMeanFreeCompletion (TreeN.succ (TreeN.succ b)) at hx
  rw [p96_real_meanFreeCompletion_eq_pivotClosure] at hx
  exact hx

def p96ActualHilbertBasis (b : TreeN) : HilbertBasis (p96ModeIndex b) ℝ (p96H b) := by
  letI : CompleteSpace (p96H b) := isClosed_closure.completeSpace_coe
  exact HilbertBasis.mk (p96_actual_orthonormal b) (p96_actual_basis_dense b)

end

end CNNAComparison.InverseHaar
