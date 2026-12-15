
import Bridge.InverseHaar.OmegaRealFiniteCore
import Phase3_0092.HaarBasisBridge
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealModeSpan.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealModeSpan.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless LocalStar.Energy

noncomputable section

theorem p96_eval_sumC (q : TreeN) (f : Child q → QStar) :
    rationalValue (FinSum.sumC q f) =
      ∑ a ∈ (Child.enum q).toFinset, rationalValue (f a) := by
  rw [FinSum.sumC_eq_fold,← LocalStar.sumL_eq_sumList,p96_eval_sumL _ (Child.nodup_enum q)]

theorem p96_pivot_root_zero (b : TreeN) (u : Word (Child (TreeN.succ b))) (j : Child b) :
    (p3coContrastMode b u j).fn [] = CSR.zero :=
  p3cp_contrast_value b u j []

theorem p96_pivot_balanced (b : TreeN) (u : Word (Child (TreeN.succ b))) (j : Child b) :
    OmegaHaarFiniteBalanced (p3coContrastMode b u j) :=
  omegaHaarWordPot_balanced _

def p96RealPivot (b : TreeN) (u : Word (Child (TreeN.succ b))) (j : Child b) :=
  p96RealMassEmbed (TreeN.succ b) (p3coContrastMode b u j)

theorem p96_real_pivot_expansion (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (hp : OmegaHaarFiniteBalanced p) (h0 : p.fn [] = CSR.zero) :
    p96RealMassEmbed (TreeN.succ (TreeN.succ b)) p =
      ∑ u ∈ (omegaHaarCoefficientList _ p).toFinset,
        ∑ j ∈ (Child.enum (TreeN.succ b)).toFinset,
          rationalValue (p.fn (Child.shift UnitChild.only j :: u)) • p96RealPivot (TreeN.succ b) u j := by
  let q := TreeN.succ (TreeN.succ b)
  ext w
  rw [lp.coeFn_sum,Finset.sum_apply,p96_real_embed_apply,p96MassCoeff]
  have hx : rationalValue (p.fn w) =
      ∑ u ∈ (omegaHaarCoefficientList q p).toFinset,
        ∑ j ∈ (Child.enum (TreeN.succ b)).toFinset,
          rationalValue (p.fn (Child.shift UnitChild.only j :: u)) *
            rationalValue ((p3coContrastMode (TreeN.succ b) u j).fn w) := by
    rw [← p3cp_balanced_mode_expansion b p hp h0 w,p3cpModeExpansion,
      p96_eval_sumL _ (omegaHaarCoefficientList_nodup q p)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [p96_eval_sumC]
    exact Finset.sum_congr rfl fun j _ => rational_mul _ _
  rw [hx,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,lp.coeFn_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp.coeFn_smul,Pi.smul_apply,p96RealPivot,p96_real_embed_apply,p96MassCoeff]
  change _ = _ * (_ * _)
  ring

theorem p96_real_core_span_is_pivot_span (b : TreeN) :
    Submodule.span ℝ (Set.range (fun p : p96RealMeanFreeCore (TreeN.succ (TreeN.succ b)) =>
      p96RealMassEmbed _ p.val)) =
    Submodule.span ℝ (Set.range (fun i : Word (Child (TreeN.succ (TreeN.succ b))) × Child (TreeN.succ b) =>
      p96RealPivot (TreeN.succ b) i.1 i.2)) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨p,rfl⟩
    change p96RealMassEmbed _ p.val ∈ _
    rw [p96_real_pivot_expansion b p.val p.property.1 p.property.2]
    apply Submodule.sum_mem
    intro u _
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range_self (u,j))
  · apply Submodule.span_le.2
    rintro _ ⟨⟨u,j⟩,rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨p3coContrastMode _ u j,p96_pivot_balanced _ u j,p96_pivot_root_zero _ u j⟩,rfl⟩

theorem p96_real_meanFreeCompletion_eq_pivotClosure (b : TreeN) :
    p96RealMeanFreeCompletion (TreeN.succ (TreeN.succ b)) =
      (Submodule.span ℝ
        (Set.range (fun i : Word (Child (TreeN.succ (TreeN.succ b))) × Child (TreeN.succ b) =>
          p96RealPivot (TreeN.succ b) i.1 i.2))).topologicalClosure := by
  unfold p96RealMeanFreeCompletion
  rw [p96_real_core_span_is_pivot_span]

end

end CNNAComparison.InverseHaar
