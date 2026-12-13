import Rootless_Global.G708HaarAlgebraComplexClassification
import Rootless_Global.G718HaarUnrestrictedFixedVectors

open CSR ListOps

namespace LocalStar.Rootless.Run2B05

private theorem allowed_of_localHistory (R : R185Region)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    r185RegionExpr R (r186HistoryExpr L) → r186HistoryAllowed R L := by
  induction L with
  | nil =>
    intro _ x hx
    exact hx.elim
  | cons x xs ih =>
    intro h y hy
    change ((R x.1 ∧ True) ∧ (R x.2 ∧ True)) ∧
      r185RegionExpr R (r186HistoryExpr xs) at h
    cases hy with
    | inl hxy =>
      cases hxy
      exact ⟨h.1.1.1, h.1.2.1⟩
    | inr hys => exact ih h.2 y hys

theorem listedSteps_fix_edge (p o : OmegaNode TreeN.zero)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (c : TreeN)
    (hc : TreeN.PathLE (r185ExprArityBound (r186HistoryExpr L)) c)
    (x : OmegaHaarAnchorIndex × OmegaHaarAnchorIndex) (hx : InL x L) :
    omegaHaarCompletion_responseStep p x.1 x.2 (r163EdgeUnit p (o,c)) =
      r163EdgeUnit p (o,c) := by
  have hr := r185Expr_omit_largeLabel o (r186HistoryExpr L) c hc
  have ha := allowed_of_localHistory (r185OmitRegion (o,c)) L hr x hx
  exact r186Step_commonKernel_fixed p x.1 x.2 (r163EdgeUnit p (o,c))
    (r185Omitted_unit_zero p x.1 (o,c) ha.1)
    (r185Omitted_unit_zero p x.2 (o,c) ha.2)

theorem finite_steps_miss_full_fixed_predicate (p o : OmegaNode TreeN.zero)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    ∃ U : OmegaHaarNamedEnergyCompletion p,
      omegaHaarCompletion_pair p U U = 𝟙 ∧
      (∀ x, InL x L → omegaHaarCompletion_responseStep p x.1 x.2 U = U) ∧
      ¬ (∀ a d, omegaHaarCompletion_responseStep p a d U = U) := by
  let c := r185ExprArityBound (r186HistoryExpr L)
  let U := r163EdgeUnit p (o,c)
  have hu : omegaHaarCompletion_pair p U U = 𝟙 := r163EdgeUnit_pair_self p (o,c)
  refine ⟨U, hu, listedSteps_fix_edge p o L c (TreeN.le_refl c), ?_⟩
  intro hall
  have hz := r186AllStepFixed_zero p U hall
  rw [hz, omegaHaarCompletion_pair_zero_left] at hu
  exact TreeR.zero_ne_one hu

#print axioms listedSteps_fix_edge
#print axioms finite_steps_miss_full_fixed_predicate

end LocalStar.Rootless.Run2B05
