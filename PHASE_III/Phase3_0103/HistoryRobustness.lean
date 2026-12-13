import Phase3_0102.MonitoredAngleIteration

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "R" => omegaHaarCompletion_residual p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "E" => omegaHaarCompletion_energy p
local notation "N" => r85D_energyNorm p
local notation "D" => r86C_haarDist p
local notation "Z" => omegaHaarCompletion_zero p
local notation "diff" => omegaHaarCompletion_difference p
local notation "ev" => r181AlgebraRep p
local notation "T" => (fun L U => r181ResponseEval p (r186HistoryExpr L) U)

private theorem distZero (U : H) : D U Z = N U := by
  unfold r86C_haarDist
  have h : diff U Z = U := by
    apply omegaHaarCompletion_pair_ext p
    intro V
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [h]

theorem p3da_algebra_difference (C : R181ResponseAlgebra p) (U V : H) :
    ev C (diff U V) = diff (ev C U) (ev C V) := by
  change ev C (omegaHaarCompletion_add p U (omegaHaarCompletion_neg p V)) =
    omegaHaarCompletion_add p (ev C U) (omegaHaarCompletion_neg p (ev C V))
  rw [← r177Scale_negOne p V,r181AlgebraRep_add,r181AlgebraRep_scale,r177Scale_negOne]

theorem p3da_history_dist (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U V : H) :
    D (T L U) (T L V) = D U V := by
  unfold r86C_haarDist
  let C := r181AlgebraClass p (r186HistoryExpr L)
  change N (diff (ev C U) (ev C V)) = N (diff U V)
  rw [← p3da_algebra_difference]
  exact p3cy_history_norm p L (diff U V)

theorem p3da_residual_energy_le (a : OmegaHaarAnchorIndex) (U : H) : E (R a U) ≤ E U := by
  have hh := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (P a U)) (TreeR.le_refl (E (R a U)))
  rw [zero_add,← omegaHaarCompletion_reminimize_pythagoras] at hh
  exact hh

theorem p3da_residual_norm_le (a : OmegaHaarAnchorIndex) (U : H) : N (R a U) ≤ N U := by
  unfold r85D_energyNorm
  exact r85D_sqrt_mono _ _ (omegaHaarCompletion_energy_nonneg p _) (omegaHaarCompletion_energy_nonneg p _) (p3da_residual_energy_le p a U)

theorem p3da_residual_dist_le (a : OmegaHaarAnchorIndex) (U V : H) : D (R a U) (R a V) ≤ D U V := by
  unfold r86C_haarDist
  rw [← p3cx_complement_eval p a U,← p3cx_complement_eval p a V,← p3da_algebra_difference,p3cx_complement_eval]
  exact p3da_residual_norm_le p a (diff U V)

theorem p3da_history_residual_dist_le (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U V : H) :
    D (R a (T L U)) (R a (T L V)) ≤ D U V := by
  rw [← p3da_history_dist p L U V]
  exact p3da_residual_dist_le p a _ _

theorem p3da_norm_transfer (U V : H) : N U ≤ D U V + N V := by
  have h := r87C_haarDist_triangle p U V Z
  rw [distZero,distZero] at h
  exact h

theorem p3da_history_robust (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U V : H) :
    N (R a (T L U)) ≤ D U V + N (R a (T L V)) ∧
    N (R a (T L V)) ≤ D U V + N (R a (T L U)) := by
  constructor
  · exact TreeR.le_trans (p3da_norm_transfer p _ _) (TreeR.add_le_add_right _ (p3da_history_residual_dist_le p a L U V))
  · have h := p3da_history_residual_dist_le p a L V U
    rw [r87C_haarDist_comm p V U] at h
    exact TreeR.le_trans (p3da_norm_transfer p _ _) (TreeR.add_le_add_right _ h)

theorem p3da_repeat_iterate (a d : OmegaHaarAnchorIndex) (n : TreeN) (U : H) :
    T (p3czRepeatStep a d n) U = omegaHaarCompletion_responseIterate p a d n U := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change r181ResponseEval p (r186ReflectionExpr a) (r181ResponseEval p (r186ReflectionExpr d)
      (T (p3czRepeatStep a d n) U)) = omegaHaarCompletion_responseIterate p a d (TreeN.succ n) U
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,ih,omegaHaarCompletion_responseIterate_succ] <;> rfl

theorem p3da_iterate_robust (a d : OmegaHaarAnchorIndex) (n : TreeN) (U V : H) :
    N (R a (omegaHaarCompletion_responseIterate p a d n U)) ≤ D U V + N (R a (omegaHaarCompletion_responseIterate p a d n V)) ∧
    N (R a (omegaHaarCompletion_responseIterate p a d n V)) ≤ D U V + N (R a (omegaHaarCompletion_responseIterate p a d n U)) := by
  have h := p3da_history_robust p a (p3czRepeatStep a d n) U V
  rw [p3da_repeat_iterate p a d n U,p3da_repeat_iterate p a d n V] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3da_algebra_difference
#print axioms LocalStar.Rootless.p3da_history_dist
#print axioms LocalStar.Rootless.p3da_residual_energy_le
#print axioms LocalStar.Rootless.p3da_residual_norm_le
#print axioms LocalStar.Rootless.p3da_residual_dist_le
#print axioms LocalStar.Rootless.p3da_history_residual_dist_le
#print axioms LocalStar.Rootless.p3da_norm_transfer
#print axioms LocalStar.Rootless.p3da_history_robust
#print axioms LocalStar.Rootless.p3da_repeat_iterate
#print axioms LocalStar.Rootless.p3da_iterate_robust
