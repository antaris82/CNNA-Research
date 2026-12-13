import Rootless_Global.G717HaarRegionalDynamics
import ConsolidatedR87.MetricComplexRoot
import Phase3_0100.DetectorResponse

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "R" => omegaHaarCompletion_residual p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "T" => (fun L U => r181ResponseEval p (r186HistoryExpr L) U)
local notation "N" => r85D_energyNorm p
local notation "D" => r86C_haarDist p
local notation "Z" => omegaHaarCompletion_zero p

private theorem differenceZero (U : H) : omegaHaarCompletion_difference p U Z = U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

private theorem normDistanceZero (U : H) : D U Z = N U := by
  unfold r86C_haarDist
  rw [differenceZero]

theorem p3cy_history_norm (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U : H) : N (T L U) = N U := by
  unfold r85D_energyNorm
  rw [r186History_energy]

def p3cyHistoryDefect (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U : H) : TreeR QStar :=
  D (R a (T L U)) (T L (R a U))

theorem p3cy_history_defect_nonneg (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U : H) :
    𝟘 ≤ p3cyHistoryDefect p a L U := r86C_haarDist_nonneg p _ _

theorem p3cy_history_leakage_bound (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U : H) :
    N (R a (T L U)) ≤ p3cyHistoryDefect p a L U + N (R a U) := by
  have h := r87C_haarDist_triangle p (R a (T L U)) (T L (R a U)) Z
  rw [normDistanceZero,normDistanceZero,p3cy_history_norm] at h
  exact h

theorem p3cy_history_local_defect_zero (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed (r185ConeRegion a) L) (U : H) : p3cyHistoryDefect p a L U = 𝟘 := by
  have hc := r186History_commutes p (r185ConeRegion a) L h (r181AlgebraClass p (.sector a)) (r186Cone_parent_dual p a) U
  change P a (T L U) = T L (P a U) at hc
  apply (r86C_haarDist_zero_iff p _ _).mpr
  change omegaHaarCompletion_add p (T L U) (omegaHaarCompletion_neg p (P a (T L U))) =
    T L (omegaHaarCompletion_add p U (omegaHaarCompletion_neg p (P a U)))
  dsimp only at hc ⊢; rw [hc,← r177Scale_negOne p (P a U),r181ResponseEval_add,r181ResponseEval_scale,r177Scale_negOne]

def p3cyHistoryBudget (a : OmegaHaarAnchorIndex) (U : H) : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex) → TreeR QStar
  | [] => 𝟘
  | x::L => p3cyHistoryDefect p a [x] (T L U) + p3cyHistoryBudget a U L

theorem p3cy_history_budget_bound (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    N (R a (T L U)) ≤ p3cyHistoryBudget p a U L + N (R a U) := by
  induction L with
  | nil =>
    change N (R a U) ≤ 𝟘 + N (R a U)
    rw [zero_add]
    exact TreeR.le_refl _
  | cons x L ih =>
    change N (R a (T [x] (T L U))) ≤ (p3cyHistoryDefect p a [x] (T L U) + p3cyHistoryBudget p a U L) + N (R a U)
    rw [add_assoc]
    exact TreeR.le_trans (p3cy_history_leakage_bound p a [x] (T L U)) (TreeR.add_le_add_left _ ih)

theorem p3cy_history_budget_nonneg (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    𝟘 ≤ p3cyHistoryBudget p a U L := by
  induction L with
  | nil => exact TreeR.le_refl _
  | cons x L ih =>
    change 𝟘 ≤ p3cyHistoryDefect p a [x] (T L U) + p3cyHistoryBudget p a U L
    have hb := TreeR.add_le_add (p3cy_history_defect_nonneg p a [x] (T L U)) ih
    rw [zero_add] at hb
    exact hb

theorem p3cy_history_persistent_energy (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (hU : P a U = U) : omegaHaarCompletion_energy p (R a (T L U)) ≤ p3cyHistoryBudget p a U L * p3cyHistoryBudget p a U L := by
  have hr : R a U = Z := by
    change omegaHaarCompletion_difference p U (P a U) = Z
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr hU.symm
  have hb := p3cy_history_budget_bound p a U L
  rw [hr,(r85D_energyNorm_zero_iff p Z).mpr rfl,add_zero] at hb
  have hh := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p (R a (T L U))) hb
  have hh' := TreeR.mul_le_mul_of_nonneg_left (p3cy_history_budget_nonneg p a U L) hb
  rw [mul_comm (p3cyHistoryBudget p a U L) (N (R a (T L U)))] at hh'
  have hs := TreeR.le_trans hh hh'
  rw [r85D_energyNorm_square] at hs
  exact hs

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cy_history_norm
#print axioms LocalStar.Rootless.p3cyHistoryDefect
#print axioms LocalStar.Rootless.p3cy_history_defect_nonneg
#print axioms LocalStar.Rootless.p3cy_history_leakage_bound
#print axioms LocalStar.Rootless.p3cy_history_local_defect_zero
#print axioms LocalStar.Rootless.p3cyHistoryBudget
#print axioms LocalStar.Rootless.p3cy_history_budget_bound
#print axioms LocalStar.Rootless.p3cy_history_budget_nonneg
#print axioms LocalStar.Rootless.p3cy_history_persistent_energy
