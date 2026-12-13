import Phase3_0101.HistoryPersistence

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "R" => omegaHaarCompletion_residual p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "T" => (fun L U => r181ResponseEval p (r186HistoryExpr L) U)
local notation "E" => omegaHaarCompletion_energy p

def p3cyMonitoredState (a : OmegaHaarAnchorIndex) (U : H) : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex) → H
  | [] => U
  | x::L => P a (T [x] (p3cyMonitoredState a U L))

def p3cyMonitoredLoss (a : OmegaHaarAnchorIndex) (U : H) : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex) → TreeR QStar
  | [] => 𝟘
  | x::L => E (R a (T [x] (p3cyMonitoredState p a U L))) + p3cyMonitoredLoss a U L

theorem p3cy_monitored_energy_budget (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    E U = E (p3cyMonitoredState p a U L) + p3cyMonitoredLoss p a U L := by
  induction L with
  | nil =>
    change E U = E U + 𝟘
    rw [add_zero]
  | cons x L ih =>
    change E U = E (P a (T [x] (p3cyMonitoredState p a U L))) + (E (R a (T [x] (p3cyMonitoredState p a U L))) + p3cyMonitoredLoss p a U L)
    rw [← add_assoc,← omegaHaarCompletion_reminimize_pythagoras,r186History_energy]
    exact ih

theorem p3cy_monitored_loss_nonneg (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    𝟘 ≤ p3cyMonitoredLoss p a U L := by
  induction L with
  | nil => exact TreeR.le_refl _
  | cons x L ih =>
    change 𝟘 ≤ E (R a (T [x] (p3cyMonitoredState p a U L))) + p3cyMonitoredLoss p a U L
    have hh := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (R a (T [x] (p3cyMonitoredState p a U L)))) ih
    rw [zero_add] at hh
    exact hh

theorem p3cy_monitored_energy_le (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    E (p3cyMonitoredState p a U L) ≤ E U := by
  have hh := TreeR.add_le_add_left (E (p3cyMonitoredState p a U L)) (p3cy_monitored_loss_nonneg p a U L)
  rw [add_zero,← p3cy_monitored_energy_budget] at hh
  exact hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cyMonitoredState
#print axioms LocalStar.Rootless.p3cyMonitoredLoss
#print axioms LocalStar.Rootless.p3cy_monitored_energy_budget
#print axioms LocalStar.Rootless.p3cy_monitored_loss_nonneg
#print axioms LocalStar.Rootless.p3cy_monitored_energy_le
