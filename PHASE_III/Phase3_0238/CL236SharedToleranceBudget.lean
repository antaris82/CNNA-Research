import Phase3_0238.CL236SharedConflict

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SharedToleranceBudget
open JoinedStar SharedTicks JoinedMean

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "U" => E0 p
local notation "P" => D1 p i
local notation "M" => keep p i
local notation "Q" => SharedConflict.optimum p i
local notation "J" => SharedConflict.loss p i

def upperDev (x w : H) := D (U w) (U (Q x))
def sharedDev (x w : H) := D (P w) (P (M x))

theorem shared_projects_upper (x w : H) :
    P (upperDev p i x w) = sharedDev p i x w := by
    change P (D (U w) (U (Q x))) = D (P w) (P (M x))
    have h (a b : H) : P (D a b) = D (P a) (P b) :=
      omegaHaarCompletion_reminimize_difference p _ a b
    rw [h,shared_read,shared_read,SharedConflict.lower_read]

theorem exact_budget (x w : H) (e : F) :
    J x w ≤ J x (Q x) + e ↔
      E (upperDev p i x w) + E (sharedDev p i x w) ≤ e := by
    have hh := SharedConflict.excess p i x w
    rw [← SharedConflict.attained,SharedConflict.lower_read] at hh
    rw [hh]
    change J x (Q x) + (E (upperDev p i x w) + E (sharedDev p i x w)) ≤ J x (Q x) + e ↔ _
    constructor
    · intro h
      have hh := TreeR.add_le_add_right (-(J x (Q x))) h
      have hc (v : F) : (J x (Q x) + v) + -(J x (Q x)) = v := by
        rw [add_comm (J x (Q x)) v,add_assoc,add_neg_cancel,add_zero]
      rw [hc,hc] at hh
      exact hh
    · intro h
      exact TreeR.add_le_add (TreeR.le_refl _) h

theorem upper_budget (x w : H) (e : F) (h : J x w ≤ J x (Q x) + e) :
    E (upperDev p i x w) ≤ e := by
    have h0 := TreeR.add_le_add (TreeR.le_refl (E (upperDev p i x w)))
      (omegaHaarCompletion_energy_nonneg p (sharedDev p i x w))
    rw [add_zero] at h0
    exact TreeR.le_trans h0 ((exact_budget p i x w e).mp h)

theorem shared_budget (x w : H) (e : F) (h : J x w ≤ J x (Q x) + e) :
    E (sharedDev p i x w) + E (sharedDev p i x w) ≤ e := by
    have h0 : E (P (upperDev p i x w)) ≤ E (upperDev p i x w) :=
      omegaHaarCompletion_reminimize_energy_le p _ _
    rw [shared_projects_upper] at h0
    exact TreeR.le_trans (TreeR.add_le_add h0 (TreeR.le_refl _)) ((exact_budget p i x w e).mp h)

theorem shared_only (x w : H) (h : P (upperDev p i x w) = upperDev p i x w) :
    J x w = J x (Q x) + (E (sharedDev p i x w) + E (sharedDev p i x w)) := by
    have hdev : upperDev p i x w = sharedDev p i x w :=
      h.symm.trans (shared_projects_upper p i x w)
    have hh := SharedConflict.excess p i x w
    rw [← SharedConflict.attained,SharedConflict.lower_read] at hh
    change J x w = J x (Q x) + (E (upperDev p i x w) + E (sharedDev p i x w)) at hh
    rw [hdev] at hh
    exact hh

end LocalStar.Rootless.SharedToleranceBudget
