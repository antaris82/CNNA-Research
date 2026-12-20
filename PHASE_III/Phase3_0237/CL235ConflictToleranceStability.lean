import Phase3_0237.CL235ConflictCost

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ConflictToleranceStability
open MeanResponse JoinedMean SharedTicks JoinedStar

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "R" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "P" => D1 p i
local notation "K" => keep p i

theorem cancel_budget (x y e : R) (h : x + y ≤ y + e) : x ≤ e := by
    have hh := TreeR.add_le_add_right (-y) h
    rw [add_assoc,add_neg_cancel,add_zero,add_comm y e,add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

theorem loss_budget (a b w : H) (e : R) :
    ConflictCost.loss p a b w ≤ E (contrast p a b) + e ↔
      E (D w (mean p a b)) ≤ e := by
    rw [ConflictCost.gap]
    constructor
    · exact cancel_budget _ _ _
    · intro h
      rw [add_comm (E (contrast p a b)) e]
      exact TreeR.add_le_add_right _ h

theorem fits_budget (a b w : H) (e : R)
    (h : ConflictCost.Fits p a b w (E (contrast p a b) + e)) :
    E (D w (mean p a b)) ≤ e :=
    (loss_budget p a b w e).mp (ConflictCost.ceiling p a b w _ h.1 h.2)

theorem full_budget (x w : H) (e : R)
    (h : ConflictCost.Fits p (first p x) (second p i x) w (ConflictCost.F p i x + e)) :
    E (D w (K x)) ≤ e :=
    fits_budget p _ _ w e h

theorem shared_budget (x w : H) (e : R)
    (h : ConflictCost.Fits p (P (first p x)) (P x) w (ConflictCost.shared p i x + e)) :
    E (D w (P (K x))) ≤ e := by
    rw [ConflictCost.mean_read]
    rw [ConflictCost.shared,ConflictCost.contrast_read] at h
    exact fits_budget p _ _ w e h

theorem stable_sharp :
    ConflictCost.Fits p (first p (z p i)) (second p i (z p i))
      (omegaHaarCompletion_zero p) (ConflictCost.F p i (z p i) + 𝟙) ∧
    E (D (omegaHaarCompletion_zero p) (K (z p i))) = 𝟙 := by
    have ht : first p (z p i) = z p i := z_first p i
    have hs : second p i (z p i) = z p i := z_second p i
    have hz : K (z p i) = z p i := retained p i
    have he : E (D (omegaHaarCompletion_zero p) (z p i)) = 𝟙 := by
      rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_zero_left,zero_add,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_zero_right,zero_add,neg_neg,z_unit]
    constructor
    · unfold ConflictCost.Fits
      rw [ht,hs,(ConflictCost.stable_unit p i).2,zero_add,he]
      exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    · rw [hz,he]

end LocalStar.Rootless.ConflictToleranceStability
