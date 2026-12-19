import ConflictCostDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SphereMean
open MeanResponse ConflictCost

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "Z" => omegaHaarCompletion_zero p

theorem expand (x y : H) :
    E (D x y) = (E x + E y) + -(B x y + B x y) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_comm p y x,neg_add,neg_neg,add_comm (-(B x y)) (E y),
        add_add_add_comm,neg_add]

theorem distance (u w : H) (r : R) (hw : E w = E u) :
    E (D w (S r u)) = E (D u (S r u)) + r * E (D w u) := by
    rw [expand,expand,expand,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_self,hw,
        ← left_distrib,← left_distrib,left_distrib r (E u + E u),mul_neg,
        ← add_assoc,add_assoc (E u + E (S r u)),neg_add_cancel,add_zero]

theorem gap_sphere (a b u w : H) (r : R) (hm : mean p a b = S r u)
    (hw : E w = E u) :
    loss p a b w = loss p a b u + r * E (D w u) := by
    rw [gap,gap,hm,distance p u w r hw,add_assoc,add_comm (r * E (D w u)),← add_assoc]

theorem least (a b u w : H) (r : R) (hm : mean p a b = S r u)
    (hw : E w = E u) (hr : 𝟘 ≤ r) :
    loss p a b u ≤ loss p a b w := by
    have h := TreeR.mul_le_mul_of_nonneg_left hr (omegaHaarCompletion_energy_nonneg p (D w u))
    rw [mul_zero] at h
    have hl := TreeR.add_le_add (TreeR.le_refl (loss p a b u)) h
    rw [add_zero,← gap_sphere p a b u w r hm hw] at hl
    exact hl

theorem unique (a b u w : H) (r : R) (hm : mean p a b = S r u)
    (hw : E w = E u) (hr : 𝟘 < r) :
    loss p a b w = loss p a b u ↔ w = u := by
    constructor
    · intro he
      have h := gap_sphere p a b u w r hm hw
      rw [he] at h
      have hn : r ≠ 𝟘 := by
        intro h0
        rw [h0] at hr
        exact TreeR.lt_irrefl _ hr
      have hz : r * E (D w u) = 𝟘 := add_left_cancel (h.symm.trans (add_zero _).symm)
      have hd := TreeR.mul_left_cancel_of_ne hn (hz.trans (mul_zero r).symm)
      rw [← omegaHaarCompletion_pair_self] at hd
      exact (omegaHaarCompletion_difference_zero_iff p w u).mp
        ((omegaHaarCompletion_pair_definite p _).mp hd)
    · rintro rfl
      rfl

theorem tied (a b u w : H) (hm : mean p a b = Z) (hw : E w = E u) :
    loss p a b w = loss p a b u := by
    rw [gap,gap,hm,expand,expand,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_zero_right,hw]

theorem scale_budget (a b u : H) (r : R) (hm : mean p a b = S r u)
    (ha : E a = 𝟙) (hb : E b = 𝟙) (hu : E u = 𝟙) :
    r * r + E (contrast p a b) = 𝟙 := by
    have h := symmetric_budget p a b
    rw [hm,omegaHaarCompletion_energy_scale,hu,mul_one,ha,hb,left_distrib,
        mul_one,half_sum] at h
    exact h

end LocalStar.Rootless.SphereMean
