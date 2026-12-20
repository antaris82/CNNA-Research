import WordBoundDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RegionalWrite
open WordBound

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "A" => omegaHaarCompletion_add

theorem word_distance (p : N) (w : Schedule) (x y : H p) :
    E p (D p (run p w x) (run p w y)) = E p (D p x y) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        run_pair,run_pair,run_pair,run_pair]

theorem split_pair (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    B p x y = B p (P p a x) (P p a y) + B p (R p a x) (R p a y) := by
    calc
      _ = B p (A p (P p a x) (R p a x)) (A p (P p a y) (R p a y)) := by
        rw [omegaHaarCompletion_residual_decompose,omegaHaarCompletion_residual_decompose]
      _ = _ := by
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_reminimize_residual_pair_zero,
          omegaHaarCompletion_pair_comm p (R p a x) (P p a y),
          omegaHaarCompletion_reminimize_residual_pair_zero,add_zero,zero_add]

theorem word_split (p : N) (a : OmegaHaarAnchorIndex) (w : Schedule) (x y : H p) :
    B p x y = B p (P p a (run p w x)) (P p a (run p w y)) +
      B p (R p a (run p w x)) (R p a (run p w y)) := by
    rw [← split_pair,run_pair]

theorem record_distance_le (p : N) (a : OmegaHaarAnchorIndex) (w : Schedule) (x y : H p) :
    E p (D p (P p a (run p w x)) (P p a (run p w y))) ≤ E p (D p x y) := by
    rw [← omegaHaarCompletion_reminimize_difference,← word_distance p w x y]
    exact omegaHaarCompletion_reminimize_energy_le p a _

theorem orthogonal_energy (p : N) (x y : H p) (h : B p x y = 𝟘) :
    E p (D p x y) = E p x + E p y := by
    have ht : B p y x = 𝟘 := by rw [omegaHaarCompletion_pair_comm,h]
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      h,ht,neg_zero,add_zero,zero_add,neg_neg,
      omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem orthogonal_record_budget (p : N) (a : OmegaHaarAnchorIndex) (w : Schedule) (x y : H p)
    (h : B p (P p a (run p w x)) (P p a (run p w y)) = 𝟘) :
    E p (P p a (run p w x)) + E p (P p a (run p w y)) ≤ E p (D p x y) := by
    rw [← orthogonal_energy p _ _ h]
    exact record_distance_le p a w x y

theorem equal_residual_overlap (p : N) (a : OmegaHaarAnchorIndex) (w : Schedule) (x y : H p)
    (h : B p (P p a (run p w x)) (P p a (run p w y)) = 𝟘)
    (hr : R p a (run p w x) = R p a (run p w y)) :
    B p x y = E p (R p a (run p w y)) := by
    rw [word_split p a w x y,h,hr,zero_add,omegaHaarCompletion_pair_self]

end LocalStar.Rootless.RegionalWrite
