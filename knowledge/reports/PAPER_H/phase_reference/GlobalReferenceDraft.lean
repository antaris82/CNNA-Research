import GlobalConflictDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.GlobalReference
open Frontier OtherRoot JoinedStar PairLimits

local notation "N" => OmegaNode TreeN.zero
variable (p : N)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "Z" => omegaHaarCompletion_zero p
local notation "D" => omegaHaarCompletion_difference p

theorem global_fixed_zero (x : H) (h : ∀ a n, move p a n n x = x) : x = Z := by
    have hg : Growing (fun n => n) := fun k => ⟨k,fun n hn => hn⟩
    apply GlobalConflict.only_zero p (fun n => n) (fun n => n) (fun n => n) x hg
      (fun n => TreeN.le_refl n) (fun n => TreeN.le_refl n)
    intro a n ha
    unfold GlobalConflict.cube triple
    change omegaHaarCompletion_reminimize p (r249Base a n)
      (move p (omegaParent TreeN.zero a) n n (move p (omegaParent TreeN.zero a) n n (move p (omegaParent TreeN.zero a) n n x))) =
      omegaHaarCompletion_reminimize p (r249Base a n) (move p a n n (move p a n n (move p a n n x)))
    rw [h,h,h,h,h,h]

theorem fixed_of_read (a : N) (n m : TreeN) (x : H)
    (h : ∀ y, B x (move p a n m y) = B x y) : move p a n m x = x := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,move_pair,
      omegaHaarCompletion_pair_comm p (move p a n m x) x,h,add_neg_cancel]

theorem global_read_zero (x : H) (h : ∀ a n y, B x (move p a n n y) = B x y) : x = Z :=
    global_fixed_zero p x (fun a n => fixed_of_read p a n n x (h a n))

theorem no_unit_ref (x : H) (hx : B x x = 𝟙) :
    ¬ (∀ a n y, B x (move p a n n y) = B x y) := by
    intro h
    rw [global_read_zero p x h,omegaHaarCompletion_pair_zero_left] at hx
    exact TreeR.zero_ne_one hx

end LocalStar.Rootless.GlobalReference
