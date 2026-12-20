import Phase3_0231.CL229OtherPower

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PowerReverse
open StarCompression StarStride StarResonance OtherPower RootLayer

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "U" => r163EdgeUnit
local notation "R" => omegaHaarCompletion_rebase
local notation "C" => childMirror

theorem twist (a : N) (n m r : TreeN) (x y : H a) :
    B a (C a n m x) (orbit a n m r y) = B a (orbit a n m r x) (C a n m y) := by
    induction r generalizing x y with
    | nil => exact child_self a n m x y
    | cons i r ih =>
      cases i
      have h (z : H a) : B a (C a n m x) (turn a n m z) =
          B a (turn a n m x) (C a n m z) :=
        (omegaHaarCompletion_reflection_selfAdjoint a (r249Base a n) (C a n m x) (C a n m z)).symm
      change B a (C a n m x) (turn a n m (orbit a n m r y)) =
        B a (turn a n m (orbit a n m r x)) (C a n m y)
      rw [h,← child_self,ih,StarTail.orbit_shift]

theorem root_neg (a : N) (n m c : TreeN) :
    C a n m (U a (a,c)) = G a (U a (a,c)) := by
    apply omegaHaarCompletion_pair_ext a
    intro x
    rw [child_read,star_root,omegaHaarCompletion_pair_zero_right,mul_zero,
        zero_add,omegaHaarCompletion_pair_neg_right]

theorem root_symmetry (a : N) (n m r c d : TreeN) :
    B a (orbit a n m r (U a (a,c))) (U a (a,d)) =
      B a (U a (a,c)) (orbit a n m r (U a (a,d))) := by
    have h := twist a n m r (U a (a,c)) (U a (a,d))
    rw [root_neg,root_neg,omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right] at h
    have he := congrArg (fun z : TreeR QStar => -z) h
    rw [neg_neg,neg_neg] at he
    exact he.symm

theorem power_symmetry (p a : N) (n m r c d : TreeN) :
    B p (power p a n m r (U p (a,c))) (U p (a,d)) =
      B p (U p (a,c)) (power p a n m r (U p (a,d))) := by
    unfold power
    rw [rebase_unit p a,rebase_unit p a,← rebase_unit a p (a,c),← rebase_unit a p (a,d),
        r73_haarPair_rebase,r73_haarPair_rebase,root_symmetry]

end LocalStar.Rootless.PowerReverse
