import Phase3_0231.CL229OtherRoot
import Phase3_0231.CL229SignMask

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.TurnBound
open StarCompression OtherRoot RootLayer SignMask

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_difference
local notation "U" => r163EdgeUnit
local notation "δ" => r73HaarSqDist

def base (a : N) (c : TreeN) : TreeN := TreeN.maxN (ArityEmbedding.bound (labels a)) c

theorem estimate (p u a : N) (c n m : TreeN)
    (hn : TreeN.PathLE (base a c) n) (hnm : TreeN.PathLE n m) :
    δ p (move p u n m (U p (a,c))) (flip p (row u) (U p (a,c))) ≤
      ofQ (twice (twice (twice (inv (r249P n))))) := by
    have hc := TreeN.le_of_maxN_le_right hn
    let j : Child (r248Arity n) := ⟨c, TreeN.lt_succ_of_le (TreeN.le_trans hc (TreeN.le_succ n))⟩
    rw [SignMask.edge]
    by_cases h : u = a
    · subst u
      rw [ite_eq_left (show row a (a,c).1 = true from decide_eq_true rfl)]
      have hh : G p (U p (a,c)) = omegaHaarCompletion_rebase a p (G a (U a (a,c))) := by
        rw [omegaHaarCompletion_rebase_neg,rebase_unit]
      rw [move,rebase_unit,hh,rebase_distance]
      exact root_bound a n m j
    · rw [ite_eq_right (show ¬ row u (a,c).1 = true from fun he => h (of_decide_eq_true he))]
      exact TreeR.le_trans (other_comparison p u a c n m h (TreeN.le_of_maxN_le_left hn) hc hnm)
        (root_bound a n m j)

theorem estimate_le (p u a : N) (c n m k : TreeN) (hk : TreeN.PathLE (base a c) k)
    (hkn : TreeN.PathLE k n) (hnm : TreeN.PathLE n m) :
    δ p (move p u n m (U p (a,c))) (flip p (row u) (U p (a,c))) ≤
      ofQ (twice (twice (twice (inv (r249P k))))) := by
    apply TreeR.le_trans (estimate p u a c n m (TreeN.le_trans hk hkn) hnm)
    have hq : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hp : r249P k ≤ r249P n := TOField.natCast_le
        (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hkn))
    have hj := TOField.inv_le_inv hq hp
    have h1 := TOField.add_le_add hj hj
    have h2 := TOField.add_le_add h1 h1
    exact TreeR.ofQ_le_ofQ (TOField.add_le_add h2 h2)

theorem move_neg (p u : N) (n m : TreeN) (x : H p) :
    move p u n m (G p x) = G p (move p u n m x) := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_left,
      omegaHaarCompletion_pair_neg_right,move_pair,move_pair,move_pair,move_pair,
      omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_neg_left,
      neg_neg,add_neg_cancel]

end LocalStar.Rootless.TurnBound
