import GlobalConflictDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.Microscopic
open Frontier MaskLimit OtherRoot SignMask

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r73HaarSqDist
local notation "L" => TreeN.PathLE
local notation "conv" => OmegaHaarCompletionConverges

variable (p : N) (a : TreeN → N) (b m : TreeN → TreeN)

def after (X : TreeN → H p → H p) (n : TreeN) (x : H p) :=
  pulse p a b m n (X n x)

theorem pullback (X : TreeN → H p → H p) (V : H p → H p)
    (hx : Strong p X V) (hs : ∀ y, ∃ z, V z = y)
    (hy : Strong p (after p a b m X) V) :
    Strong p (pulse p a b m) (fun x => x) := by
  intro y
  obtain ⟨z,rfl⟩ := hs y
  apply (r73_haarConverges_iff_sqDist _ _ _).mpr
  intro k
  obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (hx z) (s (s k))
  obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (hy z) (s (s k))
  refine ⟨TreeN.maxN i j,fun n hn => ?_⟩
  apply close p _ _ (after p a b m X n z) k
  · exact hj n (TreeN.le_of_maxN_le_right hn)
  · unfold after pulse
    rw [SignMask.iso p _ (move_pair p (a n) (b n) (m n))]
    exact hi n (TreeN.le_of_maxN_le_left hn)

theorem adjacent_iff (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (X : TreeN → H p → H p) (V : H p → H p)
    (hx : Strong p X V) (hs : ∀ y, ∃ z, V z = y) :
    Strong p (after p a b m X) V ↔ Leaves a := by
  constructor
  · intro hy
    exact (identity_iff p a b m hb hm).mp (pullback p a b m X V hx hs hy)
  · intro ha x
    exact GlobalConflict.varying p (pulse p a b m) (fun y => y)
      (fun n => move_pair p (a n) (b n) (m n))
      ((identity_iff p a b m hb hm).mpr ha) _ _ (hx x)

theorem edge_jump (u : N) (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (X : TreeN → H p) (x : H p) (hx : conv p X x) (c : TreeN) :
    TreeR.ConvergesTo (fun n => r164EdgeCoord p (move p u (b n) (m n) (X n)) (u,c))
      (-(r164EdgeCoord p x (u,c))) := by
  have ha := GlobalConflict.varying p _ _ (fun n => move_pair p u (b n) (m n))
    (fixed_root p b m hb hm u) X x hx
  have h := PairLimits.both p _ _ _ _ ha (PairLimits.fixed p (r163EdgeUnit p (u,c)))
  change TreeR.ConvergesTo _ (r164EdgeCoord p (SignMask.flip p (row u) x) (u,c)) at h
  rw [coord,sign,ite_eq_left (show row u (u,c).1 = true from decide_eq_true rfl)] at h
  exact h

theorem vanishing_row (u : N) (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (X : TreeN → H p) (x : H p) (hx : conv p X x)
    (hy : conv p (fun n => move p u (b n) (m n) (X n)) x) (c : TreeN) :
    r164EdgeCoord p x (u,c) = 𝟘 := by
  have he : r164EdgeCoord p x (u,c) = -(r164EdgeCoord p x (u,c)) :=
    TreeR.limit_unique (PairLimits.both p _ _ _ _ hy (PairLimits.fixed p (r163EdgeUnit p (u,c))))
      (edge_jump p b m u hb hm X x hx c)
  have hz : r164EdgeCoord p x (u,c) + r164EdgeCoord p x (u,c) = 𝟘 :=
    (congrArg (fun z => r164EdgeCoord p x (u,c) + z) he).trans (add_neg_cancel _)
  rw [← one_mul (r164EdgeCoord p x (u,c)),← MeanResponse.half_sum,
      right_distrib,← left_distrib,hz,mul_zero]

end LocalStar.Rootless.Microscopic
