import GlobalConflictDraft
import FiniteEscapeDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.MovingRead
open Frontier MaskLimit OtherRoot SignMask GlobalConflict

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "U" => r163EdgeUnit
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => r249Base
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => r73HaarSqDist
local notation "L" => TreeN.PathLE
local notation "F" => TreeR QStar
local notation "conv" => OmegaHaarCompletionConverges

variable (p : N)

def weak (X : TreeN → H p) (x : H p) :=
  ∀ y, TreeR.ConvergesTo (fun n => B p (X n) y) (B p x y)

theorem tail (X Y : TreeN → H p) (y : H p) (hu : ∀ n, E p (X n) = 𝟙)
    (hy : conv p Y y) :
    TreeR.ConvergesTo (fun n => B p (X n) (Y n) + - B p (X n) y) 𝟘 := by
  intro k
  obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hy (k+k)
  refine ⟨i,fun n hn => ?_⟩
  let a := B p (X n) (Y n) + - B p (X n) y
  have ha := r61C_haarPair_cauchySchwarz p (X n) (omegaHaarCompletion_difference p (Y n) y)
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_self,hu n,one_mul,
      omegaHaarCompletion_pair_self] at ha
  have hd := hi n hn
  rw [sq_symm] at hd
  have h := TreeR.le_trans ha hd
  rw [eps_add,ofQ_mul] at h
  have hb := TreeR.zero_lt_ofQ_eps (K := QStar) k
  constructor
  · rw [zero_add]
    exact FiniteEscape.scalar _ _ hb h
  · have hh := FiniteEscape.scalar (-a) _ hb (by rw [neg_mul,mul_neg,neg_neg]; exact h)
    have ht := TreeR.add_le_add_left a hh
    rw [add_neg_cancel] at ht
    exact ht

theorem variable_test (X Y : TreeN → H p) (x y : H p)
    (hu : ∀ n, E p (X n) = 𝟙) (hx : weak p X x) (hy : conv p Y y) :
    TreeR.ConvergesTo (fun n => B p (X n) (Y n)) (B p x y) := by
  have h := TreeR.converges_add (tail p X Y y hu hy) (hx y)
  rw [zero_add] at h
  simp only [add_assoc,neg_add_cancel,add_zero] at h
  exact h

theorem moving_iso (A : TreeN → H p → H p) (V : H p → H p)
    (ha : ∀ n x y, B p (A n x) (A n y) = B p x y)
    (hs : Strong p A V) (hv : ∀ y, V (V y) = y)
    (ht : ∀ x y, B p (V x) y = B p x (V y))
    (X : TreeN → H p) (x : H p) (hu : ∀ n, E p (X n) = 𝟙) (hx : weak p X x) :
    weak p (fun n => A n (X n)) (V x) := by
  intro y
  have hy := hs (V y)
  rw [hv] at hy
  have hn (n : TreeN) : E p (A n (X n)) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self,ha,omegaHaarCompletion_pair_self,hu]
  have h := tail p (fun n => A n (X n)) _ y hn hy
  simp only [ha] at h
  have he := TreeR.converges_add (TreeR.converges_neg h) (hx (V y))
  rw [neg_zero,zero_add,← ht] at he
  simp only [neg_add,neg_neg] at he
  have hh (a b : F) : (-a + b) + a = b := by
    rw [add_comm (-a) b,add_assoc,neg_add_cancel,add_zero]
  simp only [hh] at he
  exact he

theorem read_row (u v : N) (b m l : TreeN → TreeN) (hb : Growing b) (hl : Growing l)
    (hm : ∀ n, L (b n) (m n)) (X : TreeN → H p) (x : H p)
    (hu : ∀ n, E p (X n) = 𝟙) (hx : weak p X x) (c : TreeN) :
    TreeR.ConvergesTo
      (fun n => r164EdgeCoord p (P p (Q v (l n)) (cube p u (b n) (m n) (X n))) (v,c))
      (sign (row u v) (r164EdgeCoord p x (v,c))) := by
  let A := fun n => cube p u (b n) (m n)
  have he (n : TreeN) (w z : H p) : B p (A n w) (A n z) = B p w z := by
    unfold A cube JoinedStar.triple
    rw [move_pair,move_pair,move_pair]
  have hs : Strong p A (SignMask.flip p (row u)) :=
    fun z => cube_limit p u b m hb hm _ z (PairLimits.fixed p z)
  have hy := moving_iso p A _ he hs (square p _) (SignMask.self p _) X x hu hx
  have hn (n : TreeN) : E p (A n (X n)) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self,he,omegaHaarCompletion_pair_self,hu]
  have h := variable_test p _ _ _ _ hn hy (projection p v l hl c)
  change TreeR.ConvergesTo _ (r164EdgeCoord p (SignMask.flip p (row u) x) (v,c)) at h
  rw [coord] at h
  unfold r164EdgeCoord
  simp only [omegaHaarCompletion_reminimize_selfAdjoint]
  exact h

variable (b m l : TreeN → TreeN) (X : TreeN → H p) (x : H p)

theorem diagonal (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hu : ∀ n, E p (X n) = 𝟙) (hx : weak p X x) (v : N) (c : TreeN) :
    TreeR.ConvergesTo (fun n => delta p v (b n) (m n) (l n) (X n) c)
      (omegaRealTwo*r164EdgeCoord p x (v,c)) := by
  have mg := second_grows b m hb hm
  have h := read_row p (omegaParent o v) v b m m hb mg hm X x hu hx c
  have g := read_row p v v m l m mg mg hl X x hu hx c
  have hn : omegaParent o v ≠ v := by
    intro he
    have h' := omegaStep_parent o v
    rw [he] at h'
    exact omega_step_ne_self o v _ h'
  rw [sign,ite_eq_right (show ¬ row (omegaParent o v) v = true from fun h' => hn (of_decide_eq_true h'))] at h
  rw [sign,ite_eq_left (show row v v = true from decide_eq_true rfl)] at g
  have hd := TreeR.converges_add h (TreeR.converges_neg g)
  rw [neg_neg,← omegaRealTwo_mul_eq_add] at hd
  exact hd

theorem visible_total (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hu : ∀ n, E p (X n) = 𝟙) (hx : weak p X x)
    (d : OmegaOrientedEdge o → F)
    (hd : ∀ v c, TreeR.ConvergesTo (fun n => delta p v (b n) (m n) (l n) (X n) c) (d (v,c))) :
    TreeR.IsLUB (LimitSamples d) (E p x) := by
  refine GlobalConflict.total p b m l (fun _ => x) x hb hm hl (PairLimits.fixed p x) d ?_
  intro v c
  rw [TreeR.limit_unique (hd v c) (diagonal p b m l X x hb hm hl hu hx v c)]
  exact GlobalConflict.limit p b m l _ x hb hm hl (PairLimits.fixed p x) v c

end LocalStar.Rootless.MovingRead
