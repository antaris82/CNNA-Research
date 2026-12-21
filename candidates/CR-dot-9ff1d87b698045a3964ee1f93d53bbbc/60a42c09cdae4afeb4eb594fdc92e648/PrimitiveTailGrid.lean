import RegisterCutUpdate
import WordRegisterTail
import SuccessorDenominatorFloor

open CSR CRing TField TreeR
namespace LocalStar.Rootless.PrimitiveTailGrid
open RationalRecurrenceSummation SuccessorDenominatorFloor

local notation "Z" => TreeN.zero
local notation "S" => TreeN.succ

def count : List QStar → TreeN
  | [] => Z
  | _::qs => S (count qs)

def filterScale (m : TreeZ) : List QStar → TreeZ
  | [] => 𝟙
  | _::qs => m*(filterScale m qs*m)

theorem grid_neg {D q : QStar} (h : OnGrid D q) : OnGrid D (-q) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨-x, by rw [mul_neg,hx,TreeQ.ofZ_neg]⟩

theorem grid_difference {D q : QStar} {m : TreeZ} {f : TreeN → QStar} {n : TreeN}
    (hq : OnGrid (TreeQ.ofZ m) q) (h : OnGrid D (f n)) (hs : OnGrid D (f (S n))) :
    OnGrid (TreeQ.ofZ m*D) (difference q f n) :=
  grid_add (grid_enlarge hs m) (grid_neg (grid_mul hq h))

theorem grid_rationalSum (m : TreeZ) (D : QStar) (qs : List QStar) (f : TreeN → QStar)
    (hq : ∀ q ∈ qs, OnGrid (TreeQ.ofZ m) q)
    (hi : ∀ q ∈ qs, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)))
    (hf : ∀ n, TreeN.PathLE n (count qs) → OnGrid D (f n)) :
    OnGrid (TreeQ.ofZ (filterScale m qs)*D) (rationalSum qs f) := by
  induction qs generalizing D f with
  | nil => exact grid_zero _
  | cons q qs ih =>
    have A : OnGrid (TreeQ.ofZ (filterScale m qs)*(TreeQ.ofZ m*D))
        (rationalSum qs (difference q f)) :=
      ih (TreeQ.ofZ m*D) (difference q f)
        (fun x hx => hq x (List.Mem.tail _ hx))
        (fun x hx => hi x (List.Mem.tail _ hx))
        (fun n hn => grid_difference (hq q (List.Mem.head _))
          (hf n (TreeN.le_trans hn (TreeN.le_succ _))) (hf (S n) (TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt hn (TreeN.lt_succ_self _)))))
    have B : OnGrid (TreeQ.ofZ (filterScale m qs)*(TreeQ.ofZ m*D)) (f Z) :=
      grid_enlarge (grid_enlarge (hf Z (TreeN.zero_le _)) m) (filterScale m qs)
    have H := grid_mul (hi q (List.Mem.head _)) (grid_add A B)
    change OnGrid (TreeQ.ofZ (m*(filterScale m qs*m))*D)
      (inv (𝟙 + -q)*(rationalSum qs (difference q f)+f Z))
    rw [TreeQ.ofZ_mul, TreeQ.ofZ_mul, mul_assoc, mul_assoc]
    exact H

theorem grid_tailWeights {I : Type} (m : TreeZ) (D : QStar) (qs : List QStar)
    (M : (I → QStar) → I → QStar) (k : I → QStar) (i : I)
    (hq : ∀ q ∈ qs, OnGrid (TreeQ.ofZ m) q)
    (hi : ∀ q ∈ qs, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)))
    (h : ∀ n, TreeN.PathLE n (count qs) → OnGrid D (WordRegisterTail.iterate M (S n) k i)) :
    OnGrid (TreeQ.ofZ (filterScale m qs)*D) (WordRegisterTail.tailWeights qs M k i) :=
  grid_rationalSum m D qs _ hq hi h


open ActualRegisterProjection RegisterCutUpdate WordRegisterTail SectorProjectedBoundary

theorem grid_meanPull {a : OmegaHaarAnchorIndex} {I : Type} (d : Description a I)
    (k : I → QStar) (i : I) (A D : QStar)
    (hA : OnGrid A (inv (natCast (width a))))
    (hD : ∀ c, OnGrid D (d.pull c k i)) :
    OnGrid (A*D) (d.meanPull k i) := by
  unfold Description.meanPull average
  exact grid_mul hA (grid_sum D _ _ (fun c _ => hD c))

def gainList {a : OmegaHaarAnchorIndex} {I : Type} (d : Description a I) : List QStar :=
  d.ids.map (fun i => average (width a) (d.gain i))

theorem grid_description_tail {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (k : I → QStar) (i : I) (m : TreeZ) (D : QStar)
    (hq : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) q)
    (hi : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)))
    (h : ∀ n, TreeN.PathLE n (count (gainList d)) →
      OnGrid D (WordRegisterTail.iterate d.meanPull (S n) k i)) :
    OnGrid (TreeQ.ofZ (filterScale m (gainList d))*D) (d.tail k i) :=
  grid_tailWeights m D (gainList d) _ _ _ hq hi h

theorem grid_projectedFeed {a : OmegaHaarAnchorIndex} {I : Type} (d : Description a I)
    (k : I → QStar) (c : Child (width a)) (i : I) (A D : QStar)
    (ha : OnGrid A (inv (natCast (width a))*(natCast (width a)+ -𝟙)))
    (hk : OnGrid D (d.pull c k i))
    (ht : OnGrid D (d.tail k i))
    (hpt : OnGrid D (d.pull c (d.tail k) i)) :
    OnGrid (A*D) (projectedFeed d k c i) :=
  grid_mul ha (grid_add (grid_add hk hpt) (grid_neg ht))


def iterateGrid (m : TreeZ) : TreeN → QStar → QStar
  | [], D => D
  | _::n, D => iterateGrid m n (TreeQ.ofZ m*D)

theorem grid_pad_iterate (m : TreeZ) (n : TreeN) {D x : QStar}
    (h : OnGrid D x) : OnGrid (iterateGrid m n D) x := by
  induction n generalizing D with
  | nil => exact h
  | cons c n ih => exact ih (grid_enlarge h m)

theorem grid_iterate_bounded {I : Type} (m : TreeZ) (M : (I → QStar) → I → QStar)
    (hM : ∀ D k, (∀ i, OnGrid D (k i)) → ∀ i, OnGrid (TreeQ.ofZ m*D) (M k i))
    (N n : TreeN) (hn : TreeN.PathLE n N)
    (D : QStar) (k : I → QStar) (hk : ∀ i, OnGrid D (k i)) (i : I) :
    OnGrid (iterateGrid m N D) (WordRegisterTail.iterate M n k i) := by
  induction N generalizing n D k with
  | nil =>
    have he := TreeN.le_antisymm hn (TreeN.zero_le n)
    rw [he]
    exact hk i
  | cons c N ih =>
    cases c
    cases n with
    | nil => exact grid_pad_iterate m _ (hk i)
    | cons c n =>
      cases c
      have hn' := TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) hn)
      exact ih n hn' _ _ (hM D k hk)

theorem grid_description_tail_bounded {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (k : I → QStar) (i : I) (m : TreeZ) (D : QStar)
    (hq : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) q)
    (hi : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)))
    (hM : ∀ A v, (∀ j, OnGrid A (v j)) → ∀ j, OnGrid (TreeQ.ofZ m*A) (d.meanPull v j))
    (hk : ∀ j, OnGrid D (k j)) :
    OnGrid (TreeQ.ofZ (filterScale m (gainList d))*iterateGrid m (S (count (gainList d))) D)
      (d.tail k i) := by
  apply grid_description_tail d k i m _ hq hi
  intro n hn
  have h := TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt hn (TreeN.lt_succ_self _))
  exact grid_iterate_bounded m d.meanPull hM _ _ h D k hk i


theorem grid_rate_and_inverse (m z : TreeZ) (hm : (TreeQ.ofZ m : QStar) ≠ 𝟘)
    (hd : (TreeQ.ofZ (m + -z) : QStar) ≠ 𝟘) :
    OnGrid (TreeQ.ofZ m) (TreeQ.ofZ z*inv (TreeQ.ofZ m)) ∧
    OnGrid (TreeQ.ofZ (m + -z)) (inv (𝟙 + -(TreeQ.ofZ z*inv (TreeQ.ofZ m)))) := by
  let M : QStar := TreeQ.ofZ m
  let Zr : QStar := TreeQ.ofZ z
  let J : QStar := TreeQ.ofZ (m + -z)
  change OnGrid M (Zr*inv M) ∧ OnGrid J (inv (𝟙 + -(Zr*inv M)))
  have hM : M*inv M = 𝟙 := mul_inv_cancel' hm
  have hJ : J = M + -Zr := by
    unfold J M Zr
    rw [TreeQ.ofZ_add,TreeQ.ofZ_neg]
  have hs : 𝟙 + -(Zr*inv M) = J*inv M := by
    rw [hJ,right_distrib,neg_mul,hM]
  have hn : (inv M : QStar) ≠ 𝟘 := by
    intro h
    rw [h,mul_zero] at hM
    exact zero_ne_one hM
  refine ⟨⟨z,?_⟩,⟨m,?_⟩⟩
  · rw [← mul_assoc,mul_comm M Zr,mul_assoc,hM,mul_one]
  · rw [hs,TOField.inv_mul_distrib hd hn,TOField.inv_inv' hm,← mul_assoc,mul_inv_cancel' hd,one_mul]

end LocalStar.Rootless.PrimitiveTailGrid
