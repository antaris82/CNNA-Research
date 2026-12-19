import RationalRecurrenceSummation
import Foundation.ListSums

open CSR CRing TField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.TriangularDescendantSummation
open RationalRecurrenceSummation

local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "SeqQ" => (TreeN → QStar)
local notation "A" => annihilate
local notation "D" => difference

private theorem difference_add (q : QStar) (f g : SeqQ) :
    D q (fun n => f n+g n) = fun n => D q f n + D q g n := by
  funext n
  unfold difference
  rw [left_distrib,neg_add,add_add_add_comm]

private theorem difference_scale (q u : QStar) (f : SeqQ) :
    D q (fun n => u*f n) = fun n => u*D q f n := by
  funext n
  unfold difference
  rw [mul_left_comm q, left_distrib,mul_neg]

private theorem difference_comm (q r : QStar) (f : SeqQ) :
    D q (D r f) = D r (D q f) := by
  funext n
  let Q := PE.var TreeN.zero
  let R := PE.var TreeN.one
  let X := PE.var TreeN.two
  let Y := PE.var (s TreeN.two)
  let Z := PE.var (s (s TreeN.two))
  have hc : polyCheck ((Z+ -(R*Y))+ -(Q*(Y+ -(R*X))))
      ((Z+ -(Q*Y))+ -(R*(Y+ -(Q*X)))) = true := by decide +kernel
  exact polyCheck_sound (lookup [q,r,f n,f (s n),f (s (s n))]) hc

private theorem annihilate_add (qs : List QStar) (f g : SeqQ) :
    A qs (fun n => f n+g n) = fun n => A qs f n + A qs g n := by
  induction qs generalizing f g with
  | nil => rfl
  | cons q qs ih =>
      change A qs (D q (fun n => f n+g n)) = fun n => A qs (D q f) n + A qs (D q g) n
      rw [difference_add,ih]

private theorem annihilate_scale (qs : List QStar) (u : QStar) (f : SeqQ) :
    A qs (fun n => u*f n) = fun n => u*A qs f n := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
      change A qs (D q (fun n => u*f n)) = fun n => u*A qs (D q f) n
      rw [difference_scale,ih]

theorem annihilate_difference (qs : List QStar) (q : QStar) (f : SeqQ) :
    A qs (D q f) = D q (A qs f) := by
  induction qs generalizing f with
  | nil => rfl
  | cons r qs ih =>
      change A qs (D r (D q f)) = D q (A qs (D r f))
      rw [difference_comm r q,ih]

structure Lane where
  gain : QStar
  read : SeqQ

def linearRead (lanes : List Lane) (weights : Lane → QStar) : SeqQ :=
  fun n => LocalStar.sumL lanes (fun a => weights a*a.read n)

def IsTriangular : List Lane → Prop
  | [] => True
  | a :: as => IsTriangular as ∧ ∃ c : Lane → QStar, D a.gain a.read = linearRead as c

theorem triangular_annihilates (lanes : List Lane) (h : IsTriangular lanes)
    (weights : Lane → QStar) :
    ∀ n, A (lanes.map Lane.gain) (linearRead lanes weights) n = 𝟘 := by
  induction lanes generalizing weights with
  | nil =>
      intro n
      rfl
  | cons a as ih =>
      obtain ⟨ht,c,hc⟩ := h
      let qs := as.map Lane.gain
      have ha (n : TreeN) : A (a.gain :: qs) a.read n = 𝟘 := by
        change A qs (D a.gain a.read) n = 𝟘
        rw [hc]
        exact ih ht c n
      have hb (n : TreeN) : A (a.gain :: qs) (linearRead as weights) n = 𝟘 := by
        change A qs (D a.gain (linearRead as weights)) n = 𝟘
        rw [annihilate_difference]
        unfold difference
        rw [ih ht weights (s n),ih ht weights n,mul_zero,neg_zero,add_zero]
      have he : linearRead (a :: as) weights =
          fun n => weights a*a.read n + linearRead as weights n := funext (fun _ => rfl)
      intro n
      change A (a.gain :: qs) (linearRead (a :: as) weights) n = 𝟘
      rw [he,annihilate_add,annihilate_scale]
      change weights a * A (a.gain :: qs) a.read n + A (a.gain :: qs) (linearRead as weights) n = 𝟘
      rw [ha n,hb n,mul_zero,add_zero]

theorem gains_not_one (lanes : List Lane)
    (h : ∀ a, InL a lanes → (𝟙 + -a.gain : QStar) ≠ 𝟘) :
    ∀ q, InL q (lanes.map Lane.gain) → (𝟙 + -q : QStar) ≠ 𝟘 := by
  induction lanes with
  | nil => intro q hq; exact hq.elim
  | cons a as ih =>
      intro q hq
      change q = a.gain ∨ InL q (as.map Lane.gain) at hq
      cases hq with
      | inl he =>
          rw [he]
          exact h a (Or.inl rfl)
      | inr ht =>
          exact ih (fun t ht => h t (Or.inr ht)) q ht

theorem exact_triangular_sum (lanes : List Lane) (h : IsTriangular lanes)
    (hg : ∀ a, InL a lanes → (𝟙 + -a.gain : QStar) ≠ 𝟘)
    (c : Lane → QStar) (L : F)
    (hz : TreeR.ConvergesTo (fun n => ofQ (linearRead lanes c n)) 𝟘)
    (hL : TreeR.ConvergesTo (fun n => ofQ (partialSum (linearRead lanes c) n)) L) :
    L = ofQ (rationalSum (lanes.map Lane.gain) (linearRead lanes c)) :=
  exact_embedded_sum _ _ L (gains_not_one lanes hg) (triangular_annihilates lanes h c) hz hL

theorem triangular_series_converges (lanes : List Lane) (h : IsTriangular lanes)
    (hg : ∀ a, InL a lanes → (𝟙 + -a.gain : QStar) ≠ 𝟘)
    (c : Lane → QStar)
    (hz : TreeR.ConvergesTo (fun n => ofQ (linearRead lanes c n)) 𝟘) :
    TreeR.ConvergesTo (fun n => ofQ (partialSum (linearRead lanes c) n))
      (ofQ (rationalSum (lanes.map Lane.gain) (linearRead lanes c))) :=
  summand_decay_gives_exact_sum _ _ (gains_not_one lanes hg) (triangular_annihilates lanes h c) hz

end LocalStar.Rootless.TriangularDescendantSummation
