import Phase3_0271.D3CosineBands

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.CosineBands CNNA.PaperEWaiting.ClosedIntervalMean
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.LinearBands

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

private theorem neglt {a b : F} (h : a<b) : -b< -a := by
  have t:=TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z:=TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

theorem mul_order (a x y : F) (ha : 𝟘<a) : a*x<a*y ↔ x<y := by
  constructor
  · intro h
    have z:=gap_pos h
    rw [← mul_neg,← left_distrib,mul_comm] at z
    have u:=c109_pos_of_mul_pos ha z
    have v:=TreeR.add_lt_add_right x u
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at v
  · exact TreeR.mul_lt_mul_of_pos_left ha

private theorem negative_mul_order (a x y : F) (ha : a<𝟘) : a*x<a*y ↔ y<x := by
  have hp : 𝟘< -a := by
    have z:=neglt ha
    rwa [neg_zero] at z
  constructor
  · intro h
    apply (mul_order (-a) y x hp).1
    rw [neg_mul,neg_mul]
    exact neglt h
  · intro h
    have p:= (mul_order (-a) y x hp).2 h
    rw [neg_mul,neg_mul] at p
    have u:=neglt p
    rwa [neg_neg,neg_neg] at u

structure LinearPair (b : Bool) (a d : F) where
  below : Interval
  above : Interval
  innerBelow : ∀ k, below.interior (D k) → a*phaseX k<d ∧ onHalf b k
  innerAbove : ∀ k, above.interior (D k) → d<a*phaseX k ∧ onHalf b k
  outerBelow : ∀ k, onHalf b k → a*phaseX k≤d → below.closure (D k)
  outerAbove : ∀ k, onHalf b k → d≤a*phaseX k → above.closure (D k)

theorem linear_pair (j : Child (r248Arity o)) (b : Bool) (a d : F) (ha : RApart a 𝟘) :
    Nonempty (LinearPair b a d) := by
  obtain ⟨r,hr⟩:=TreeR.exists_inv_of_apart ha
  let v:=d*r
  have hv : a*v=d := by
    unfold v
    rw [mul_left_comm a d r,hr,mul_one]
  rcases ha with hn|hp
  · refine ⟨⟨high b v,low b v,?_,?_,?_,?_⟩⟩
    · intro k h
      have hs:=high_sign b v k h
      refine ⟨?_,hs⟩
      rw [← hv]
      exact (negative_mul_order a _ _ hn).2 (high_inner j b v k hs h)
    · intro k h
      obtain ⟨hz,hs⟩:=low_inner j b v k h
      refine ⟨?_,hs⟩
      rw [← hv]
      exact (negative_mul_order a _ _ hn).2 hz
    · intro k hs h
      apply high_outer j b v k hs
      apply TreeR.le_of_not_lt
      intro z
      have w:=(negative_mul_order a _ _ hn).2 z
      rw [hv] at w
      exact TreeR.not_lt_of_le h w
    · intro k hs h
      apply low_outer j b v k hs
      apply TreeR.le_of_not_lt
      intro z
      have w:=(negative_mul_order a _ _ hn).2 z
      rw [hv] at w
      exact TreeR.not_lt_of_le h w
  · refine ⟨⟨low b v,high b v,?_,?_,?_,?_⟩⟩
    · intro k h
      obtain ⟨hz,hs⟩:=low_inner j b v k h
      refine ⟨?_,hs⟩
      rw [← hv]
      exact (mul_order a _ _ hp).2 hz
    · intro k h
      have hs:=high_sign b v k h
      refine ⟨?_,hs⟩
      rw [← hv]
      exact (mul_order a _ _ hp).2 (high_inner j b v k hs h)
    · intro k hs h
      apply low_outer j b v k hs
      apply TreeR.le_of_not_lt
      intro z
      have w:=(mul_order a _ _ hp).2 z
      rw [hv] at w
      exact TreeR.not_lt_of_le h w
    · intro k hs h
      apply high_outer j b v k hs
      apply TreeR.le_of_not_lt
      intro z
      have w:=(mul_order a _ _ hp).2 z
      rw [hv] at w
      exact TreeR.not_lt_of_le h w

end CNNA.PaperEWaiting.LinearBands
