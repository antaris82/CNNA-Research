import Phase3_0271.D3PhaseLipschitz

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.ContactCross
open CNNA.PaperEWaiting.NativeTurnMetric CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ChordWidth
open CNNA.PaperEWaiting.EarlyLocal CNNA.PaperEPrototype.ReturnStep CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.AngularWidth

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def forwardAngle (t : TreeN) : F := 𝟙+ -D t

theorem width_on_native_forward_arc (j : Child (r248Arity o)) : ∃ M : F, 𝟘<M ∧
    ∀ i : Bool, ∀ p f : Q, ∀ k t : TreeN, ∀ B τ S : F,
      𝟘≤C t → 𝟘<Y t → Tiny (signal i f (phaseX k) (phaseY k)) B →
      𝟘<τ → τ≤slope i f (phaseX k) (phaseY k) → slope i f (phaseX k) (phaseY k)≤S →
      B*(M*forwardAngle t)≤H*τ →
      (H*τ)*forwardAngle t ≤
        profile i p f (phaseX (k+t)) (phaseY (k+t))+ -profile i p f (phaseX k) (phaseY k) ∧
      profile i p f (phaseX (k+t)) (phaseY (k+t))+ -profile i p f (phaseX k) (phaseY k) ≤
        (S+H*S)*(M*forwardAngle t) := by
  obtain ⟨M,hM,hmetric⟩ := actual_turn_comparison j
  refine ⟨M,hM,?_⟩
  intro i p f k t B τ S hc hs hB hτ hτs hsS hsmall
  let θ:=forwardAngle t
  let x:=phaseX k
  let y:=phaseY k
  let c:=phaseX t
  let v:=phaseY t
  let d:=slope i f x y
  have ht1 : 𝟘≤θ := gap_nonneg (d_range t).2
  have ht:= (hmetric t hc).2 hs
  have hv0 : 𝟘≤v := TreeR.le_trans ht1 ht.1
  have hc0 := ofQ_le_ofQ hc
  rw [ofQ_zero] at hc0
  have hn := phase_unit_actual j t
  have hc1 := (CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX t,phaseY t) hn).1
  have lowB := pos_of_tiny hB
  have hτd := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hτs
  have hBv := TreeR.mul_le_mul_of_nonneg_left lowB ht.2
  have hbound := TreeR.le_trans hBv (TreeR.le_trans hsmall hτd)
  obtain ⟨lo,hi⟩ := chord_band i f x y c v B hB lowB hc0 hc1 hn hv0 hbound
  have e : profile i p f (phaseX (k+t)) (phaseY (k+t))+ -profile i p f x y =
      signal i f (c*x+ -(v*y)) (v*x+c*y)+ -signal i f x y := by
    rw [(rotation_shift k t).1,(rotation_shift k t).2]
    unfold profile rotX rotY
    rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add]
  rw [← e] at lo hi
  have hd0 : 𝟘≤H*d := TreeR.le_trans (TreeR.le_of_lt (TreeR.mul_pos c109_half_pos hτ)) hτd
  have hl1 := TreeR.mul_le_mul_of_nonneg_left ht1 hτd
  rw [mul_comm θ (H*τ),mul_comm θ (H*d)] at hl1
  have hl2 := TreeR.mul_le_mul_of_nonneg_left hd0 ht.1
  have hS0 : 𝟘≤S := TreeR.le_trans (TreeR.le_of_lt hτ) (TreeR.le_trans hτs hsS)
  have hdS := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hsS
  have hsum := TreeR.add_le_add hsS hdS
  have hsup1 := TreeR.mul_le_mul_of_nonneg_left hv0 hsum
  rw [mul_comm v (d+H*d),mul_comm v (S+H*S)] at hsup1
  have hSsum := TreeR.add_le_add hS0 (r84C_mul_nonneg (TreeR.le_of_lt c109_half_pos) hS0)
  rw [zero_add] at hSsum
  have hsup2 := TreeR.mul_le_mul_of_nonneg_left hSsum ht.2
  exact ⟨TreeR.le_trans hl1 (TreeR.le_trans hl2 lo),TreeR.le_trans hi (TreeR.le_trans hsup1 hsup2)⟩

theorem width_on_native_falling_arc (j : Child (r248Arity o)) : ∃ M : F, 𝟘<M ∧
    ∀ i : Bool, ∀ p f : Q, ∀ k t : TreeN, ∀ B τ S : F,
      𝟘≤C t → 𝟘<Y t → Tiny (signal i f (phaseX k) (phaseY k)) B →
      𝟘<τ → τ≤ -slope i f (phaseX k) (phaseY k) → -slope i f (phaseX k) (phaseY k)≤S →
      B*(M*forwardAngle t)≤H*τ →
      (H*τ)*forwardAngle t ≤
        profile i p f (phaseX k) (phaseY k)+ -profile i p f (phaseX (k+t)) (phaseY (k+t)) ∧
      profile i p f (phaseX k) (phaseY k)+ -profile i p f (phaseX (k+t)) (phaseY (k+t)) ≤
        (S+H*S)*(M*forwardAngle t) := by
  obtain ⟨M,hM,hmetric⟩ := actual_turn_comparison j
  refine ⟨M,hM,?_⟩
  intro i p f k t B τ S hc hs hB hτ hτs hsS hsmall
  let θ:=forwardAngle t
  let x:=phaseX k
  let y:=phaseY k
  let c:=phaseX t
  let v:=phaseY t
  let d:= -slope i f x y
  have ht1 : 𝟘≤θ := gap_nonneg (d_range t).2
  have ht:= (hmetric t hc).2 hs
  have hv0 : 𝟘≤v := TreeR.le_trans ht1 ht.1
  have hc0 := ofQ_le_ofQ hc
  rw [ofQ_zero] at hc0
  have hn := phase_unit_actual j t
  have hc1 := (CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX t,phaseY t) hn).1
  have lowB := pos_of_tiny hB
  have hτd := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hτs
  have hBv := TreeR.mul_le_mul_of_nonneg_left lowB ht.2
  have hbound := TreeR.le_trans hBv (TreeR.le_trans hsmall hτd)
  obtain ⟨lo,hi⟩ := width_local (L:= -signal i f x y) (τ:=d) hB.negate lowB hc0 hc1 hn hv0 hbound
  have e : profile i p f x y+ -profile i p f (phaseX (k+t)) (phaseY (k+t)) =
      d*v + -((-signal i f x y)*(𝟙+ -c)) := by
    have ee : profile i p f (phaseX (k+t)) (phaseY (k+t))+ -profile i p f x y =
        signal i f (c*x+ -(v*y)) (v*x+c*y)+ -signal i f x y := by
      rw [(rotation_shift k t).1,(rotation_shift k t).2]
      unfold profile rotX rotY
      rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add]
    have hh := congrArg Neg.neg ee
    rw [rotate_delta i f x y c v,neg_add,neg_neg] at hh
    rw [neg_add (slope i f x y*v),neg_neg,← neg_mul (slope i f x y) v,add_comm (-profile i p f (phaseX (k+t)) (phaseY (k+t)))] at hh
    change _ = (-slope i f x y)*v + -((-signal i f x y)*(𝟙+ -c))
    rw [neg_mul (signal i f x y),neg_neg]
    exact hh
  change H*d*v ≤ d*v + -((-signal i f x y)*(𝟙+ -c)) at lo
  change d*v + -((-signal i f x y)*(𝟙+ -c)) ≤ (d+H*d)*v at hi
  rw [← e] at lo hi
  have hd0 : 𝟘≤H*d := TreeR.le_trans (TreeR.le_of_lt (TreeR.mul_pos c109_half_pos hτ)) hτd
  have hl1 := TreeR.mul_le_mul_of_nonneg_left ht1 hτd
  rw [mul_comm θ (H*τ),mul_comm θ (H*d)] at hl1
  have hl2 := TreeR.mul_le_mul_of_nonneg_left hd0 ht.1
  have hS0 : 𝟘≤S := TreeR.le_trans (TreeR.le_of_lt hτ) (TreeR.le_trans hτs hsS)
  have hdS := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hsS
  have hsum := TreeR.add_le_add hsS hdS
  have hsup1 := TreeR.mul_le_mul_of_nonneg_left hv0 hsum
  rw [mul_comm v (d+H*d),mul_comm v (S+H*S)] at hsup1
  have hSsum := TreeR.add_le_add hS0 (r84C_mul_nonneg (TreeR.le_of_lt c109_half_pos) hS0)
  rw [zero_add] at hSsum
  have hsup2 := TreeR.mul_le_mul_of_nonneg_left hSsum ht.2
  exact ⟨TreeR.le_trans hl1 (TreeR.le_trans hl2 lo),TreeR.le_trans hi (TreeR.le_trans hsup1 hsup2)⟩

end CNNA.PaperEWaiting.AngularWidth
