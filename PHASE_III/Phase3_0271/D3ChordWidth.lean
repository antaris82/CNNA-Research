import Phase3_0271.D3Transverse
import Phase3_0271.D3PhaseArc

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWaiting.Transverse CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperERegeneration CNNA.DotActiveDetector

namespace CNNA.PaperEWaiting.ChordWidth

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "half" => c109Half

theorem rotate_delta (i : Bool) (f : Q) (x y c t : F) :
    signal i f (c*x + -(t*y)) (t*x + c*y) + -signal i f x y =
      slope i f x y*t + -(signal i f x y*(𝟙 + -c)) := by
    let a := cA i
    let b := cB i f
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let C := PE.var (s (s (s (s o))))
    let T := PE.var (s (s (s (s (s o)))))
    let U := PE.one
    unfold signal slope
    exact polyCheck_sound (lookup [a,b,x,y,c,t]) (show polyCheck
      (A*(C*X+ -(T*Y))+B*(T*X+C*Y)+ -(A*X+B*Y))
      ((B*X+ -(A*Y))*T + -((A*X+B*Y)*(U+ -C))) = true from by decide +kernel)

theorem gap_le_sine_square {c t : F} (hc : 𝟘 ≤ c) (hcu : c ≤ 𝟙)
    (hn : c*c+t*t = 𝟙) : 𝟙 + -c ≤ t*t := by
    have e : (𝟙 + -c)*(𝟙+c) = t*t := by
      have a : (𝟙 + -c)*(𝟙+c) = 𝟙 + -(c*c) := by
        let A := PE.var o
        let U := PE.one
        exact polyCheck_sound (lookup [c]) (show polyCheck
          ((U+ -A)*(U+A)) (U+ -(A*A)) = true from by decide +kernel)
      rw [a,← hn,add_right_comm,add_neg_cancel,zero_add]
    have h : (𝟙:F) ≤ 𝟙+c := by
      have z := TreeR.add_le_add_left (𝟙:F) hc
      rwa [add_zero] at z
    have h' := TreeR.mul_le_mul_of_nonneg_left (gap_nonneg hcu) h
    rwa [mul_one,e] at h'

theorem width_local {L τ B c t : F} (hL : Tiny L B) (hB : 𝟘 ≤ B)
    (hc : 𝟘 ≤ c) (hcu : c ≤ 𝟙) (hn : c*c+t*t = 𝟙)
    (ht : 𝟘 ≤ t) (hsmall : B*t ≤ half*τ) :
    (half*τ)*t ≤ τ*t + -(L*(𝟙 + -c)) ∧
    τ*t + -(L*(𝟙 + -c)) ≤ (τ+half*τ)*t := by
    let d := 𝟙 + -c
    have hd : 𝟘 ≤ d := gap_nonneg hcu
    have h1 := TreeR.mul_le_mul_of_nonneg_left hB (gap_le_sine_square hc hcu hn)
    have h2 := TreeR.mul_le_mul_of_nonneg_left ht hsmall
    rw [mul_comm t (B*t),mul_comm t (half*τ)] at h2
    rw [← mul_assoc] at h1
    have he : B*d ≤ (half*τ)*t := TreeR.le_trans h1 h2
    have hl := TreeR.mul_le_mul_of_nonneg_left hd hL.1
    have hu := TreeR.mul_le_mul_of_nonneg_left hd hL.2
    rw [mul_comm d (-B),neg_mul,mul_comm d L] at hl
    rw [mul_comm d L,mul_comm d B] at hu
    have ha := TreeR.neg_le_neg (TreeR.le_trans hu he)
    have hb := TreeR.neg_le_neg (TreeR.le_trans (TreeR.neg_le_neg he) hl)
    rw [neg_neg] at hb
    have lo := TreeR.add_le_add_left (τ*t) ha
    have hi := TreeR.add_le_add_left (τ*t) hb
    have e : τ*t + -((half*τ)*t) = (half*τ)*t := by
      have hh : half*τ+half*τ = τ := by rw [← right_distrib,c109_half_double,one_mul]
      have hh' : τ + -(half*τ) = half*τ := by
        calc
          τ + -(half*τ) = (half*τ+half*τ) + -(half*τ) := congrArg (fun z : F => z + -(half*τ)) hh.symm
          _ = half*τ := by rw [add_assoc,add_neg_cancel,add_zero]
      rw [← neg_mul,← right_distrib,hh']
    rw [e] at lo
    rw [← right_distrib] at hi
    exact ⟨lo,hi⟩

theorem positive_side {L τ B c t : F} (hL : Tiny L B) (hB : 𝟘 ≤ B)
    (hτ : 𝟘 < τ) (hc : 𝟘 ≤ c) (hcu : c ≤ 𝟙) (hn : c*c+t*t = 𝟙)
    (ht : 𝟘 < t) (hs : B*t ≤ half*τ) :
    𝟘 < τ*t + -(L*(𝟙 + -c)) :=
    TreeR.lt_of_lt_of_le (TreeR.mul_pos (TreeR.mul_pos c109_half_pos hτ) ht)
      (width_local hL hB hc hcu hn (TreeR.le_of_lt ht) hs).1

theorem chord_band (i : Bool) (f : Q) (x y c t B : F)
    (hL : Tiny (signal i f x y) B) (hB : 𝟘 ≤ B)
    (hc : 𝟘 ≤ c) (hcu : c ≤ 𝟙) (hn : c*c+t*t = 𝟙) (ht : 𝟘 ≤ t)
    (hs : B*t ≤ half*slope i f x y) :
    (half*slope i f x y)*t ≤
      signal i f (c*x + -(t*y)) (t*x+c*y) + -signal i f x y ∧
    signal i f (c*x + -(t*y)) (t*x+c*y) + -signal i f x y ≤
      (slope i f x y + half*slope i f x y)*t := by
    rw [rotate_delta]
    exact width_local hL hB hc hcu hn ht hs

end CNNA.PaperEWaiting.ChordWidth
