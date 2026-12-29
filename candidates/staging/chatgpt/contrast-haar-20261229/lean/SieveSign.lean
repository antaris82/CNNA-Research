import SieveDefect

open CSR CRing TField TOField LocalStar

namespace LocalStar.Rootless.HaarSieve.SignTest

open TreeN (succ PathLE PathLT)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "ε" => (eps : TreeN → QStar)
local notation "two" => TreeN.two
local notation "three" => (succ two)
local notation "four" => (two + two)
local notation "five" => (succ four)
local notation "eight" => (four + four)
local notation "nine" => (succ eight)
local notation "eleven" => (nine + two)
local notation "twelve" => (four * three)
local notation "fifteen" => (three * five)
local notation "small" => (three * nine)
local notation "big" => (succ ((two * five) * (two * five)))
local notation "scaleN" => (small * fifteen)

set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem product_one (q : TreeN) (hq : PathLT TreeN.one q) : 𝟘 < 𝟙 + -W q TreeN.one := by
    have ht : (𝟙 : QStar) < C q := by
        have h := natCast_lt (K := QStar) hq
        rwa [natCast_one] at h
    have hp := lt_trans zero_lt_one ht
    have hl := inv_le_inv zero_lt_one (le_of_lt ht)
    rw [inv_one] at hl
    have he : inv (C q) < 𝟙 := by
        apply lt_of_le_of_ne hl
        intro e
        have hx := mul_inv_cancel' (ne_zero_of_pos hp)
        rw [e, mul_one] at hx
        exact ne_of_lt ht hx.symm
    have hh := add_lt_add_left (𝟙 : QStar) (neg_lt_neg he)
    rw [add_neg_cancel] at hh
    change 𝟘 < 𝟙 + -W q (succ TreeN.zero)
    rw [weight_step _ _ hp, weight_zero, mul_one]
    exact hh

theorem positive (k : TreeN) : 𝟘 < primeTraceProduct (succ k) five := by
    cases k with
    | nil =>
        have hp := primeSieveProduct_pos five
        have hu : 𝟘 < primeSieveProduct five * primeTraceProduct TreeN.one five := by
            rw [triple]
            exact mul_pos (mul_pos (product_one two (by decide +kernel))
                (product_one three (by decide +kernel))) (product_one five (by decide +kernel))
        have hv := mul_pos (inv_pos hp) hu
        rw [inv_mul_mul_self (ne_zero_of_pos hp)] at hv
        exact hv
    | cons a k =>
        cases a
        exact trace_pos k five

theorem rescale (a b r t c p : QStar) (ht : 𝟘 < t) (h₁ : a*c = p)
        (h₂ : p = 𝟙 + b*(r*c)) :
        (a + -(b*inv t)) * ((r*t)*c) = 𝟙 + -(p*(𝟙 + -(r*t))) := by
    have hc : (b*inv t)*((r*t)*c) = b*(r*c) := by
        rw [mul_assoc b, ← mul_assoc (inv t), mul_comm r t,
            inv_mul_mul_self (ne_zero_of_pos ht)]
    have he : a*((r*t)*c) = p*(r*t) := by
        rw [mul_comm (r*t), ← mul_assoc, h₁]
    rw [right_distrib, neg_mul, hc, he, left_distrib p, mul_one, mul_neg,
        neg_add p, neg_neg, ← add_assoc, add_comm (p*(r*t)), h₂, neg_add 𝟙, ← add_assoc,
        add_neg_cancel, zero_add]

theorem signed_identity (k : TreeN) :
    let n := succ k
    estimate (C big) n five * ((primeSieveProduct five * primeTraceProduct n five)*C fifteen) =
        𝟙 + -(C scaleN * loss n) := by
    dsimp only
    rw [estimate, actual_count, loss]
    apply rescale _ _ _ _ _ _ (positive k) (natCast_mul _ _).symm
    rw [density]
    exact scale

theorem sign_change (k : TreeN) :
    let n := succ k
    (PathLE n eight → estimate (C big) n five < 𝟘) ∧
    (PathLE nine n → 𝟘 < estimate (C big) n five) := by
    have hp := le_of_lt (mul_pos (mul_pos (primeSieveProduct_pos five) (positive k))
        (natCast_pos (K := QStar) (n := fifteen) (by decide +kernel)))
    have he := signed_identity k
    dsimp only at he ⊢
    constructor
    · intro hn h
      have hh := mul_nonneg h hp
      rw [he] at hh
      exact at_most_eight (succ k) hn (le_of_sub_nonneg hh)
    · intro hn h
      have hh := mul_le_mul_of_nonneg_right hp h
      rw [he, zero_mul] at hh
      have hv := add_le_add_right (C scaleN * loss (succ k)) hh
      rw [sub_add_cancel', zero_add] at hv
      exact from_nine (succ k) hn hv

end LocalStar.Rootless.HaarSieve.SignTest
