import SieveIndex
import SievePowers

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

def loss (n : TreeN) : QStar :=
    𝟙 + -(primeSieveProduct five * primeTraceProduct n five)

theorem triple (n : TreeN) : primeSieveProduct five * primeTraceProduct n five =
        ((𝟙 + -W two n) * (𝟙 + -W three n)) * (𝟙 + -W five n) := by
    have h2 : isPrime two = true := by decide +kernel
    have h3 : isPrime three = true := by decide +kernel
    have h4 : isPrime four = false := by decide +kernel
    have h5 : isPrime five = true := by decide +kernel
    have step (b : TreeN) : depthProduct isPrime n (succ b) =
            if isPrime (succ (succ b)) then
              depthProduct isPrime n b * (𝟙 + -W (succ (succ b)) n) else depthProduct isPrime n b := rfl
    rw [primeSieveProduct_mul_primeTraceProduct]
    change depthProduct isPrime n (succ (succ (succ (succ TreeN.zero)))) = _
    have h4' : isPrime (succ (succ (succ (succ TreeN.zero)))) = false := h4
    have h5' : isPrime (succ (succ (succ (succ (succ TreeN.zero))))) = true := h5
    have h3' : isPrime (succ (succ (succ TreeN.zero))) = true := h3
    have h2' : isPrime (succ (succ TreeN.zero)) = true := h2
    rw [step, ite_eq_left h5', step, ite_eq_right (by rw [h4']; decide), step, ite_eq_left h3', step, ite_eq_left h2']
    change ((𝟙 * (𝟙 + -W two n)) * (𝟙 + -W three n)) * (𝟙 + -W five n) = _
    rw [one_mul]

theorem retained_pair (a b : QStar) (ha : 𝟘 ≤ a ∧ a ≤ 𝟙) (hb : 𝟘 ≤ b ∧ b ≤ 𝟙) :
        (𝟘 ≤ a*(𝟙 + -b) ∧ a*(𝟙 + -b) ≤ 𝟙) ∧
        (𝟙 + -a ≤ 𝟙 + -(a*(𝟙 + -b)) ∧ 𝟙 + -(a*(𝟙 + -b)) ≤ 𝟙 + -a + b) := by
    have he := mul_le_mul_of_nonneg_right hb.1 ha.2
    rw [one_mul] at he
    have hp := mul_nonneg ha.1 hb.1
    have ht : 𝟙 + -(a*(𝟙 + -b)) = 𝟙 + -a + a*b := by
        rw [left_distrib, mul_one, mul_neg, neg_add, neg_neg, add_assoc]
    have hi := add_le_add_left a (neg_le_neg hp)
    rw [neg_zero, add_zero] at hi
    refine ⟨⟨mul_nonneg ha.1 (sub_nonneg_of_le hb.2), ?_⟩, ?_⟩
    · rw [left_distrib, mul_one, mul_neg]
      exact le_trans hi ha.2
    · rw [ht]
      exact ⟨le_add_of_nonneg_right hp, add_le_add_left _ he⟩

theorem unit_weight (q n : TreeN) (hp : PathLT TreeN.zero q) :
        𝟘 ≤ W q n ∧ W q n ≤ 𝟙 := by
    have hu := weight_mono q hp (TreeN.zero_le n)
    rw [weight_zero] at hu
    exact ⟨omegaSectorCylinderWeight_nonneg q (natCast_pos hp) n, hu⟩

theorem loss_bounds (n : TreeN) : ε n ≤ loss n ∧ loss n ≤ ε n + (W three n + W five n) := by
    have hu := unit_weight two n (TreeN.zero_lt_succ TreeN.one)
    have ht := add_le_add_left (𝟙 : QStar) (neg_le_neg hu.1)
    rw [neg_zero, add_zero] at ht
    have a := retained_pair _ _ ⟨sub_nonneg_of_le hu.2, ht⟩
        (unit_weight three n (TreeN.zero_lt_succ _))
    have b := retained_pair _ _ a.1 (unit_weight five n (TreeN.zero_lt_succ _))
    have hi := le_trans a.2.1 b.2.1
    have hj := le_trans b.2.2 (add_le_add_right _ a.2.2)
    have hm : 𝟙 + -(𝟙 + -W two n) = ε n := by
        rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add, two_weight]
    rw [hm] at hi hj
    rw [loss, triple, ← add_assoc (ε n)]
    exact ⟨hi,hj⟩

theorem five_units (k : TreeN) : ε k + (ε (succ (succ (succ k))) + ε (succ (succ (succ k)))) =
        C five * ε (succ (succ k)) := by
    have hf : C five = 𝟙 + C four := rfl
    have h4 : C four = C two + C two := natCast_add _ _
    have h2 : C two = 𝟙 + 𝟙 := by
        change 𝟙 + C TreeN.one = _
        rw [natCast_one]
    rw [eps_succ_add, hf, right_distrib, one_mul, h4, h2, right_distrib (𝟙+𝟙 : QStar),
        right_distrib, one_mul, eps_succ_add, eps_succ_add, add_comm]

theorem at_most_eight (n : TreeN) (hn : PathLE n eight) : 𝟙 < C scaleN * loss n := by
    have hp := eps_pos (K := QStar) eight
    have hs := natCast_lt (K := QStar) lower_scale
    have hh := mul_le_mul_of_nonneg_right (le_of_lt hp) (le_of_lt hs)
    have ht := lt_of_le_of_ne hh (fun e => ne_of_lt hs
        (TField.mul_left_cancel' (ne_zero_of_pos hp) ((mul_comm _ _).trans (e.trans (mul_comm _ _)))))
    rw [natCast_twoPow_mul_eps] at ht
    exact lt_of_lt_of_le ht (mul_le_mul_of_nonneg_left (natCast_nonneg scaleN)
        (le_trans (eps_le_eps hn) (loss_bounds n).1))

theorem from_nine (n : TreeN) (hn : PathLE nine n) : C scaleN * loss n < 𝟙 := by
    have h3 := le_trans (weight_mono three (TreeN.zero_lt_succ _) hn)
        (ninth_power three (TreeN.le_refl _))
    have h5 := le_trans (weight_mono five (TreeN.zero_lt_succ _) hn)
        (ninth_power five (by decide +kernel))
    have hx := le_trans (loss_bounds n).2 (add_le_add (eps_le_eps hn) (add_le_add h3 h5))
    have hm : loss n ≤ C five * ε eleven := by
        have h := five_units nine
        change ε nine + (ε twelve + ε twelve) = C five * ε eleven at h
        exact h ▸ hx
    have hd := mul_le_mul_of_nonneg_left (natCast_nonneg scaleN) hm
    rw [← mul_assoc (C scaleN) (C five), ← natCast_mul] at hd
    have hp := eps_pos (K := QStar) eleven
    have hs := natCast_lt (K := QStar) upper_scale
    have hh := mul_le_mul_of_nonneg_right (le_of_lt hp) (le_of_lt hs)
    have ht := lt_of_le_of_ne hh (fun e => ne_of_lt hs
        (TField.mul_left_cancel' (ne_zero_of_pos hp) ((mul_comm _ _).trans (e.trans (mul_comm _ _)))))
    rw [natCast_twoPow_mul_eps] at ht
    exact lt_of_le_of_lt hd ht

end LocalStar.Rootless.HaarSieve.SignTest
