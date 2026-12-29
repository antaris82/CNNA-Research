import Sieve101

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

theorem two_weight (n : TreeN) : W two n = ε n := by
    have hp : 𝟘 < C two := natCast_pos (TreeN.zero_lt_succ TreeN.one)
    induction n with
    | nil => exact (weight_zero two).trans eps_zero.symm
    | cons a n ih =>
        cases a
        change W two (succ n) = ε (succ n)
        rw [weight_step _ _ hp, ih, ← TreeN.one_add n, eps_add]
        rfl

theorem weight_add (q j k : TreeN) (hp : PathLT TreeN.zero q) :
    W q (j+k) = W q j * W q k := by
    have hq : 𝟘 < C q := natCast_pos hp
    induction j with
    | nil =>
        change W q k = W q TreeN.zero * W q k
        rw [weight_zero, one_mul]
    | cons a j ih =>
        cases a
        change W q (succ (j+k)) = W q (succ j)*W q k
        rw [weight_step q (j+k) hq, weight_step q j hq, ih, mul_assoc]

theorem third_power (q : TreeN) (hq : PathLE three q) : W q three ≤ ε four := by
    have ht : 𝟘 < C three := natCast_pos (TreeN.zero_lt_succ _)
    have hp := lt_of_lt_of_le ht (natCast_le hq)
    have hi := inv_le_inv ht (natCast_le hq)
    have hi' := le_of_lt (inv_pos hp)
    have hh := mul_le_mul hi' hi (mul_nonneg hi' hi') (mul_le_mul hi' hi hi' hi)
    have hh' : inv (C three)*(inv (C three)*inv (C three)) ≤ ε four := by
        have hn := ne_zero_of_pos ht
        rw [← inv_mul_distrib hn hn, ← inv_mul_distrib hn (mul_ne_zero' hn hn), ← natCast_mul, ← natCast_mul]
        exact inv_le_inv (natCast_twoPow_pos _) (natCast_le (show PathLE (twoPow four) (three * (three * three)) by decide +kernel))
    change W q (succ (succ (succ TreeN.zero))) ≤ ε four
    rw [weight_step q _ hp, weight_step q _ hp, weight_step q _ hp, weight_zero, mul_one]
    exact le_trans hh hh'

theorem weight_triple (q i j : TreeN) (hp : PathLT TreeN.zero q)
        (he : W q i ≤ ε j) : W q (i+(i+i)) ≤ ε (j+(j+j)) := by
    have h := omegaSectorCylinderWeight_nonneg q (natCast_pos hp) i
    rw [weight_add q i (i+i) hp, weight_add q i i hp, eps_add j (j+j), eps_add j j]
    exact mul_le_mul h he (mul_nonneg h h) (mul_le_mul h he h he)

theorem ninth_power (q : TreeN) (hq : PathLE three q) : W q nine ≤ ε twelve :=
    weight_triple q three four (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ two) hq)
        (third_power q hq)

end LocalStar.Rootless.HaarSieve.SignTest
