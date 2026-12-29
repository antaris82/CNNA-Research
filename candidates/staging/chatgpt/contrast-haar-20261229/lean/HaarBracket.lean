import HaarRetention

open CSR CRing TField TOField LocalStar

namespace LocalStar.Rootless.HaarSieve

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "halfQ" => (eps TreeN.one : QStar)

set_option warningAsError true
set_option maxHeartbeats 1300000

def estimate (x : QStar) (N y : TreeN) : QStar :=
    C (survivorCount x y) + -(x * inv (primeTraceProduct N y))

def multiplier (k c : TreeN) : QStar := envelope k c * inv (𝟙 + -envelope k c)

theorem margin (k c : TreeN) : 𝟘 < 𝟙 + -envelope k c := by
    have hh : halfQ + halfQ = 𝟙 := (eps_succ_add TreeN.zero).trans eps_zero
    have ht := add_le_add_left (𝟙 : QStar) (neg_le_neg (envelope_limit k c))
    rw [show 𝟙 + -halfQ = halfQ by rw [← hh, add_sub_cancel_right]] at ht
    exact lt_of_lt_of_le (eps_pos _) ht

theorem product_margin (k y : TreeN) :
    𝟙 + -envelope k (TreeN.pred y) ≤ primeSieveProduct y * primeTraceProduct (succ (succ k)) y := by
    have ht := (tight_defect isPrime k (TreeN.pred y)).2
    have he := add_le_add_left (𝟙 : QStar) (neg_le_neg ht)
    rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add] at he
    exact he

theorem trace_pos (k y : TreeN) : 𝟘 < primeTraceProduct (succ (succ k)) y := by
    have hr := primeSieveProduct_pos y
    have ht := lt_of_lt_of_le (margin _ _) (product_margin k y)
    have hp := mul_pos (inv_pos hr) ht
    rwa [inv_mul_mul_self (ne_zero_of_pos hr)] at hp

theorem interval_exact_error (x : QStar) (k y : TreeN) :
    let r := primeSieveProduct y
    let t := primeTraceProduct (succ (succ k)) y
    intervalRemainder x y + -estimate x (succ (succ k)) y =
        (x*r) * ((𝟙 + -(r*t))*inv (r*t)) := by
    let r := primeSieveProduct y
    let t := primeTraceProduct (succ (succ k)) y
    have hr : r ≠ 𝟘 := ne_zero_of_pos (primeSieveProduct_pos y)
    have ht : t ≠ 𝟘 := ne_zero_of_pos (trace_pos k y)
    have hi : r * inv (r*t) = inv t := by
        rw [inv_mul_distrib hr ht, ← mul_assoc, mul_inv_cancel' hr, one_mul]
    have he : inv t + -r = r * ((𝟙 + -(r*t))*inv (r*t)) := by
        rw [right_distrib, one_mul, neg_mul, mul_inv_cancel' (mul_ne_zero' hr ht),
            left_distrib, mul_neg, mul_one, hi]
    let a := C (survivorCount x y)
    change a + -(x*r) + -(a + -(x*inv t)) = (x*r) * ((𝟙 + -(r*t))*inv (r*t))
    rw [neg_add, neg_neg, ← add_assoc, add_right_comm a, add_neg_cancel, zero_add,
        add_comm, ← mul_neg, ← left_distrib, he, ← mul_assoc]

theorem interval_bracket (x : QStar) (hx : 𝟘 ≤ x) (k y : TreeN) :
    let a := estimate x (succ (succ k)) y
    a ≤ intervalRemainder x y ∧
        intervalRemainder x y ≤ a + (x * primeSieveProduct y) * multiplier k (TreeN.pred y) := by
    let a := estimate x (succ (succ k)) y
    let t := primeTraceProduct (succ (succ k)) y
    let r := primeSieveProduct y
    let c := TreeN.pred y
    have hd : 𝟘 ≤ 𝟙 + -(r*t) ∧ 𝟙 + -(r*t) ≤ envelope k c :=
        tight_defect isPrime k c
    have hi := inv_le_inv (margin k c) (product_margin k y)
    have hrt : 𝟘 < r*t := lt_of_lt_of_le (margin k c) (product_margin k y)
    have hp := le_of_lt (inv_pos hrt)
    have hu := mul_le_mul hd.1 hd.2 hp hi
    have hx' := mul_nonneg hx (le_of_lt (primeSieveProduct_pos y))
    have he := interval_exact_error x k y
    dsimp only at he ⊢
    constructor
    · apply le_of_sub_nonneg
      rw [he]
      exact mul_nonneg hx' (mul_nonneg hd.1 hp)
    · have h := add_le_add_left a (mul_le_mul_of_nonneg_left hx' hu)
      rw [← he, add_left_comm, add_neg_cancel, add_zero] at h
      exact h

theorem at_two (c : TreeN) : multiplier TreeN.zero c =
    (C (succ c) + -𝟙) * inv (C (succ c) + 𝟙) := by
    let y := C (succ c)
    have hy : 𝟘 < y := natCast_pos (TreeN.zero_lt_succ c)
    have hu : 𝟘 < y + 𝟙 := lt_trans hy (lt_add_of_pos_right zero_lt_one)
    let e := envelope TreeN.zero c
    have ht : 𝟙 + -e = retained c := by
        unfold e
        rw [← retained_complement, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    have hr : 𝟙 + -e ≠ 𝟘 := ne_zero_of_pos (margin TreeN.zero c)
    have hp := ne_zero_of_pos hy
    have he : e = (halfQ * inv y) * (y + -𝟙) := by
        change halfQ * (𝟙 + -inv y) = _
        rw [mul_assoc, left_distrib (inv y), inv_mul_cancel' hp, mul_neg, mul_one]
    have hg : 𝟙 + -e = (halfQ * inv y) * (y + 𝟙) := by
        rw [ht, retained, mul_assoc, left_distrib (inv y), inv_mul_cancel' hp, mul_one]
    change e * inv (𝟙 + -e) = (y + -𝟙) * inv (y + 𝟙)
    apply TField.mul_left_cancel' hr
    rw [mul_left_comm, mul_inv_cancel' hr, mul_one, hg, mul_mul_mul_comm,
        mul_inv_cancel' (ne_zero_of_pos hu), mul_one]
    exact he

end LocalStar.Rootless.HaarSieve
