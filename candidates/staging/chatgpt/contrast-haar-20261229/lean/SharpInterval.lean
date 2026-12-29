import SharpHaar

open CSR CRing TField TOField LocalStar

namespace LocalStar.Rootless.HaarSieve

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "ε" => (eps : TreeN → QStar)
local notation "hQ" => (eps TreeN.one : QStar)

set_option warningAsError true
theorem sharp_le (k c : TreeN) : sharp k c ≤ envelope k c := by
    cases k with
    | nil => exact le_refl _
    | cons a k =>
        cases a
        have hi : inv (C (succ c)) ≤ inv (C TreeN.one) := inv_le_inv (natCast_pos (K := QStar) (TreeN.zero_lt_succ TreeN.zero))
            (natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.zero_le c)))
        change inv (C (succ c)) ≤ inv (C TreeN.one) at hi
        rw [natCast_one, inv_one] at hi
        exact mul_le_mul_of_nonneg_right (sub_nonneg_of_le hi) (eps_succ_le (succ k))

theorem sharp_interval (x : QStar) (hx : 𝟘 ≤ x) (k y : TreeN) :
    let a := estimate x (succ (succ k)) y
    let b := sharp k (TreeN.pred y)
    a ≤ intervalRemainder x y ∧
        intervalRemainder x y ≤ a + (x * primeSieveProduct y) * (b*inv (𝟙 + -b)) := by
    let r := primeSieveProduct y
    let t := primeTraceProduct (succ (succ k)) y
    let c := TreeN.pred y
    have hd : 𝟘 ≤ 𝟙 + -(r*t) ∧ 𝟙 + -(r*t) ≤ sharp k c := sharp_defect isPrime k c
    have hs := lt_of_lt_of_le (margin k c)
        (add_le_add_left (𝟙 : QStar) (neg_le_neg (sharp_le k c)))
    have ht := add_le_add_left (𝟙 : QStar) (neg_le_neg hd.2)
    rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add] at ht
    have hg := mul_le_mul hd.1 hd.2 (le_of_lt (inv_pos (lt_of_lt_of_le hs ht))) (inv_le_inv hs ht)
    have hh := mul_le_mul_of_nonneg_left (mul_nonneg hx (le_of_lt (primeSieveProduct_pos y))) hg
    have he := interval_exact_error x k y
    dsimp only at he ⊢
    have h := add_le_add_left (estimate x (succ (succ k)) y) hh
    rw [← he, add_left_comm, add_neg_cancel, add_zero] at h
    exact ⟨(interval_bracket x hx k y).1, h⟩

end LocalStar.Rootless.HaarSieve
