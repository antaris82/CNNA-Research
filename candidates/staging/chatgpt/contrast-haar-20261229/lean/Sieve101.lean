import SieveScale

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

theorem floor_unique (x : QStar) (k : TreeN) (hl : C k ≤ x) (hu : x < C (succ k)) :
        floorQ x = k := by
    have hf := floorQ_spec x (le_trans (natCast_nonneg k) hl)
    cases TreeN.compare (floorQ x) k with
    | eq e => exact e
    | lt h => exact False.elim (hf.2 (le_trans (natCast_le (TreeN.succ_le_of_lt h)) hl))
    | gt h => exact False.elim (hu (le_trans (natCast_le (TreeN.succ_le_of_lt h)) hf.1))

theorem count_step (n b k : TreeN) (hp : isPrime (succ (succ b)) = true)
        (hl : PathLE (k * succ (succ b)) n) (hu : PathLT n (succ k * succ (succ b))) :
        survivorCount (C n) (succ b) = survivorCount (C n) (succ (succ b)) +
        survivorCount (C k) (succ b) := by
    let p := succ (succ b)
    have h : 𝟘 < C p := natCast_pos (TreeN.zero_lt_succ _)
    have ha := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos h)) (natCast_le hl)
    have hb := natCast_lt (K := QStar) hu
    have hh : C n * inv (C p) < C (succ k) := by
        intro he
        have hg := mul_le_mul_of_nonneg_right (le_of_lt h) he
        rw [mul_assoc, inv_mul_cancel' (ne_zero_of_pos h), mul_one, ← natCast_mul] at hg
        exact hb hg
    rw [natCast_mul, mul_assoc, mul_inv_cancel' (ne_zero_of_pos h), mul_one] at ha
    rw [survivorCount_step _ (natCast_nonneg n) b hp]
    exact congrArg (fun z => survivorCount (C n) (succ (succ b)) + z) (by
        unfold survivorCount
        rw [floor_unique _ k ha hh, floor_cast])

theorem count_one (n : TreeN) : survivorCount (C n) TreeN.one = n := by
    have he := intervalRemainder_one (C n)
    rw [intervalRemainder, primeSieveProduct_one, mul_one, floor_cast] at he
    exact natCast_injective (CRing.add_right_cancel he)

theorem skip_four (n : TreeN) : survivorCount (C n) four = survivorCount (C n) three := by
    have he := intervalRemainder_step_of_not_prime (C n) two (by decide +kernel)
    rw [intervalRemainder, intervalRemainder, primeSieveProduct_step,
        ite_eq_right (show isPrime (succ (succ two)) ≠ true by decide +kernel)] at he
    exact natCast_injective (CRing.add_right_cancel he)

theorem count_two (n k r : TreeN) (hl : PathLE (k*two) n) (hu : PathLT n (succ k*two))
        (he : n = r+k) : survivorCount (C n) two = r := by
    have ht := count_step n TreeN.zero k (by decide +kernel) hl hu
    change survivorCount (C n) TreeN.one = survivorCount (C n) two + survivorCount (C k) TreeN.one at ht
    rw [count_one, count_one] at ht
    exact TreeN.add_right_cancel (ht.symm.trans he)

theorem actual_count : survivorCount (C big) five = small := by
    let ten := two * five
    let twenty := two * ten
    let fifty := five * ten
    let six := two * three
    let seven := succ six
    let seventeen := ten + seven
    let thirtyThree := three * (ten + TreeN.one)
    let thirtyFour := succ thirtyThree
    have ha : survivorCount (C big) two = succ fifty :=
        count_two big fifty _ (by decide +kernel) (by decide +kernel) rfl
    have hb : survivorCount (C thirtyThree) two = seventeen :=
        count_two thirtyThree (four * four) _ (by decide +kernel) (by decide +kernel) rfl
    have hc : survivorCount (C twenty) two = ten :=
        count_two twenty ten _ (by decide +kernel) (by decide +kernel) rfl
    have hd : survivorCount (C six) two = three :=
        count_two six three _ (by decide +kernel) (by decide +kernel) rfl
    have e₁ := count_step big TreeN.one thirtyThree (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    have e₂ := count_step twenty TreeN.one six (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    change survivorCount (C big) two = survivorCount (C big) three + survivorCount (C thirtyThree) two at e₁
    change survivorCount (C twenty) two = survivorCount (C twenty) three + survivorCount (C six) two at e₂
    rw [ha,hb] at e₁
    rw [hc,hd] at e₂
    have h₁ : survivorCount (C big) three = thirtyFour := TreeN.add_right_cancel
        (show survivorCount (C big) three + seventeen = thirtyFour + seventeen from e₁.symm)
    have h₂ : survivorCount (C twenty) three = seven := TreeN.add_right_cancel
        (show survivorCount (C twenty) three + three = seven + three from e₂.symm)
    have ht := count_step big three twenty (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change survivorCount (C big) four = survivorCount (C big) five + survivorCount (C twenty) four at ht
    rw [skip_four, skip_four, h₁, h₂] at ht
    exact TreeN.add_right_cancel (show survivorCount (C big) five + seven = small + seven from ht.symm)


theorem true_remainder : intervalRemainder (C big) five = inv (C fifteen) := by
    have h : C fifteen ≠ 𝟘 := natCast_ne_zero_of_pos (by decide +kernel)
    have ht := scale
    rw [natCast_mul] at ht
    apply TField.mul_left_cancel' h
    rw [mul_comm (C fifteen), mul_comm (C fifteen)]
    rw [intervalRemainder, actual_count, right_distrib, neg_mul, mul_assoc (C big),
        density, ht, add_sub_cancel_right, inv_mul_cancel' h]

end LocalStar.Rootless.HaarSieve.SignTest
