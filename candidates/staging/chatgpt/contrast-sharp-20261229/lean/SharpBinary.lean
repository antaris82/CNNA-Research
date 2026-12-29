import ContrastTrace

open CSR CRing TField TOField LocalStar LocalStar.Rootless
open LocalStar.Rootless.HaarSieve

namespace CNNA.Contrast.Sharp

set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

local notation "twoQ" => (𝟙 + 𝟙 : QStar)
local notation "threeQ" => (𝟙 + twoQ)
local notation "fourQ" => (twoQ * twoQ)
local notation "E" => (eps : TreeN → QStar)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight

def best : QStar := inv fourQ * threeQ

def angleAt (n k : TreeN) : QStar := r249Lambda TreeN.zero (twoPow n) k

theorem two_pos : (𝟘 : QStar) < twoQ :=
    lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)

theorem three_pos : (𝟘 : QStar) < threeQ :=
    lt_trans zero_lt_one (lt_add_of_pos_right two_pos)

theorem four_pos : (𝟘 : QStar) < fourQ := mul_pos two_pos two_pos

theorem scale_lt {a b d : QStar} (hd : 𝟘 < d) (h : a < b) : d*a < d*b := by
    apply lt_of_le_of_ne (mul_le_mul_of_nonneg_left (le_of_lt hd) (le_of_lt h))
    exact fun e => ne_of_lt h (TField.mul_left_cancel' (ne_of_lt hd).symm e)

theorem binary_weight (k : TreeN) : W TreeN.two k = E k := by
    induction k with
    | nil =>
        change inv (𝟙 : QStar) = E TreeN.zero
        rw [inv_one, eps_zero]
    | cons a k ih =>
        cases a
        have hp : 𝟘 < C TreeN.two := natCast_pos (TreeN.zero_lt_succ TreeN.one)
        change W TreeN.two (TreeN.succ k) = E (TreeN.succ k)
        apply TField.mul_left_cancel' (ne_of_lt hp).symm
        rw [omegaSectorCylinderWeight_step TreeN.two hp k, ih, ← TreeN.one_add k, eps_add]
        change E k = C TreeN.two * (inv (C TreeN.two) * E k)
        rw [← mul_assoc, mul_inv_cancel' (ne_of_lt hp).symm, one_mul]

theorem binary_law (n k : TreeN) :
    (𝟙 + E n) * (threeQ * angleAt n k) = 𝟙 + -E (k+k) := by
    have hp : r249P TreeN.zero = twoQ := by
        change (𝟙 : QStar) + C TreeN.one = twoQ
        rw [natCast_one]
    have hd : r249P (twoPow n) + -r249P TreeN.zero = C (twoPow n) := by
        rw [hp]
        change (𝟙 + (𝟙 + C (twoPow n))) + -(𝟙 + 𝟙) = C (twoPow n)
        rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add,
            add_comm (𝟙 : QStar) (C (twoPow n)), add_sub_cancel_right]
    have hm : r249P (twoPow n) + -𝟙 = 𝟙 + C (twoPow n) :=
        r249_p_minus_one (twoPow n)
    have h := path_angle_trace TreeN.zero (twoPow n) k
    rw [sieveFactor_mul_normalizedTrace _ _ (TreeN.zero_lt_succ TreeN.zero),
        hd, hp, hm, add_comm twoQ 𝟙] at h
    change (threeQ * (𝟙 + C (twoPow n))) * angleAt n k =
        C (twoPow n) * (𝟙 + -W TreeN.two (k+k)) at h
    rw [binary_weight, mul_comm threeQ, mul_assoc] at h
    apply TField.mul_left_cancel' (natCast_twoPow_ne (K := QStar) n)
    rw [← mul_assoc, left_distrib (C (twoPow n)) 𝟙, mul_one, natCast_twoPow_mul_eps,
        add_comm (C (twoPow n)) 𝟙]
    exact h

theorem diagonal (n : TreeN) : threeQ * angleAt n n = 𝟙 + -E n := by
    have hp : (𝟘 : QStar) < 𝟙 + E n :=
        lt_trans zero_lt_one (lt_add_of_pos_right (eps_pos n))
    apply TField.mul_left_cancel' (ne_of_lt hp).symm
    rw [binary_law, eps_add, left_distrib, mul_one, mul_neg, right_distrib, one_mul,
        neg_add, ← add_assoc, add_sub_cancel_right]

theorem next_depth (n : TreeN) : angleAt n n < angleAt n (TreeN.succ n) := by
    have h := TreeN.lt_trans (TreeN.add_lt_add_left n (TreeN.lt_succ_self n))
        (TreeN.add_lt_add_right (TreeN.succ n) (TreeN.lt_succ_self n))
    have ht := add_lt_add_left (𝟙 : QStar) (neg_lt_neg (eps_lt_of_lt h))
    rw [← binary_law n n, ← binary_law n (TreeN.succ n)] at ht
    intro he
    exact ht (mul_le_mul_of_nonneg_left
        (le_trans zero_le_one (le_add_of_nonneg_right (eps_nonneg n)))
        (mul_le_mul_of_nonneg_left (le_of_lt three_pos) he))

theorem cap (n k : TreeN) : threeQ * angleAt n k < 𝟙 :=
    strict_third TreeN.zero (twoPow n) k (twoPow_pos n)

theorem strict_gap {x y : QStar} (hx : threeQ*x < 𝟙) (hy : threeQ*y < 𝟙) :
    𝟙 < threeQ * (𝟙 + -(x+y)) := by
    have ht : threeQ*(x+y) < twoQ := by
        rw [left_distrib]
        exact add_lt_add_of_lt_of_le hx (le_of_lt hy)
    have hs := add_lt_add_left threeQ (neg_lt_neg ht)
    rw [add_sub_cancel_right] at hs
    rw [left_distrib, mul_one, mul_neg]
    exact hs

theorem finite_gap (n : TreeN) :
    threeQ * (𝟙 + -(angleAt n n + angleAt n (TreeN.succ n))) ≤ 𝟙 + (E n + E n) := by
    have hh := add_le_add_left (𝟙 : QStar)
        (neg_le_neg (add_le_add_left (angleAt n n) (le_of_lt (next_depth n))))
    apply le_trans (mul_le_mul_of_nonneg_left (le_of_lt three_pos) hh)
    apply le_of_eq
    rw [left_distrib, mul_one, mul_neg, left_distrib, diagonal,
        add_add_add_comm (𝟙 : QStar) (-(E n)) 𝟙 (-(E n)), ← neg_add,
        neg_add twoQ, neg_neg, ← add_assoc, add_sub_cancel_right]

theorem signal_distance {x y : QStar} (hx : threeQ*x < 𝟙) (hy : threeQ*y < 𝟙) :
    abs (signal x + -signal y) = fourQ * ((𝟙 + -(x+y))*abs (x + -y)) := by
    rw [difference, abs_mul, abs_mul (𝟙 + -(x+y)), abs_of_zero_le (gap_nonneg x y hx hy),
        abs_of_zero_le (le_of_lt four_pos)]

theorem best_four : best * fourQ = threeQ := by
    rw [best, mul_right_comm, inv_mul_cancel' (ne_of_lt four_pos).symm, one_mul]

theorem distance_pos {x y : QStar} (h : x ≠ y) : 𝟘 < abs (x + -y) := by
    apply abs_pos_of_ne
    exact fun e => h (eq_of_add_neg_eq_zero e)

theorem strict_bound {x y : QStar} (hx : threeQ*x < 𝟙) (hy : threeQ*y < 𝟙)
    (h : x ≠ y) : abs (x + -y) < best * abs (signal x + -signal y) := by
    have hi := scale_lt (distance_pos h) (strict_gap hx hy)
    rw [mul_one, mul_comm (abs (x + -y)), mul_assoc] at hi
    rw [signal_distance hx hy, ← mul_assoc best, best_four]
    exact hi

def tolerance (a : QStar) : QStar := inv threeQ * (threeQ + -(a * fourQ))

theorem tolerance_pos {a : QStar} (ha : a < best) : 𝟘 < tolerance a := by
    have hl := scale_lt four_pos ha
    rw [mul_comm fourQ a, mul_comm fourQ best, best_four] at hl
    have hp := add_lt_add_right (-(a*fourQ)) hl
    rw [add_neg_cancel] at hp
    exact mul_pos (inv_pos three_pos) hp

theorem reduction {a g : QStar} (hg : 𝟙 ≤ threeQ*g)
    (ha : a < best) (h : threeQ*g < 𝟙 + tolerance a) : (a*fourQ)*g < 𝟙 := by
    have hi := mul_le_mul_of_nonneg_left (le_of_lt (tolerance_pos ha)) hg
    rw [mul_one, ← mul_assoc, mul_comm (tolerance a) threeQ] at hi
    have he : threeQ * tolerance a = threeQ + -(a*fourQ) := by
        rw [tolerance, ← mul_assoc, mul_inv_cancel' (ne_of_lt three_pos).symm, one_mul]
    rw [he] at hi
    intro hn
    have hc := add_le_add hn hi
    rw [← right_distrib, add_left_comm (a*fourQ) threeQ, add_neg_cancel, add_zero] at hc
    exact h hc

theorem scalar_witness {a : QStar} (ha : a < best) :
    ∃ m : TreeN,
        let n := TreeN.succ m
        let x := angleAt n n
        let y := angleAt n (TreeN.succ n)
        a * abs (signal x + -signal y) < abs (x + -y) := by
    let m := epsIndex (tolerance a)
    let n := TreeN.succ m
    let x := angleAt n n
    let y := angleAt n (TreeN.succ n)
    have he : E n + E n < tolerance a := by
        rw [show E n + E n = E m from eps_succ_add m]
        exact eps_epsIndex_lt (tolerance_pos ha)
    have hx : threeQ*x < 𝟙 := cap n n
    have hy : threeQ*y < 𝟙 := cap n (TreeN.succ n)
    have hg := reduction (gap x y hx hy) ha
        (lt_of_le_of_lt (finite_gap n) (add_lt_add_left 𝟙 he))
    have hd : 𝟘 < abs (x + -y) := distance_pos (ne_of_lt (next_depth n))
    have ht := scale_lt hd hg
    rw [mul_one, mul_comm (abs (x + -y)), mul_assoc (a*fourQ), mul_assoc a] at ht
    refine ⟨m, ?_⟩
    change a * abs (signal x + -signal y) < abs (x + -y)
    rw [signal_distance hx hy]
    exact ht

end CNNA.Contrast.Sharp
