import HaarBracket

open CSR CRing TField TOField LocalStar

namespace LocalStar.Rootless.HaarSieve

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "ε" => (eps : TreeN → QStar)
local notation "hQ" => (eps TreeN.one : QStar)

set_option warningAsError true
set_option maxHeartbeats 1300000

theorem quarter (x : QStar) : x * (𝟙 + -x) ≤ hQ*hQ := by
    have hh : hQ + hQ = 𝟙 := (eps_succ_add TreeN.zero).trans eps_zero
    have hp := LocalStar.mul_self_nonneg (hQ + -x)
    rw [right_distrib, left_distrib, mul_neg, left_distrib, neg_mul, neg_mul_neg, mul_comm x hQ,
        add_assoc, ← add_assoc (-(hQ*x)), ← neg_add, ← right_distrib, hh, one_mul] at hp
    apply le_of_sub_nonneg
    rw [left_distrib, mul_one, mul_neg, neg_add, neg_neg]
    exact hp

theorem prev_gap (b : TreeN) :
    let a := inv (C (succ b))
    let x := inv (C (succ (succ b)))
    (𝟙 + -x) * a = x ∧ a + -x = x*a := by
    let a := C (succ b)
    let q := C (succ (succ b))
    have hq : q ≠ 𝟘 := natCast_succ_ne_zero _
    have ha : a ≠ 𝟘 := natCast_succ_ne_zero _
    have hf : 𝟙 + -inv q = a * inv q := by
        change 𝟙 + -inv q = (C (succ b)) * inv q
        rw [← r181Arity_difference (succ b), right_distrib, mul_inv_cancel' hq, neg_mul, one_mul]
    have he : (𝟙 + -inv q) * inv a = inv q := by
        rw [hf, mul_comm a, mul_assoc, mul_inv_cancel' ha, mul_one]
    refine ⟨he, ?_⟩
    rw [right_distrib, one_mul, neg_mul] at he
    change inv a + -inv q = inv q * inv a
    rw [← he, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    rw [he]

theorem cubic (b : TreeN) :
    let q := succ (succ b)
    W q (succ TreeN.two) ≤ ε TreeN.two * (inv (C (succ b)) + -inv (C q)) := by
    let q := succ (succ b)
    let a := inv (C (succ b))
    let x := inv (C q)
    have hq : 𝟘 < C q := natCast_pos (TreeN.zero_lt_succ _)
    have ha : 𝟘 ≤ a := le_of_lt (inv_pos (natCast_pos (TreeN.zero_lt_succ b)))
    have hx : 𝟘 ≤ x := le_of_lt (inv_pos hq)
    have he : (𝟙 + -x)*a = x := (prev_gap b).1
    have hg : a + -x = x*a := (prev_gap b).2
    have ht := mul_le_mul_of_nonneg_right (mul_nonneg hx ha) (quarter x)
    rw [mul_mul_mul_comm x (𝟙 + -x), he, mul_assoc x x] at ht
    have hh : ε TreeN.two = hQ*hQ := eps_add TreeN.one TreeN.one
    change W q (succ (succ (succ TreeN.zero))) ≤ ε TreeN.two * (a + -x)
    rw [hg, hh, weight_step _ _ hq, weight_step _ _ hq, weight_step _ _ hq, weight_zero, mul_one]
    exact ht

theorem finer_weight (b k : TreeN) :
    let q := succ (succ b)
    W q (succ (succ (succ k))) ≤ ε (succ (succ k)) * (inv (C (succ b)) + -inv (C q)) := by
    let q := succ (succ b)
    let slope := inv (C (succ b)) + -inv (C q)
    have hq : 𝟘 < C q := natCast_pos (TreeN.zero_lt_succ _)
    have hu : TreeN.PathLE TreeN.two q := .succ_le _ _ (.succ_le _ _ (TreeN.zero_le b))
    have hi : inv (C q) ≤ inv (C TreeN.two) := inv_le_inv (natCast_pos (K := QStar) (TreeN.zero_lt_succ TreeN.one)) (natCast_le hu)
    induction k with
    | nil => exact cubic b
    | cons a k ih =>
        cases a
        let n := succ (succ k)
        change W q (succ (succ n)) ≤ ε (succ n)*slope
        rw [weight_step _ _ hq, ← TreeN.one_add n, eps_add, mul_assoc]
        exact mul_le_mul (le_of_lt (inv_pos hq)) hi
            (omegaSectorCylinderWeight_nonneg q hq (succ n)) ih

def sharp (k c : TreeN) : QStar := ε (succ k) * (𝟙 + -inv (C (succ c)))

theorem sharp_step (sel : TreeN → Bool) (k c : TreeN) :
    𝟙 + -depthProduct sel (succ (succ (succ k))) c ≤ sharp (succ k) c := by
    let n := succ (succ (succ k))
    let u := ε (succ (succ k))
    induction c with
    | nil =>
        change 𝟙 + -(𝟙 : QStar) ≤ u*(𝟙 + -inv (C TreeN.one))
        rw [natCast_one, inv_one, add_neg_cancel, mul_zero]
        exact le_refl _
    | cons a b ih =>
        cases a
        let q := succ (succ b)
        let r := depthProduct sel n b
        let w := W q n
        let s := inv (C (succ b)) + -inv (C q)
        have hw : 𝟘 ≤ w := omegaSectorCylinderWeight_nonneg q (natCast_pos (TreeN.zero_lt_succ _)) n
        have hg : w ≤ u*s := finer_weight b k
        have ht : sharp (succ k) (succ b) = sharp (succ k) b + u*s := by
            unfold sharp s u
            rw [← left_distrib, add_assoc 𝟙, ← add_assoc (-inv (C (succ b))),
                neg_add_cancel, zero_add]
        have hr := (tight_defect sel (succ k) b).1
        rw [sieveProduct_mul_traceProduct] at hr
        have h1 : r ≤ 𝟙 := le_of_sub_nonneg hr
        change 𝟙 + -(if sel q then r*(𝟙 + -w) else r) ≤ sharp (succ k) (succ b)
        rw [ht]
        split
        · have hs := mul_le_mul_of_nonneg_right hw h1
          rw [one_mul] at hs
          rw [left_distrib, mul_one, mul_neg, neg_add, neg_neg, ← add_assoc]
          exact add_le_add ih (le_trans hs hg)
        · exact le_trans ih (le_add_of_nonneg_right (le_trans hw hg))

theorem sharp_defect (sel : TreeN → Bool) (k c : TreeN) :
    let d := 𝟙 + -(sieveProduct sel c * traceProduct sel (succ (succ k)) c)
    𝟘 ≤ d ∧ d ≤ sharp k c := by
    refine ⟨(tight_defect sel k c).1, ?_⟩
    cases k with
    | nil => exact (tight_defect sel TreeN.zero c).2
    | cons a k =>
        cases a
        rw [sieveProduct_mul_traceProduct]
        exact sharp_step sel k c

end LocalStar.Rootless.HaarSieve
