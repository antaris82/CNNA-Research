import HaarSieveInterval

open CSR CRing TField TOField LocalStar

namespace LocalStar.Rootless.HaarSieve

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "halfQ" => (eps TreeN.one : QStar)

set_option warningAsError true
set_option maxHeartbeats 1300000

theorem weight_step (q n : TreeN) (hq : 𝟘 < C q) :
    W q (succ n) = inv (C q) * W q n :=
    eq_inv_mul_of_mul_eq (ne_zero_of_pos hq) (omegaSectorCylinderWeight_step q hq n)

theorem weight_zero (q : TreeN) : W q TreeN.zero = 𝟙 := inv_one

theorem weight_mono (q : TreeN) (hq : TreeN.PathLT TreeN.zero q)
    {m n : TreeN} (h : TreeN.PathLE m n) : W q n ≤ W q m := by
    have hc : 𝟘 < C q := natCast_pos hq
    have h1 : (𝟙 : QStar) ≤ C q := by
        have hh : TreeN.PathLE TreeN.one q := TreeN.succ_le_of_lt hq
        have hh' := natCast_le (K := QStar) hh
        rwa [natCast_one] at hh'
    have hi := inv_le_inv zero_lt_one h1
    rw [inv_one] at hi
    induction h with
    | zero_le k =>
        change W q k ≤ W q TreeN.zero
        rw [weight_zero]
        induction k with
        | nil => exact TOField.le_refl (𝟙 : QStar)
        | cons a k ih =>
            cases a
            change W q (succ k) ≤ 𝟙
            rw [weight_step q k hc]
            have ht := mul_le_mul (le_of_lt (inv_pos hc)) hi
                (omegaSectorCylinderWeight_nonneg q hc k) ih
            rwa [one_mul] at ht
    | @succ_le a b i j _ ih =>
        cases i
        cases j
        change W q (succ b) ≤ W q (succ a)
        rw [weight_step q a hc, weight_step q b hc]
        exact mul_le_mul_of_nonneg_left (le_of_lt (inv_pos hc)) ih

def retained (c : TreeN) : QStar := halfQ * (𝟙 + inv (C (succ c)))

theorem retained_zero : retained TreeN.zero = 𝟙 := by
    change halfQ * (𝟙 + inv (C TreeN.one)) = 𝟙
    rw [natCast_one, inv_one, left_distrib, mul_one]
    exact (eps_succ_add TreeN.zero).trans eps_zero

theorem retained_pos (c : TreeN) : 𝟘 < retained c :=
    mul_pos (eps_pos _) (lt_trans zero_lt_one
        (lt_add_of_pos_right (inv_pos (natCast_pos (TreeN.zero_lt_succ c)))))

theorem retained_step (b : TreeN) :
    retained b * (𝟙 + -W (succ (succ b)) TreeN.two) = retained (succ b) := by
    let a := C (succ b)
    let q := C (succ (succ b))
    have ha : a ≠ 𝟘 := natCast_succ_ne_zero b
    have hq : q ≠ 𝟘 := natCast_succ_ne_zero (succ b)
    have hp : 𝟘 < q := natCast_pos (TreeN.zero_lt_succ _)
    have hp₁ : 𝟙 + inv a = q * inv a := by
        change 𝟙 + inv a = (𝟙+a)*inv a
        rw [right_distrib, one_mul, mul_inv_cancel' ha, add_comm]
    have hp₂ : 𝟙 + -inv q = a * inv q := by
        change 𝟙 + -inv q = C (succ b) * inv (C (succ (succ b)))
        rw [← r181Arity_difference (succ b), right_distrib,
            mul_inv_cancel' hq, neg_mul, one_mul]
    have ht : (𝟙 + inv a) * (𝟙 + -inv q) = 𝟙 := by
        rw [hp₁, hp₂, mul_comm a, mul_mul_mul_comm, mul_inv_cancel' hq, inv_mul_cancel' ha, one_mul]
    have hf : 𝟙 + -(inv q*inv q) = (𝟙 + -inv q)*(𝟙 + inv q) := by
        rw [right_distrib, one_mul, neg_mul, left_distrib, mul_one,
            neg_add, ← add_assoc, add_sub_cancel_right]
    change halfQ * (𝟙 + inv a) * (𝟙 + -W (succ (succ b)) (succ (succ TreeN.zero))) =
        halfQ * (𝟙 + inv q)
    rw [weight_step _ _ hp, weight_step _ _ hp, weight_zero, mul_one, hf,
        mul_assoc halfQ, ← mul_assoc (𝟙 + inv a), ht, one_mul]

theorem all_arities (c : TreeN) :
    depthProduct (fun _ => true) TreeN.two c = retained c := by
    induction c with
    | nil => exact retained_zero.symm
    | cons a b ih =>
        cases a
        change depthProduct (fun _ => true) TreeN.two b *
            (𝟙 + -W (succ (succ b)) TreeN.two) = retained (succ b)
        rw [ih, retained_step]

theorem retained_lower (sel : TreeN → Bool) (k c : TreeN) :
    retained c ≤ depthProduct sel (succ (succ k)) c := by
    let n := succ (succ k)
    induction c with
    | nil =>
        change retained TreeN.zero ≤ (𝟙 : QStar)
        rw [retained_zero]
        exact le_refl _
    | cons a b ih =>
        cases a
        let q := succ (succ b)
        have hq := TreeN.zero_lt_succ (succ b)
        have hp : 𝟘 < C q := natCast_pos hq
        have hmn : TreeN.PathLE TreeN.two n :=
            .succ_le _ _ (.succ_le _ _ (TreeN.zero_le k))
        have hu : W q TreeN.two ≤ 𝟙 := by
            have he := weight_mono q hq (TreeN.zero_le TreeN.two)
            rwa [weight_zero] at he
        have h2 := sub_nonneg_of_le hu
        have hf := add_le_add_left (𝟙 : QStar) (neg_le_neg (weight_mono q hq hmn))
        have hi := add_le_add_left (𝟙 : QStar)
            (neg_le_neg (omegaSectorCylinderWeight_nonneg q hp TreeN.two))
        rw [neg_zero, add_zero] at hi
        change retained (succ b) ≤
            (if sel q then depthProduct sel n b * (𝟙 + -W q n) else depthProduct sel n b)
        rw [← retained_step]
        split
        · exact mul_le_mul (le_of_lt (retained_pos b)) ih h2 hf
        · have hv := mul_le_mul_of_nonneg_left (le_of_lt (retained_pos b)) hi
          rw [mul_one] at hv
          exact le_trans hv ih

def envelope : TreeN → TreeN → QStar
    | [], c => halfQ * (𝟙 + -inv (C (succ c)))
    | _::k, c => eps (succ k) * (𝟙 + -inv (C (succ c)))

theorem retained_complement (c : TreeN) :
    𝟙 + -retained c = envelope TreeN.zero c := by
    have hh : halfQ + halfQ = 𝟙 := (eps_succ_add TreeN.zero).trans eps_zero
    change 𝟙 + -(halfQ * (𝟙 + inv (C (succ c)))) = halfQ * (𝟙 + -inv (C (succ c)))
    rw [left_distrib, mul_one, neg_add, ← add_assoc, left_distrib, mul_one, mul_neg,
        show 𝟙 + -halfQ = halfQ by rw [← hh, add_sub_cancel_right]]

theorem tight_defect (sel : TreeN → Bool) (k c : TreeN) :
    let d := 𝟙 + -(sieveProduct sel c * traceProduct sel (succ (succ k)) c)
    𝟘 ≤ d ∧ d ≤ envelope k c := by
    have he := traceProduct_relative_error_with_cutoff sel k c
    dsimp only at he ⊢
    refine ⟨he.1, ?_⟩
    cases k with
    | nil =>
        rw [sieveProduct_mul_traceProduct]
        change _ ≤ envelope TreeN.zero c
        rw [← retained_complement]
        exact add_le_add_left _ (neg_le_neg (retained_lower sel TreeN.zero c))
    | cons a k =>
        cases a
        exact he.2

theorem envelope_limit (k c : TreeN) : envelope k c ≤ halfQ := by
    have hi := add_le_add_left (𝟙 : QStar)
        (neg_le_neg (le_of_lt (inv_pos (natCast_pos (K := QStar) (TreeN.zero_lt_succ c)))))
    rw [neg_zero, add_zero] at hi
    have ht (n : TreeN) (hn : TreeN.PathLE TreeN.one n) :
            eps n * (𝟙 + -inv (C (succ c))) ≤ halfQ := by
        have hm := mul_le_mul_of_nonneg_left (le_of_lt (eps_pos n)) hi
        rw [mul_one] at hm
        exact le_trans hm (eps_le_eps hn)
    cases k with
    | nil => exact ht TreeN.one (.succ_le _ _ (TreeN.zero_le _))
    | cons a k => exact ht (succ k) (.succ_le _ _ (TreeN.zero_le _))

end LocalStar.Rootless.HaarSieve
