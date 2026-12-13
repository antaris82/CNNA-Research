module

public import LocalStar.WiredNetwork

@[expose] public section

/-!
# Closed forms of the measured wired resistance and conductance

All statements are about the measured resistance `wiredR b n` of the actual wired network
(`LocalStar.WiredNetwork`); they are derived from the network recurrence `wiredR_succ`.

Notation in the docstrings: `B := natCast b`, `β := binv b = 1/B`, `t_n := β^n = 1/b^n`.

* `wiredR_mul_bm1` (`b ≥ 1`): `R_n · (B − 1) = 1 − β^n`;
* `wiredR_closed` (`b ≥ 2`): `R_n = (1 − β^n) / (B − 1)`, with `Rinf b := 1/(B − 1)`;
* `Rinf_sub_wiredR` (`b ≥ 2`): `R_∞ − R_n = β^n / (B − 1)`;  `pw_binv_eq` identifies `β^n` with
  `1 / b^n` for the intrinsic count `b^n = powN b n`;
* `wiredR_one` (`b = 1`): `R_n = n`; `wiredR_one_unbounded`: unbounded;
* `wiredG b n := 1 / R_{n+1}` — the conductance at positive depth (reindexed, `1/R_0` is never
  formed); `wiredG_sub` (`b ≥ 2`): `g_{n+1} − (B − 1) = (B − 1)/(b^{n+1} − 1)`, with nonzero
  denominator; `wiredG_tail_le`: `0 ≤ g_{n+1} − (B − 1) ≤ β^n`.
-/

open CSR CRing TField TOField FinSum
open TreeN (PathLT PathLE succ)

namespace LocalStar.Wired

variable {b : TreeN}

/-- `B − 1` in `QStar`. -/
def bm1 (b : TreeN) : QStar := natCast b + -𝟙

/-- `R_∞ := 1/(B − 1)`. -/
def Rinf (b : TreeN) : QStar := inv (bm1 b)

theorem bm1_pos (hb : PathLT TreeN.one b) : 𝟘 < bm1 b := by
  have h : natCast (K := QStar) (succ TreeN.one) ≤ natCast b := two_le_natCast hb
  have e : natCast (K := QStar) (succ TreeN.one) = 𝟙 + 𝟙 := by
    show 𝟙 + (𝟙 + 𝟘) = 𝟙 + 𝟙
    rw [add_zero]
  rw [e] at h
  have h2 := add_le_add_right (-𝟙) h
  rw [add_sub_cancel_right] at h2
  exact lt_of_lt_of_le zero_lt_one h2

theorem one_le_bm1 (hb : PathLT TreeN.one b) : 𝟙 ≤ bm1 b := by
  have h : natCast (K := QStar) (succ TreeN.one) ≤ natCast b := two_le_natCast hb
  have e : natCast (K := QStar) (succ TreeN.one) = 𝟙 + 𝟙 := by
    show 𝟙 + (𝟙 + 𝟘) = 𝟙 + 𝟙
    rw [add_zero]
  rw [e] at h
  have h2 := add_le_add_right (-𝟙) h
  rw [add_sub_cancel_right] at h2
  exact h2

theorem bm1_ne_zero (hb : PathLT TreeN.one b) : bm1 b ≠ 𝟘 := ne_zero_of_pos (bm1_pos hb)

theorem Rinf_pos (hb : PathLT TreeN.one b) : 𝟘 < Rinf b := inv_pos (bm1_pos hb)

theorem Rinf_le_one (hb : PathLT TreeN.one b) : Rinf b ≤ 𝟙 := by
  have h := inv_le_inv zero_lt_one (one_le_bm1 hb)
  rw [inv_one] at h
  exact h

theorem bm1_mul_Rinf (hb : PathLT TreeN.one b) : bm1 b * Rinf b = 𝟙 :=
  mul_inv_cancel' (bm1_ne_zero hb)

/-- `R_n · (B − 1) = 1 − (1/b)^n` for every `b ≥ 1`. -/
theorem wiredR_mul_bm1 (hb : PathLT TreeN.zero b) :
    (n : TreeN) → wiredR b n * bm1 b = 𝟙 + -pw (binv b) n
  | [] => by
    show wiredR b TreeN.zero * bm1 b = 𝟙 + -pw (binv b) TreeN.zero
    rw [wiredR_zero, zero_mul, pw_zero, add_neg_cancel]
  | c :: n => by
    cases c
    show wiredR b (succ n) * bm1 b = 𝟙 + -pw (binv b) (succ n)
    rw [wiredR_succ hb n, pw_succ, mul_right_comm, right_distrib, one_mul,
      wiredR_mul_bm1 hb n]
    unfold bm1
    rw [add_assoc, ← add_assoc (-𝟙), neg_add_cancel, zero_add, right_distrib,
      natCast_mul_binv hb, neg_mul, mul_comm (pw (binv b) n)]

/-- **Closed form** for `b ≥ 2`: `R_n = (1 − (1/b)^n)/(B − 1)`. -/
theorem wiredR_closed (hb : PathLT TreeN.one b) (n : TreeN) :
    wiredR b n = (𝟙 + -pw (binv b) n) * Rinf b := by
  rw [← wiredR_mul_bm1 (zero_lt_of_one_lt hb) n, mul_assoc, bm1_mul_Rinf hb, mul_one]

/-- **Tail identity** for `b ≥ 2`: `R_∞ − R_n = (1/b)^n/(B − 1)`. -/
theorem Rinf_sub_wiredR (hb : PathLT TreeN.one b) (n : TreeN) :
    Rinf b + -wiredR b n = pw (binv b) n * Rinf b := by
  rw [wiredR_closed hb n, right_distrib, one_mul, neg_add, neg_mul, neg_neg, ← add_assoc,
    add_neg_cancel, zero_add]

/-- `(1/b)^n = 1/b^n` with the intrinsic count `b^n = powN b n`. -/
theorem pw_binv_eq (hb : PathLT TreeN.zero b) (n : TreeN) :
    pw (binv b) n = inv (natCast (powN b n)) := by
  unfold binv
  rw [pw_inv (natCast_ne_zero_of_pos hb), natCast_powN]

/-- The tail is nonnegative and bounded by `(1/b)^n` (for `b ≥ 2`). -/
theorem Rinf_sub_wiredR_bounds (hb : PathLT TreeN.one b) (n : TreeN) :
    𝟘 ≤ Rinf b + -wiredR b n ∧ Rinf b + -wiredR b n ≤ pw (binv b) n := by
  rw [Rinf_sub_wiredR hb n]
  have h0 := pw_nonneg (binv_nonneg (zero_lt_of_one_lt hb)) n
  refine ⟨mul_nonneg h0 (le_of_lt (Rinf_pos hb)), ?_⟩
  have h := mul_le_mul_of_nonneg_left h0 (Rinf_le_one hb)
  rw [mul_one] at h
  exact h

/-- `R_n < R_∞` (for `b ≥ 2`). -/
theorem wiredR_lt_Rinf (hb : PathLT TreeN.one b) (n : TreeN) : wiredR b n < Rinf b := by
  have h : 𝟘 < Rinf b + -wiredR b n := by
    rw [Rinf_sub_wiredR hb n]
    exact mul_pos (pw_pos (binv_pos (zero_lt_of_one_lt hb)) n) (Rinf_pos hb)
  have h2 := add_lt_add_right (wiredR b n) h
  rw [zero_add, sub_add_cancel'] at h2
  exact h2

/-! ## Arity one -/

theorem binv_one : binv TreeN.one = 𝟙 := by
  unfold binv
  rw [natCast_one, inv_one]

/-- For `b = 1` the wired network is a single path: `R_n = n`. -/
theorem wiredR_one : (n : TreeN) → wiredR TreeN.one n = natCast n
  | [] => rfl
  | c :: n => by
    cases c
    show wiredR TreeN.one (succ n) = natCast (succ n)
    rw [wiredR_succ (b := TreeN.one) (TreeN.zero_lt_succ TreeN.zero) n, binv_one, mul_one, wiredR_one n]
    rfl

/-- For `b = 1` the wired resistance is unbounded. -/
theorem wiredR_one_unbounded (M : QStar) : ∃ n : TreeN, M < wiredR TreeN.one n := by
  refine ⟨succ (archBound M), ?_⟩
  rw [wiredR_one]
  exact lt_of_le_of_lt (le_archBound M) (natCast_lt (TreeN.lt_succ_self _))

/-! ## Conductance at positive depth -/

/-- The wired conductance at positive depth, reindexed: `wiredG b n = 1/R_{n+1}`. -/
def wiredG (b n : TreeN) : QStar := inv (wiredR b (succ n))

/-- `g_∞ := B − 1`. -/
def Ginf (b : TreeN) : QStar := bm1 b

theorem wiredG_pos (hb : PathLT TreeN.zero b) (n : TreeN) : 𝟘 < wiredG b n :=
  inv_pos (wiredR_pos hb (TreeN.zero_lt_succ n))

theorem wiredG_mul_wiredR (hb : PathLT TreeN.zero b) (n : TreeN) :
    wiredG b n * wiredR b (succ n) = 𝟙 :=
  inv_mul_cancel' (wiredR_ne_zero hb (TreeN.zero_lt_succ n))

/-- `b^(n+1) − 1 > 0` in `QStar` for `b ≥ 2`. -/
theorem powDen_pos (hb : PathLT TreeN.one b) (n : TreeN) :
    𝟘 < pw (natCast (K := QStar) b) (succ n) + -𝟙 := by
  have hB := one_le_natCast (zero_lt_of_one_lt hb)
  have h1 : 𝟙 ≤ pw (natCast (K := QStar) b) n := by
    have h := pw_le_pw zero_le_one hB n
    rw [pw_one_base] at h
    exact h
  have h2 : bm1 b ≤ pw (natCast (K := QStar) b) (succ n) + -𝟙 := by
    unfold bm1
    apply add_le_add_right
    have h := mul_le_mul_of_nonneg_left (natCast_nonneg b) h1
    rw [mul_one] at h
    exact h
  exact lt_of_lt_of_le (bm1_pos hb) h2

/-- Generic field identity behind the conductance tail. -/
theorem inv_sub_of_rel {c R D : QStar} (hR : R ≠ 𝟘) (hD : D ≠ 𝟘) (h : c * R * (D + 𝟙) = D) :
    inv R + -c = c * inv D := by
  apply mul_left_cancel' (mul_ne_zero' hR hD)
  rw [left_distrib, mul_right_comm R D (inv R), mul_inv_cancel' hR, one_mul,
    mul_assoc R D (c * inv D), mul_left_comm D c (inv D), mul_inv_cancel' hD, mul_one,
    mul_neg]
  conv => lhs; lhs; rw [← h]
  have e : c * R * D = R * D * c := by rw [mul_comm c R, mul_right_comm]
  rw [left_distrib, mul_one, e, add_right_comm, add_neg_cancel, zero_add, mul_comm c R]

/-- **Conductance identity** (`b ≥ 2`, positive depth `n+1`):
`g_{n+1} − (B − 1) = (B − 1)/(b^{n+1} − 1)`. -/
theorem wiredG_sub (hb : PathLT TreeN.one b) (n : TreeN) :
    wiredG b n + -Ginf b = Ginf b * inv (pw (natCast (K := QStar) b) (succ n) + -𝟙) := by
  have hb0 := zero_lt_of_one_lt hb
  apply inv_sub_of_rel (wiredR_ne_zero hb0 (TreeN.zero_lt_succ n))
    (ne_zero_of_pos (powDen_pos hb n))
  unfold Ginf
  rw [sub_add_cancel', mul_comm (bm1 b), wiredR_mul_bm1 hb0, right_distrib, one_mul, neg_mul]
  unfold binv
  rw [pw_inv (natCast_ne_zero_of_pos hb0), inv_mul_cancel' (pw_ne_zero
    (natCast_ne_zero_of_pos hb0) _), add_comm]

/-- **Conductance tail bounds** (`b ≥ 2`): `0 ≤ g_{n+1} − (B − 1) ≤ (1/b)^n`. -/
theorem wiredG_tail_bounds (hb : PathLT TreeN.one b) (n : TreeN) :
    𝟘 ≤ wiredG b n + -Ginf b ∧ wiredG b n + -Ginf b ≤ pw (binv b) n := by
  have hb0 := zero_lt_of_one_lt hb
  have hP := powDen_pos hb n
  rw [wiredG_sub hb n]
  refine ⟨mul_nonneg (le_of_lt (bm1_pos hb)) (le_of_lt (inv_pos hP)), ?_⟩
  -- `(B − 1) · B^n ≤ B^(n+1) − 1`
  have hBn := pw_pos (natCast_pos (K := QStar) hb0) n
  have hkey : bm1 b * pw (natCast b) n ≤ pw (natCast (K := QStar) b) (succ n) + -𝟙 := by
    unfold bm1
    rw [right_distrib, neg_mul, one_mul, pw_succ]
    apply add_le_add_left
    apply neg_le_neg
    have h := pw_le_pw zero_le_one (one_le_natCast hb0) n
    rw [pw_one_base] at h
    exact h
  have h1 := inv_le_inv (mul_pos (bm1_pos hb) hBn) hkey
  have h2 := mul_le_mul_of_nonneg_left (le_of_lt (bm1_pos hb)) h1
  unfold Ginf
  rw [inv_mul_distrib (bm1_ne_zero hb) (ne_zero_of_pos hBn), ← mul_assoc,
    mul_inv_cancel' (bm1_ne_zero hb), one_mul] at h2
  unfold binv
  rw [pw_inv (natCast_ne_zero_of_pos hb0)]
  exact h2

end LocalStar.Wired
end
