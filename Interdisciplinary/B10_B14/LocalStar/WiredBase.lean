module

public import TreeAnalysis.DyadicPrecision
public import LocalStar.Algebra

@[expose] public section

/-!
# Intrinsic powers and small ordered-field facts for the wired-tree theory

* `pw x k` — the `k`-th power of an element of any commutative ring, by structural recursion on
  the unary path `k : TreeN` (`pw x 0 = 1`, `pw x (k+1) = x * pw x k`);
* `powN b k` — the intrinsic path count `b^k : TreeN`, by the same recursion with `TreeN.mul`;
  `natCast_powN` identifies its image in an ordered field with `pw (natCast b) k`;
* `binv b := inv (natCast b)` in `QStar`, together with its positivity / nonvanishing for
  `b ≥ 1` (`PathLT zero b`) and the bound `binv b ≤ 1/2` for `b ≥ 2` (`PathLT one b`);
* the comparison `pw (binv b) k ≤ eps k` for `b ≥ 2`, used for the explicit convergence moduli.

No new number system is introduced: all values live in the Foundation's `QStar` (or a generic
`TOField`), all counts in `TreeN`.
-/

open CSR CRing TField TOField FinSum
open TreeN (PathLT PathLE succ)

namespace LocalStar.Wired

section Ring

variable {K : Type} [CRing K]

/-- `x^k`, by structural recursion on the unary path `k`. -/
def pw (x : K) : TreeN → K
  | [] => 𝟙
  | _ :: k => x * pw x k

theorem pw_zero (x : K) : pw x TreeN.zero = 𝟙 := rfl

theorem pw_succ (x : K) (k : TreeN) : pw x (succ k) = x * pw x k := rfl

theorem pw_one (x : K) : pw x TreeN.one = x := mul_one x

theorem pw_mul (x y : K) : (k : TreeN) → pw (x * y) k = pw x k * pw y k
  | [] => (mul_one 𝟙).symm
  | _ :: k => by
    show x * y * pw (x * y) k = x * pw x k * (y * pw y k)
    rw [pw_mul x y k, mul_mul_mul_comm]

theorem pw_add (x : K) (m : TreeN) : (n : TreeN) → pw x (m + n) = pw x m * pw x n
  | [] => by
    rw [show m + [] = m from TreeN.add_zero m]
    exact (mul_one _).symm
  | _ :: n => by
    rw [UnaryPath.cons_eq_extend, TreeN.add_succ]
    show x * pw x (m + n) = pw x m * (x * pw x n)
    rw [pw_add x m n, mul_left_comm]

theorem pw_one_base : (k : TreeN) → pw (𝟙 : K) k = 𝟙
  | [] => rfl
  | _ :: k => by
    show 𝟙 * pw 𝟙 k = 𝟙
    rw [pw_one_base k, one_mul]

end Ring

/-- The intrinsic path count `b^k`. -/
def powN (b : TreeN) : TreeN → TreeN
  | [] => TreeN.one
  | _ :: k => b * powN b k

section Field

variable {K : Type} [TOField K]

theorem natCast_powN (b : TreeN) : (k : TreeN) → natCast (K := K) (powN b k) = pw (natCast b) k
  | [] => natCast_one
  | _ :: k => by
    show natCast (b * powN b k) = natCast b * pw (natCast b) k
    rw [natCast_mul, natCast_powN b k]

theorem pw_nonneg {x : K} (hx : 𝟘 ≤ x) : (k : TreeN) → 𝟘 ≤ pw x k
  | [] => zero_le_one
  | _ :: k => mul_nonneg hx (pw_nonneg hx k)

theorem pw_pos {x : K} (hx : 𝟘 < x) : (k : TreeN) → 𝟘 < pw x k
  | [] => zero_lt_one
  | _ :: k => mul_pos hx (pw_pos hx k)

theorem pw_ne_zero {x : K} (hx : x ≠ 𝟘) : (k : TreeN) → pw x k ≠ 𝟘
  | [] => one_ne_zero'
  | _ :: k => mul_ne_zero' hx (pw_ne_zero hx k)

theorem pw_le_one {x : K} (h0 : 𝟘 ≤ x) (h1 : x ≤ 𝟙) : (k : TreeN) → pw x k ≤ 𝟙
  | [] => TOField.le_refl _
  | _ :: k => by
    have h := mul_le_mul h0 h1 (pw_nonneg h0 k) (pw_le_one h0 h1 k)
    rw [one_mul] at h
    exact h

theorem pw_le_pw {x y : K} (h0 : 𝟘 ≤ x) (h : x ≤ y) : (k : TreeN) → pw x k ≤ pw y k
  | [] => TOField.le_refl _
  | _ :: k => mul_le_mul h0 h (pw_nonneg h0 k) (pw_le_pw h0 h k)

theorem pw_inv {x : K} (hx : x ≠ 𝟘) : (k : TreeN) → pw (inv x) k = inv (pw x k)
  | [] => inv_one.symm
  | _ :: k => by
    show inv x * pw (inv x) k = inv (x * pw x k)
    rw [pw_inv hx k, inv_mul_distrib hx (pw_ne_zero hx k)]

/-- `pw x (k+1) ≤ pw x k` for `0 ≤ x ≤ 1`. -/
theorem pw_succ_le {x : K} (h0 : 𝟘 ≤ x) (h1 : x ≤ 𝟙) (k : TreeN) : pw x (succ k) ≤ pw x k := by
  have h := mul_le_mul_of_nonneg_right (pw_nonneg h0 k) h1
  rw [one_mul] at h
  exact h

theorem pw_antitone {x : K} (h0 : 𝟘 ≤ x) (h1 : x ≤ 𝟙) {m n : TreeN} (h : PathLE m n) :
    pw x n ≤ pw x m := by
  obtain ⟨k, hk⟩ := TreeN.exists_of_le h
  rw [hk, pw_add]
  have h2 := mul_le_mul_of_nonneg_left (pw_nonneg h0 m) (pw_le_one h0 h1 k)
  rw [mul_one] at h2
  exact h2

end Field

/-! ## The reciprocal of the arity in `QStar` -/

/-- `1/b` in `QStar`. -/
def binv (b : TreeN) : QStar := inv (natCast b)

theorem natCast_ne_zero_of_pos' {b : TreeN} (hb : PathLT TreeN.zero b) :
    natCast (K := QStar) b ≠ 𝟘 := natCast_ne_zero_of_pos hb

theorem natCast_pos' {b : TreeN} (hb : PathLT TreeN.zero b) : 𝟘 < natCast (K := QStar) b :=
  natCast_pos hb

theorem binv_pos {b : TreeN} (hb : PathLT TreeN.zero b) : 𝟘 < binv b := inv_pos (natCast_pos hb)

theorem binv_nonneg {b : TreeN} (hb : PathLT TreeN.zero b) : 𝟘 ≤ binv b := le_of_lt (binv_pos hb)

theorem binv_ne_zero {b : TreeN} (hb : PathLT TreeN.zero b) : binv b ≠ 𝟘 :=
  ne_zero_of_pos (binv_pos hb)

theorem natCast_mul_binv {b : TreeN} (hb : PathLT TreeN.zero b) : natCast b * binv b = 𝟙 :=
  mul_inv_cancel' (natCast_ne_zero_of_pos hb)

theorem binv_mul_natCast {b : TreeN} (hb : PathLT TreeN.zero b) : binv b * natCast b = 𝟙 :=
  inv_mul_cancel' (natCast_ne_zero_of_pos hb)

theorem zero_lt_of_one_lt {b : TreeN} (hb : PathLT TreeN.one b) : PathLT TreeN.zero b :=
  TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) hb

theorem one_le_natCast {b : TreeN} (hb : PathLT TreeN.zero b) : 𝟙 ≤ natCast (K := QStar) b := by
  have h : natCast (K := QStar) TreeN.one ≤ natCast b := natCast_le (TreeN.succ_le_of_lt hb)
  rw [natCast_one] at h
  exact h

theorem binv_le_one {b : TreeN} (hb : PathLT TreeN.zero b) : binv b ≤ 𝟙 := by
  have h := inv_le_inv zero_lt_one (one_le_natCast hb)
  rw [inv_one] at h
  exact h

/-- `2 ≤ b` in `QStar` for `b ≥ 2`. -/
theorem two_le_natCast {b : TreeN} (hb : PathLT TreeN.one b) :
    natCast (K := QStar) TreeN.two ≤ natCast b :=
  natCast_le (TreeN.succ_le_of_lt hb)

/-- `pw (natCast 2) k = natCast (twoPow k)`. -/
theorem pw_two_eq_twoPow : (k : TreeN) → pw (natCast (K := QStar) TreeN.two) k = natCast (twoPow k)
  | [] => natCast_one.symm
  | _ :: k => by
    show natCast TreeN.two * pw (natCast TreeN.two) k = natCast (twoPow k + twoPow k)
    rw [pw_two_eq_twoPow k, natCast_add]
    show (𝟙 + (𝟙 + 𝟘)) * natCast (twoPow k) = _
    rw [add_zero, right_distrib, one_mul]

/-- `(1/b)^k ≤ eps k = 1/2^k` for `b ≥ 2`. -/
theorem pw_binv_le_eps {b : TreeN} (hb : PathLT TreeN.one b) (k : TreeN) :
    pw (binv b) k ≤ eps k := by
  have hb0 := zero_lt_of_one_lt hb
  unfold binv
  rw [pw_inv (natCast_ne_zero_of_pos hb0)]
  unfold eps
  apply inv_le_inv (natCast_twoPow_pos k)
  rw [← pw_two_eq_twoPow]
  exact pw_le_pw (natCast_nonneg _) (two_le_natCast hb) k

end LocalStar.Wired
end
