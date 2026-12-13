module

public import LocalStar.PolyIdentity
public import LocalStar.Algebra
public import TreeAnalysis.Canonicity

@[expose] public section

/-!
# Task 34, Phase G — `5` is not a square in `QStar`

The arithmetic dependency of a constructive quadratic extension `QStar(√5)`: **no element of the
Foundation field `QStar` squares to `5`** (`five_not_square`).  Here `5 = 𝟙 + 𝟙 + 𝟙 + 𝟙 + 𝟙` is
formed in `QStar` itself (`fiveQ`); no foreign numeral is used.

Proof (all on the Foundation carriers `TreeN`, `TreeZ`, `QStar`):
* parity on `TreeN` and `TreeZ` (`tn_parity`, `z_parity`) and its exclusivity
  (`z_even_ne_odd`: `k + k ≠ j + j + 1`);
* odd squares are `≡ 1 (mod 8)` (`odd_sq`);
* **descent** (`sq5_halve`): if `m² = 5 n²` in `TreeZ` then `m = 2m'`, `n = 2n'` and
  `m'² = 5 n'²`; for `n` odd the equation is impossible modulo `8`, for `m` odd it is impossible
  modulo `2`; the factor `4` is cancelled with `TreeZ.mul_left_cancel`;
* induction on the bound `absN n` (`sq5_zero`): `m² = 5 n² → n = 0`;
* a putative root `x = ofF f` is cleared by its denominator (`TreeQ.ofZ_den_mul_ofF`), giving
  `num² = 5 den²` in `TreeZ` with `den ≠ 0`.

Polynomial identities are kernel-checked `PolyId` certificates (`decide +kernel`).
Consequence (`norm5_eq_zero`): the norm form `a² − 5 b²` vanishes only at `a = b = 0`.
-/

open CSR CRing TField TOField TreeZ

namespace LocalStar
namespace FiveSq

open PolyId

/-- Symbolic variables for the certificates. -/
def X0 : PE := PE.var TreeN.zero
def X1 : PE := PE.var (TreeN.succ TreeN.zero)
def X2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
/-- `5` and `4` as sums of units (generic). -/
def fiveS {S : Type} [Add S] (o : S) : S := o + o + o + o + o
def fourS {S : Type} [Add S] (o : S) : S := o + o + o + o

/-- `5` in `TreeZ`. -/
abbrev fiveZ : TreeZ := fiveS 𝟙
/-- `5` in `QStar`. -/
abbrev fiveQ : QStar := fiveS 𝟙

/-! ## Parity -/

theorem tn_parity : ∀ n : TreeN, ∃ k : TreeN, n = k + k ∨ n = TreeN.succ (k + k)
  | [] => ⟨[], Or.inl rfl⟩
  | c :: n => by
    obtain ⟨k, hk⟩ := tn_parity n
    cases c
    cases hk with
    | inl h => exact ⟨k, Or.inr (by rw [h]; rfl)⟩
    | inr h =>
      refine ⟨TreeN.succ k, Or.inl ?_⟩
      rw [h, TreeN.succ_add, TreeN.add_succ]
      rfl

theorem ofN_double (k : TreeN) : ofN (k + k) = ofN k + ofN k := ofN_add k k

theorem ofN_double_succ (k : TreeN) : ofN (TreeN.succ (k + k)) = ofN k + ofN k + 𝟙 := by
  rw [← TreeN.add_one, ofN_add, ofN_add]
  rfl

theorem tn_ofN_parity (n : TreeN) : ∃ k : TreeZ, ofN n = k + k ∨ ofN n = k + k + 𝟙 := by
  obtain ⟨k, hk⟩ := tn_parity n
  cases hk with
  | inl h => exact ⟨ofN k, Or.inl (by rw [h, ofN_double])⟩
  | inr h => exact ⟨ofN k, Or.inr (by rw [h, ofN_double_succ])⟩

theorem c_negodd : polyCheck (-(X0 + X0 + PE.one)) ((-X0 + -PE.one) + (-X0 + -PE.one) + PE.one) = true := by
  decide +kernel

/-- Every tree integer is even or odd. -/
theorem z_parity (z : TreeZ) : ∃ k : TreeZ, z = k + k ∨ z = k + k + 𝟙 :=
  match sign z with
  | Sign.zero e => ⟨𝟘, Or.inl (by rw [e, add_zero])⟩
  | Sign.pos n e => by
    rw [e]
    exact tn_ofN_parity _
  | Sign.neg n e => by
    rw [e]
    obtain ⟨k, hk⟩ := tn_ofN_parity (TreeN.succ n)
    cases hk with
    | inl h => exact ⟨-k, Or.inl (by rw [h, neg_add])⟩
    | inr h =>
      refine ⟨-k + -𝟙, Or.inr ?_⟩
      rw [h]
      exact polyCheck_sound (lookup [k]) c_negodd

theorem tn_double_ne_one (n : TreeN) : TreeN.succ n + TreeN.succ n ≠ TreeN.one := by
  intro h
  rw [TreeN.succ_add, TreeN.add_succ] at h
  exact nomatch TreeN.succ_injective h

theorem c_dd1 : polyCheck (X0 + X0 + PE.one) (-(-X0 + -X0) + PE.one) = true := by decide +kernel
theorem id_dd1 {K : Type} [CRing K] (x : K) : x + x + 𝟙 = -(-x + -x) + 𝟙 := polyCheck_sound (lookup [x]) c_dd1

/-- No tree integer doubles to `1`. -/
theorem z_double_ne_one (d : TreeZ) : d + d ≠ 𝟙 :=
  match sign d with
  | Sign.zero e => by
    rw [e, add_zero]
    intro h
    exact nomatch ofN_injective (m := TreeN.zero) (n := TreeN.one) h
  | Sign.pos n e => by
    rw [e, ← ofN_add]
    intro h
    exact tn_double_ne_one n (ofN_injective (n := TreeN.one) h)
  | Sign.neg n e => by
    rw [e]
    intro h
    have h1 : ofN (TreeN.succ n) + ofN (TreeN.succ n) + 𝟙 = 𝟘 := by
      rw [id_dd1, h]
      exact neg_add_cancel _
    rw [← ofN_add] at h1
    have h2 : ofN (TreeN.succ (TreeN.succ n + TreeN.succ n)) = 𝟘 := by
      rw [← TreeN.add_one, ofN_add]
      exact h1
    exact ofN_ne_zero (TreeN.zero_lt_succ _) h2

theorem c_eo : polyCheck ((X0 + -X1) + (X0 + -X1)) ((X0 + X0) + -(X1 + X1)) = true := by decide +kernel
theorem c_eo2 : polyCheck ((X1 + X1 + PE.one) + -(X1 + X1)) PE.one = true := by decide +kernel
theorem id_eo {K : Type} [CRing K] (k j : K) : (k + -j) + (k + -j) = (k + k) + -(j + j) :=
  polyCheck_sound (lookup [k, j]) c_eo
theorem id_eo2 {K : Type} [CRing K] (k j : K) : (j + j + 𝟙) + -(j + j) = 𝟙 :=
  polyCheck_sound (lookup [k, j]) c_eo2

/-- **Parity exclusivity** in `TreeZ`. -/
theorem z_even_ne_odd (k j : TreeZ) : k + k ≠ j + j + 𝟙 := by
  intro h
  apply z_double_ne_one (k + -j)
  rw [id_eo, h]
  exact id_eo2 k j

/-! ## Odd squares modulo eight -/

/-- `8 A + 1` (generic). -/
def e8p1 {S : Type} [Add S] (o A : S) : S := A + A + A + A + A + A + A + A + o

theorem c_os1 : polyCheck (((X0 + X0) + (X0 + X0) + PE.one) * ((X0 + X0) + (X0 + X0) + PE.one))
    (e8p1 PE.one (X0 * X0 + X0 * X0 + X0)) = true := by decide +kernel
theorem c_os2 : polyCheck (((X0 + X0 + PE.one) + (X0 + X0 + PE.one) + PE.one) *
      ((X0 + X0 + PE.one) + (X0 + X0 + PE.one) + PE.one))
    (e8p1 PE.one (X0 * X0 + X0 * X0 + X0 + X0 + X0 + PE.one)) = true := by decide +kernel

/-- **Odd squares are `1` modulo `8`.** -/
theorem odd_sq (j : TreeZ) : ∃ A : TreeZ, (j + j + 𝟙) * (j + j + 𝟙) = e8p1 𝟙 A := by
  obtain ⟨t, ht⟩ := z_parity j
  cases ht with
  | inl h =>
    refine ⟨t * t + t * t + t, ?_⟩
    rw [h]
    exact polyCheck_sound (lookup [t]) c_os1
  | inr h =>
    refine ⟨t * t + t * t + t + t + t + 𝟙, ?_⟩
    rw [h]
    exact polyCheck_sound (lookup [t]) c_os2

/-! ## The descent step -/

theorem c_d1 : polyCheck ((X0 + X0) * (X0 + X0))
    ((X0 * X0 + X0 * X0) + (X0 * X0 + X0 * X0)) = true := by decide +kernel
theorem c_d2 : polyCheck (fiveS PE.one * ((X1 + X1 + PE.one) * (X1 + X1 + PE.one)))
    ((fiveS (X1 * X1 + X1 * X1) + fiveS (X1 + X1) + PE.one + PE.one) +
      (fiveS (X1 * X1 + X1 * X1) + fiveS (X1 + X1) + PE.one + PE.one) + PE.one) = true := by decide +kernel
theorem c_d3 : polyCheck (fourS PE.one * (X0 + X0)) (e8p1 PE.one X0 + -PE.one) = true := by decide +kernel
theorem c_d4 : polyCheck (fiveS PE.one * e8p1 PE.one X1 + -PE.one)
    (fourS PE.one * (fiveS X1 + fiveS X1 + PE.one)) = true := by decide +kernel
theorem c_d5 : polyCheck ((X0 + X0 + PE.one) * (X0 + X0 + PE.one))
    ((X0 * X0 + X0 * X0 + X0 + X0) + (X0 * X0 + X0 * X0 + X0 + X0) + PE.one) = true := by decide +kernel
theorem c_d6 : polyCheck (fiveS PE.one * ((X1 + X1) * (X1 + X1)))
    (fiveS (X1 * X1 + X1 * X1) + fiveS (X1 * X1 + X1 * X1)) = true := by decide +kernel
theorem c_d7 : polyCheck ((X0 + X0) * (X0 + X0)) (fourS PE.one * (X0 * X0)) = true := by decide +kernel
theorem c_d8 : polyCheck (fiveS PE.one * ((X1 + X1) * (X1 + X1)))
    (fourS PE.one * (fiveS PE.one * (X1 * X1))) = true := by decide +kernel

section Ids
variable {K : Type} [CRing K]
theorem id_d1 (j k : K) : (j + j) * (j + j) = (j * j + j * j) + (j * j + j * j) := polyCheck_sound (lookup [j, k]) c_d1
theorem id_d2 (j k : K) : fiveS 𝟙 * ((k + k + 𝟙) * (k + k + 𝟙)) =
    (fiveS (k * k + k * k) + fiveS (k + k) + 𝟙 + 𝟙) + (fiveS (k * k + k * k) + fiveS (k + k) + 𝟙 + 𝟙) + 𝟙 :=
  polyCheck_sound (lookup [j, k]) c_d2
theorem id_d3 (j k : K) : fourS 𝟙 * (j + j) = e8p1 𝟙 j + -𝟙 := polyCheck_sound (lookup [j, k]) c_d3
theorem id_d4 (j k : K) : fiveS 𝟙 * e8p1 𝟙 k + -𝟙 = fourS 𝟙 * (fiveS k + fiveS k + 𝟙) := polyCheck_sound (lookup [j, k]) c_d4
theorem id_d5 (j k : K) : (j + j + 𝟙) * (j + j + 𝟙) = (j * j + j * j + j + j) + (j * j + j * j + j + j) + 𝟙 :=
  polyCheck_sound (lookup [j, k]) c_d5
theorem id_d6 (j k : K) : fiveS 𝟙 * ((k + k) * (k + k)) = fiveS (k * k + k * k) + fiveS (k * k + k * k) :=
  polyCheck_sound (lookup [j, k]) c_d6
theorem id_d7 (j k : K) : (j + j) * (j + j) = fourS 𝟙 * (j * j) := polyCheck_sound (lookup [j, k]) c_d7
theorem id_d8 (j k : K) : fiveS 𝟙 * ((k + k) * (k + k)) = fourS 𝟙 * (fiveS 𝟙 * (k * k)) := polyCheck_sound (lookup [j, k]) c_d8
end Ids

theorem fourZ_ne_zero : (fourS 𝟙 : TreeZ) ≠ 𝟘 := by decide

/-- **Descent step**: `m² = 5 n²` forces `m`, `n` even, with halves satisfying the same equation. -/
theorem sq5_halve {m n : TreeZ} (h : m * m = fiveZ * (n * n)) :
    ∃ m' n' : TreeZ, m = m' + m' ∧ n = n' + n' ∧ m' * m' = fiveZ * (n' * n') := by
  obtain ⟨k, hk⟩ := z_parity n
  obtain ⟨j, hj⟩ := z_parity m
  cases hk with
  | inr hn =>
    exfalso
    cases hj with
    | inl hm =>
      rw [hm, hn, id_d1 j k, id_d2 j k] at h
      exact z_even_ne_odd _ _ h
    | inr hm =>
      obtain ⟨A, hA⟩ := odd_sq j
      obtain ⟨B, hB⟩ := odd_sq k
      rw [hm, hn, hA, hB] at h
      have e : fourS 𝟙 * (A + A) = fourS 𝟙 * (fiveS B + fiveS B + 𝟙) := by
        rw [id_d3 A B, h]
        exact id_d4 A B
      exact z_even_ne_odd _ _ (TreeZ.mul_left_cancel fourZ_ne_zero e)
  | inl hn =>
    cases hj with
    | inr hm =>
      exfalso
      rw [hm, hn, id_d5 j k, id_d6 j k] at h
      exact z_even_ne_odd _ _ h.symm
    | inl hm =>
      refine ⟨j, k, hm, hn, ?_⟩
      rw [hm, hn, id_d7 j k, id_d8 j k] at h
      exact TreeZ.mul_left_cancel fourZ_ne_zero h

theorem absN_double (k : TreeZ) : absN (k + k) = absN k + absN k :=
  match sign k with
  | Sign.zero e => by rw [e, add_zero]; rfl
  | Sign.pos n e => by rw [e, ← ofN_add, absN_ofN, absN_ofN]
  | Sign.neg n e => by rw [e, ← neg_add, ← ofN_add, absN_neg, absN_neg, absN_ofN, absN_ofN]

/-- **Descent**: `m² = 5 n²` in `TreeZ` forces `n = 0`. -/
theorem sq5_zero_bound : ∀ (N : TreeN) (m n : TreeZ), TreeN.PathLT (absN n) N →
    m * m = fiveZ * (n * n) → n = 𝟘
  | [], _, _, hN, _ => absurd hN (TreeN.not_lt_zero _)
  | c :: N, m, n, hN, h => by
    cases c
    obtain ⟨m', n', _, hn, h'⟩ := sq5_halve h
    match TreeZ.decEq n' 𝟘 with
    | isTrue e => rw [hn, e, add_zero]
    | isFalse ne =>
      exfalso
      have hlt : TreeN.PathLT (absN n') (absN n) := by
        rw [hn, absN_double]
        exact TreeN.lt_add_of_pos (absN_pos ne)
      exact ne (sq5_zero_bound N m' n' (TreeN.lt_of_lt_of_le hlt (TreeN.le_of_lt_succ hN)) h')

theorem sq5_zero {m n : TreeZ} (h : m * m = fiveZ * (n * n)) : n = 𝟘 :=
  sq5_zero_bound (TreeN.succ (absN n)) m n (TreeN.lt_succ_self _) h

/-! ## `5` is not a square in `QStar` -/

theorem ofZ_fiveZ : TreeQ.ofZ (α := ChildOmega) fiveZ = fiveQ := by
  unfold fiveZ fiveQ fiveS
  rw [TreeQ.ofZ_add, TreeQ.ofZ_add, TreeQ.ofZ_add, TreeQ.ofZ_add, TreeQ.ofZ_one]

theorem c_q1 : polyCheck ((X0 * X1) * (X0 * X1)) (X0 * X0 * (X1 * X1)) = true := by decide +kernel
theorem id_q1 {K : Type} [CRing K] (a c : K) : (a * c) * (a * c) = a * a * (c * c) :=
  polyCheck_sound (lookup [a, c]) c_q1

/-- **G. `5` is not a square in `QStar`.** -/
theorem five_not_square (x : QStar) : x * x ≠ fiveQ := by
  intro hx
  obtain ⟨f, hf⟩ := TreeQ.exists_ofF x
  have hD := TreeQ.ofZ_den_mul_ofF (α := ChildOmega) f
  rw [← hf] at hD
  have e : TreeQ.ofZ (α := ChildOmega) (f.num * f.num) =
      TreeQ.ofZ (α := ChildOmega) (fiveZ * (ofN f.den * ofN f.den)) := by
    rw [TreeQ.ofZ_mul, TreeQ.ofZ_mul, TreeQ.ofZ_mul, ofZ_fiveZ, ← hD,
      id_q1, hx, mul_comm]
  have hz := sq5_zero (TreeQ.ofZ_injective e)
  exact ofN_ne_zero f.pos hz

/-- `x² = 5 y²` in `QStar` forces `y = 0`. -/
theorem sq5Q_zero {x y : QStar} (h : x * x = fiveQ * (y * y)) : y = 𝟘 := by
  match decEqK y 𝟘 with
  | isTrue e => exact e
  | isFalse ne =>
    exfalso
    apply five_not_square (x * inv y)
    rw [id_q1, h, mul_assoc, ← id_q1, mul_inv_cancel' ne, mul_one, mul_one]

/-- **G. The norm form of `QStar[√5]` is anisotropic**: `a² − 5 b² = 0` only for `a = b = 0`. -/
theorem norm5_eq_zero {a b : QStar} (h : a * a + -(fiveQ * (b * b)) = 𝟘) : a = 𝟘 ∧ b = 𝟘 := by
  have h1 : a * a = fiveQ * (b * b) := eq_of_add_neg_eq_zero h
  have hb := sq5Q_zero h1
  refine ⟨?_, hb⟩
  rw [hb, mul_zero, mul_zero] at h1
  match decEqK a 𝟘 with
  | isTrue e => exact e
  | isFalse ne => exact absurd (eq_zero_of_mul_eq_zero_left ne h1) ne

end FiveSq
end LocalStar

end
