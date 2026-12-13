module

public import LocalStar.ScalarApprox

@[expose] public section

/-!
# Task 09 — Logical strength of located choice versus unrestricted completeness

**Status of the primary question.**  `TreeR.UnrestrictedCompleteness QStar →
LocatedChoice QStar` is **not** proved here; it remains **OPEN**.  No separation is claimed.

This module locates the missing step exactly, by inserting one intermediate principle between
`SequenceApprox` and `CauchyApprox`:

* `CauchyPointApprox K`: every real Cauchy sequence **with a modulus** has rational approximants
  at the a-priori precision `eps i` at **every** index `i`.  It is `SequenceApprox K` restricted
  to Cauchy sequences, and `CauchyApprox K` with the schedule fixed to the identity
  (`cauchyPointApprox_iff_idSchedule`).

Results (all proved, no hypothesis beyond the displayed ones):

* **Reduction from arbitrary to Cauchy sequences** (`locatedChoice_of_cauchyPointApprox`,
  `cauchyPointApprox_iff_locatedChoice`): `CauchyPointApprox K ↔ LocatedChoice K`.  The proof
  encodes an arbitrary, possibly **unbounded** sequence `x` with thresholds `p n < r n` into the
  null sequence `encSeq n = 4·eps n·(clamp_{[p n, r n]} (x n) − p n)/(r n − p n)`, built by
  class-level operations (`clampR` is a quotient lift of rational truncation; no representative
  is selected and no bound on `x` is assumed); its values lie in `[0, 4·eps n]`, so it is Cauchy
  with modulus `k ↦ k + 2` (`encSeq_cauchy`).  One approximant at precision `eps n` decodes the
  `n`-th bit (`decode_true`, `decode_false`).
* **Why `CauchyApprox` (≡ unrestricted completeness) does not decode the same encoding**:
  approximation data only see the limit (`approxData_of_same_limit`), and for `encSeq` the
  constant approximation `0` is already approximation data, unconditionally
  (`approxData_encSeq_trivial`).  The failed property is *precision at a prescribed index*:
  `CauchyApprox` lets the schedule `M` be chosen after the sequence.
* **Forced decisions need no choice** (`uniqueBit`, `boolChoice_of_unique`,
  `locatedChoice_of_separated`): bits that are computable from representatives and uniquely
  determined by the class assemble into a bit function by `Quot.recOnSubsingleton`.  Hence
  located choice holds unconditionally whenever every `x n` lies outside `[p n, r n]`; the
  selection content of `LocatedChoice` lies entirely in the overlap regions.

Consequently, for `QStar` (`scalar_strength_chain`):
`LocatedChoice ↔ SequenceApprox ↔ CauchyPointApprox → CauchyApprox ↔ UnrestrictedCompleteness`,
and the open implication `U → L` is **equivalent** to `CauchyApprox QStar → CauchyPointApprox
QStar`: whether eventual approximation data with a sequence-dependent schedule can be upgraded
to approximation at an a-priori schedule.
-/

open CSR CRing TField TOField TreeR
open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace Scalar

variable {K : Type} [TOField K]

/-! ## Rational truncation -/

/-- Truncation of a rational to the interval `[p, r]`. -/
def clampQ (p r a : K) : K := if a ≤ p then p else if r ≤ a then r else a

theorem clampQ_of_le {p r a : K} (h : a ≤ p) : clampQ p r a = p := ite_eq_left h

theorem clampQ_of_ge {p r a : K} (h1 : p < a) (h2 : r ≤ a) : clampQ p r a = r := by
  unfold clampQ
  rw [ite_eq_right h1, ite_eq_left h2]

theorem clampQ_of_mid {p r a : K} (h1 : p < a) (h2 : a < r) : clampQ p r a = a := by
  unfold clampQ
  rw [ite_eq_right h1, ite_eq_right h2]

theorem clampQ_le_of {p r a t : K} (hp : p ≤ t) (ha : a ≤ t ∨ r ≤ t) :
    clampQ p r a ≤ t := by
  cases TOField.le_or_lt a p with
  | inl h1 => rw [clampQ_of_le h1]; exact hp
  | inr h1 =>
    cases TOField.le_or_lt r a with
    | inl h2 =>
      rw [clampQ_of_ge h1 h2]
      cases ha with
      | inl h => exact TOField.le_trans h2 h
      | inr h => exact h
    | inr h2 =>
      rw [clampQ_of_mid h1 h2]
      cases ha with
      | inl h => exact h
      | inr h => exact TOField.le_trans (TOField.le_of_lt h2) h

theorem le_clampQ_of {p r a t : K} (hr : t ≤ r) (ha : t ≤ a ∨ t ≤ p) :
    t ≤ clampQ p r a := by
  cases TOField.le_or_lt a p with
  | inl h1 =>
    rw [clampQ_of_le h1]
    cases ha with
    | inl h => exact TOField.le_trans h h1
    | inr h => exact h
  | inr h1 =>
    cases TOField.le_or_lt r a with
    | inl h2 => rw [clampQ_of_ge h1 h2]; exact hr
    | inr h2 =>
      rw [clampQ_of_mid h1 h2]
      cases ha with
      | inl h => exact h
      | inr h => exact TOField.le_trans h (TOField.le_of_lt h1)

theorem clampQ_ge {p r : K} (hpr : p ≤ r) (a : K) : p ≤ clampQ p r a :=
  le_clampQ_of hpr (Or.inr (TOField.le_refl p))

theorem clampQ_le {p r : K} (hpr : p ≤ r) (a : K) : clampQ p r a ≤ r :=
  clampQ_le_of hpr (Or.inr (TOField.le_refl r))

theorem clampQ_le_add_abs {p r : K} (hpr : p ≤ r) (a b : K) :
    clampQ p r a ≤ clampQ p r b + abs (a + -b) := by
  have hd : 𝟘 ≤ abs (a + -b) := abs_nonneg _
  have hab : a ≤ b + abs (a + -b) := by
    have h := lower_of_abs (TOField.le_refl (abs (a + -b)))
    rw [add_comm] at h
    exact h
  cases TOField.le_or_lt b p with
  | inl h1 =>
    rw [clampQ_of_le h1]
    exact clampQ_le_of (le_add_of_nonneg_right hd)
      (Or.inl (TOField.le_trans hab (TOField.add_le_add_right _ h1)))
  | inr h1 =>
    cases TOField.le_or_lt r b with
    | inl h2 =>
      rw [clampQ_of_ge h1 h2]
      exact clampQ_le_of (TOField.le_trans hpr (le_add_of_nonneg_right hd))
        (Or.inr (le_add_of_nonneg_right hd))
    | inr h2 =>
      rw [clampQ_of_mid h1 h2]
      exact clampQ_le_of (TOField.le_trans (TOField.le_of_lt h1) (le_add_of_nonneg_right hd))
        (Or.inl hab)

/-- Truncation is `1`-Lipschitz. -/
theorem abs_clampQ_sub {p r : K} (hpr : p ≤ r) (a b : K) :
    abs (clampQ p r a + -clampQ p r b) ≤ abs (a + -b) := by
  apply abs_le_of
  · have h := clampQ_le_add_abs hpr b a
    rw [abs_sub_comm, add_comm] at h
    have h2 := TOField.neg_le_neg (sub_le_of_le_add h)
    rw [neg_sub'] at h2
    exact h2
  · have h := clampQ_le_add_abs hpr a b
    rw [add_comm] at h
    exact sub_le_of_le_add h


theorem neg_le_sub_of_le_add {a u e : K} (h : a ≤ u + e) : -e ≤ u + -a := by
  apply le_sub_iff_add_le
  have h2 := TOField.add_le_add_right (-e) h
  rw [add_sub_cancel_right, add_comm] at h2
  exact h2

theorem le_add_of_sub_le' {x y e : K} (h : x + -e ≤ y) : x ≤ y + e := by
  have h2 := TOField.add_le_add_right e h
  rw [add_assoc, neg_add_cancel, add_zero] at h2
  exact h2

/-! ## Truncation of reals -/

/-- Pointwise truncation of rational Cauchy data (same modulus). -/
def clampSeq {p r : K} (hpr : p ≤ r) (c : CSeq K) : CSeq K :=
  ⟨fun n => clampQ p r (c.seq n), c.mod, fun k m n hm hn =>
    TOField.le_trans (abs_clampQ_sub hpr _ _) (c.isMod k m n hm hn)⟩

theorem clampSeq_resp {p r : K} (hpr : p ≤ r) (a b : CSeq K) (h : SeqEquiv a.seq b.seq) :
    SeqEquiv (clampSeq hpr a).seq (clampSeq hpr b).seq := fun k => by
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => TOField.le_trans (abs_clampQ_sub hpr _ _) (hN n hn)⟩

/-- **Truncation of a real to `[p, r]`**, defined on classes without selecting representatives. -/
def clampR {p r : K} (hpr : p ≤ r) : TreeR K → TreeR K :=
  lift1 (clampSeq hpr) (clampSeq_resp hpr)

theorem clampR_mk {p r : K} (hpr : p ≤ r) (c : CSeq K) :
    clampR hpr (mkR c) = mkR (clampSeq hpr c) := rfl

theorem ofQ_le_clampR {p r : K} (hpr : p ≤ r) (x : TreeR K) : ofQ p ≤ clampR hpr x := by
  induction x using ind_mkR with | h c => ?_
  exact rnonneg_mk (c := addSeq (clampSeq hpr c) (negSeq (constSeq p)))
    (seqNonneg_of_eventually_nonneg TreeN.zero (fun n _ => sub_nonneg_of_le (clampQ_ge hpr (c.seq n))))

theorem clampR_le_ofQ {p r : K} (hpr : p ≤ r) (x : TreeR K) : clampR hpr x ≤ ofQ r := by
  induction x using ind_mkR with | h c => ?_
  exact rnonneg_mk (c := addSeq (constSeq r) (negSeq (clampSeq hpr c)))
    (seqNonneg_of_eventually_nonneg TreeN.zero (fun n _ => sub_nonneg_of_le (clampQ_le hpr (c.seq n))))

theorem clampR_le_of {p r u : K} (hpr : p ≤ r) (hp : p ≤ u) {x : TreeR K} (h : x ≤ ofQ u) :
    clampR hpr x ≤ ofQ u := by
  revert h
  induction x using ind_mkR with | h c => ?_
  intro h
  have hs := seqNonneg_of_rnonneg (c := addSeq (constSeq u) (negSeq c)) h
  apply rnonneg_mk (c := addSeq (constSeq u) (negSeq (clampSeq hpr c)))
  intro k
  obtain ⟨N, hN⟩ := hs k
  refine ⟨N, fun n hn => ?_⟩
  have h1 : c.seq n ≤ u + eps k := le_add_eps_of_neg_le _ (hN n hn)
  have h2 : clampQ p r (c.seq n) ≤ u + eps k :=
    clampQ_le_of (TOField.le_trans hp (le_add_of_nonneg_right (eps_nonneg k))) (Or.inl h1)
  exact neg_le_sub_of_le_add h2

theorem le_clampR_of {p r t : K} (hpr : p ≤ r) (hr : t ≤ r) {x : TreeR K} (h : ofQ t ≤ x) :
    ofQ t ≤ clampR hpr x := by
  revert h
  induction x using ind_mkR with | h c => ?_
  intro h
  have hs := seqNonneg_of_rnonneg (c := addSeq c (negSeq (constSeq t))) h
  apply rnonneg_mk (c := addSeq (clampSeq hpr c) (negSeq (constSeq t)))
  intro k
  obtain ⟨N, hN⟩ := hs k
  refine ⟨N, fun n hn => ?_⟩
  have h1 : t ≤ c.seq n + eps k := le_add_eps_of_neg_le _ (hN n hn)
  have h1' : t + -eps k ≤ c.seq n := by
    have h3 := TOField.add_le_add_right (-eps k) h1
    rw [add_sub_cancel_right] at h3
    exact h3
  have hte : t + -eps k ≤ r := by
    have h4 := TOField.add_le_add_left t (TOField.neg_le_neg (eps_nonneg (K := K) k))
    rw [neg_zero, add_zero] at h4
    exact TOField.le_trans h4 hr
  have h2 : t + -eps k ≤ clampQ p r (c.seq n) := le_clampQ_of hte (Or.inl h1')
  exact neg_le_sub_of_le_add (le_add_of_sub_le' h2)

/-- A strict lower bound on the truncation is a strict lower bound on the real. -/
theorem lt_of_lt_clampR {p r t : K} (hpr : p ≤ r) (hpt : p ≤ t) {x : TreeR K}
    (h : ofQ t < clampR hpr x) : ofQ t < x := by
  obtain ⟨q, h1, h2⟩ := exists_rat_between h
  cases lt_cotrans x h1 with
  | inl h3 => exact h3
  | inr h3 =>
    have h4 := clampR_le_of hpr (TOField.le_trans hpt (TOField.le_of_lt (lt_of_ofQ_lt h1)))
      (TreeR.le_of_lt h3)
    exact absurd h2 (TreeR.not_lt_of_le h4)

/-- A strict upper bound on the truncation is a strict upper bound on the real. -/
theorem lt_of_clampR_lt {p r t : K} (hpr : p ≤ r) (htr : t ≤ r) {x : TreeR K}
    (h : clampR hpr x < ofQ t) : x < ofQ t := by
  obtain ⟨q, h1, h2⟩ := exists_rat_between h
  cases lt_cotrans x h2 with
  | inl h3 =>
    have h4 := le_clampR_of hpr (TOField.le_trans (TOField.le_of_lt (lt_of_ofQ_lt h2)) htr)
      (TreeR.le_of_lt h3)
    exact absurd h1 (TreeR.not_lt_of_le h4)
  | inr h3 => exact h3

/-! ## Pointwise approximation of Cauchy sequences -/

/-- **Pointwise approximation of Cauchy sequences**: every real Cauchy sequence *with a modulus*
has rational approximants at the a-priori precision `eps i` at every index `i`.  This is
`SequenceApprox K` restricted to Cauchy sequences, and it implies `CauchyApprox K` (with the
schedule `M = id`). -/
def CauchyPointApprox (K : Type) [TOField K] : Prop :=
  ∀ (f : TreeN → TreeR K) (ν : TreeN → TreeN), RCauchyMod f ν →
    ∃ q : TreeN → K, ∀ i, RClose (f i) (ofQ (q i)) (eps i)

theorem cauchyPointApprox_of_seqApprox (h : SequenceApprox K) : CauchyPointApprox K :=
  fun f _ _ => h f

theorem cauchyApprox_of_cauchyPointApprox (h : CauchyPointApprox K) : CauchyApprox K := by
  intro f ν hc
  obtain ⟨q, hq⟩ := h f ν hc
  exact ⟨q, fun k => k, approxData_of_pointwise hq⟩

/-! ## The encoding of located comparisons into a null sequence -/

/-- `4 · eps n`. -/
def fourEps (n : TreeN) : K := (eps n + eps n) + (eps n + eps n)

theorem fourEps_succ_succ (k : TreeN) : fourEps (K := K) (succ (succ k)) = eps k := by
  unfold fourEps
  rw [eps_succ_add, eps_succ_add]

theorem fourEps_pos (n : TreeN) : 𝟘 < fourEps (K := K) n := by
  have h := eps_pos (K := K) n
  have h2 : 𝟘 < eps (K := K) n + eps n := by
    have := TOField.add_lt_add_of_lt_of_le h (TOField.le_of_lt h)
    rw [zero_add] at this
    exact this
  have := TOField.add_lt_add_of_lt_of_le h2 (TOField.le_of_lt h2)
  rw [zero_add] at this
  exact this

theorem fourEps_le {k n : TreeN} (h : PathLE (succ (succ k)) n) : fourEps (K := K) n ≤ eps k := by
  rw [← fourEps_succ_succ]
  have e := eps_le_eps (K := K) h
  exact TOField.add_le_add (TOField.add_le_add e e) (TOField.add_le_add e e)

theorem sub_pos_of_lt'' {p r : K} (h : p < r) : r + -p ≠ 𝟘 :=
  fun e => TOField.ne_of_lt (sub_pos_of_lt' h) e.symm

/-- The rational scale `4 · eps n / (r - p)`. -/
def encScale (p r : K) (n : TreeN) : K := fourEps n * inv (r + -p)

/-- Its inverse `(r - p) / (4 · eps n)`. -/
def encUnscale (p r : K) (n : TreeN) : K := (r + -p) * inv (fourEps n)

theorem encUnscale_mul {p r : K} (h : p < r) (n : TreeN) :
    encUnscale p r n * encScale p r n = 𝟙 := by
  unfold encUnscale encScale
  have hf : fourEps (K := K) n ≠ 𝟘 := fun e => TOField.ne_of_lt (fourEps_pos n) e.symm
  rw [mul_assoc, ← mul_assoc (inv (fourEps n)), inv_mul_cancel' hf, one_mul,
    mul_inv_cancel' (sub_pos_of_lt'' h)]

theorem encScale_mul_gap {p r : K} (h : p < r) (n : TreeN) :
    encScale p r n * (r + -p) = fourEps n := by
  unfold encScale
  rw [mul_assoc, inv_mul_cancel' (sub_pos_of_lt'' h), mul_one]

theorem encScale_pos {p r : K} (h : p < r) (n : TreeN) : 𝟘 < encScale p r n :=
  TOField.mul_pos (fourEps_pos n) (inv_pos (sub_pos_of_lt' h))

theorem encUnscale_pos {p r : K} (h : p < r) (n : TreeN) : 𝟘 < encUnscale p r n :=
  TOField.mul_pos (sub_pos_of_lt' h) (inv_pos (fourEps_pos n))

section Encoding

variable (x : TreeN → TreeR K) (p r : TreeN → K) (hpr : ∀ n, p n < r n)

/-- **The encoding** `n ↦ 4·eps n · (clamp_{[p n, r n]} (x n) - p n) / (r n - p n)`.
It is built from the sequence `x` by class-level operations only (no representative of any
`x n` is selected), takes values in `[0, 4·eps n]`, and is therefore a null sequence with the
explicit modulus `k ↦ k + 2`, whatever the size of the values `x n`. -/
def encSeq (n : TreeN) : TreeR K :=
  ofQ (encScale (p n) (r n) n) *
    (clampR (TOField.le_of_lt (hpr n)) (x n) + -ofQ (p n))

theorem rmul_cancel_left {s s' : K} (hs : s' * s = 𝟙) (y : TreeR K) :
    ofQ s' * (ofQ s * y) = y := by
  rw [← mul_assoc, ← ofQ_mul, hs, ofQ_one, one_mul]

theorem encSeq_nonneg (n : TreeN) : 𝟘 ≤ encSeq x p r hpr n := by
  have hy : (𝟘 : TreeR K) ≤ clampR (TOField.le_of_lt (hpr n)) (x n) + -ofQ (p n) :=
    (nonneg_iff _).2 (ofQ_le_clampR (TOField.le_of_lt (hpr n)) (x n))
  have h := TreeR.mul_le_mul_of_nonneg_left
    (ofQ_le_ofQ (TOField.le_of_lt (encScale_pos (hpr n) n))) hy
  rw [mul_zero] at h
  exact h

theorem encSeq_le (n : TreeN) : encSeq x p r hpr n ≤ ofQ (fourEps n) := by
  have hy : clampR (TOField.le_of_lt (hpr n)) (x n) + -ofQ (p n) ≤ ofQ (r n + -p n) := by
    have h := TreeR.add_le_add_right (-ofQ (p n)) (clampR_le_ofQ (TOField.le_of_lt (hpr n)) (x n))
    rw [← ofQ_neg, ← ofQ_add] at h
    rw [← ofQ_neg]
    exact h
  have h := TreeR.mul_le_mul_of_nonneg_left
    (ofQ_le_ofQ (TOField.le_of_lt (encScale_pos (hpr n) n))) hy
  rw [← ofQ_mul, encScale_mul_gap (hpr n)] at h
  exact h

/-- **The encoding is a Cauchy (indeed null) sequence with modulus `k ↦ k + 2`**, with no
boundedness assumption on `x`. -/
theorem encSeq_cauchy : RCauchyMod (encSeq x p r hpr) (fun k => succ (succ k)) := by
  intro k i j hi _
  have h1 := TreeR.le_trans (encSeq_le x p r hpr i) (ofQ_le_ofQ (fourEps_le hi))
  have h2 := TreeR.add_le_add_right (ofQ (eps k)) (encSeq_nonneg x p r hpr j)
  rw [zero_add] at h2
  exact TreeR.le_trans h1 h2

/-- **Decoding, first case**: an approximant at least `2·eps n` certifies `p n < x n`. -/
theorem decode_true {n : TreeN} {g : K} (hg : RClose (encSeq x p r hpr n) (ofQ g) (eps n))
    (hb : eps n + eps n ≤ g) : ofQ (p n) < x n := by
  have hpr' := TOField.le_of_lt (hpr n)
  have h1 : ofQ (g + -eps n) ≤ encSeq x p r hpr n := by
    have h := TreeR.add_le_add_right (-ofQ (eps n)) hg.2
    rw [add_sub_cancel_right, ← ofQ_neg, ← ofQ_add] at h
    exact h
  have h2 : 𝟘 < g + -eps n := by
    have h := TOField.add_le_add_right (-eps n) hb
    rw [add_sub_cancel_right] at h
    exact TOField.lt_of_lt_of_le (eps_pos n) h
  have h3 : (𝟘 : TreeR K) < encSeq x p r hpr n := TreeR.lt_of_lt_of_le (ofQ_lt_ofQ h2) h1
  have h4 := TreeR.mul_lt_mul_of_pos_left (ofQ_lt_ofQ (encUnscale_pos (hpr n) n)) h3
  unfold encSeq at h4
  rw [rmul_cancel_left (encUnscale_mul (hpr n) n), ← ofQ_zero, ← ofQ_mul, mul_zero, ofQ_zero] at h4
  have h5 : ofQ (p n) < clampR hpr' (x n) := (pos_iff _).1 h4
  exact lt_of_lt_clampR hpr' (TOField.le_refl _) h5

/-- **Decoding, second case**: an approximant below `2·eps n` certifies `x n < r n`. -/
theorem decode_false {n : TreeN} {g : K} (hg : RClose (encSeq x p r hpr n) (ofQ g) (eps n))
    (hb : g < eps n + eps n) : x n < ofQ (r n) := by
  have hpr' := TOField.le_of_lt (hpr n)
  have h1 : g + eps n < fourEps n := by
    unfold fourEps
    have h := TOField.add_lt_add_of_lt_of_le hb (TOField.le_refl (eps (K := K) n))
    exact TOField.lt_of_lt_of_le h (TOField.add_le_add_left _
      (le_add_of_nonneg_right (eps_nonneg n)))
  have h3 : encSeq x p r hpr n < ofQ (encScale (p n) (r n) n) * ofQ (r n + -p n) := by
    rw [← ofQ_mul, encScale_mul_gap (hpr n)]
    have h := hg.1
    rw [← ofQ_add] at h
    exact TreeR.lt_of_le_of_lt h (ofQ_lt_ofQ h1)
  have h4 := TreeR.mul_lt_mul_of_pos_left (ofQ_lt_ofQ (encUnscale_pos (hpr n) n)) h3
  unfold encSeq at h4
  rw [rmul_cancel_left (encUnscale_mul (hpr n) n), rmul_cancel_left (encUnscale_mul (hpr n) n),
    ofQ_add, ofQ_neg] at h4
  have h5 := TreeR.add_lt_add_right (ofQ (p n)) h4
  rw [add_assoc, neg_add_cancel, add_zero, add_assoc, neg_add_cancel, add_zero] at h5
  exact lt_of_clampR_lt hpr' (TOField.le_refl _) h5

end Encoding

/-- **Main reduction (arbitrary sequences → Cauchy sequences).**  Pointwise approximation of
Cauchy sequences with a modulus already yields located choice for *arbitrary* (possibly
unbounded) sequences of reals.  The proof applies the hypothesis once, to the null sequence
`encSeq`, and decodes every bit by one rational comparison. -/
theorem locatedChoice_of_cauchyPointApprox (h : CauchyPointApprox K) : LocatedChoice K := by
  intro x p r hpr
  obtain ⟨q, hq⟩ := h (encSeq x p r hpr) _ (encSeq_cauchy x p r hpr)
  refine ⟨fun n => decide (eps n + eps n ≤ q n), fun n => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · exact decode_true x p r hpr (hq n) (of_decide_eq_true hb)
  · have hlt : q n < eps n + eps n := fun hle => by
      have hb' : decide (eps n + eps n ≤ q n) = false := hb
      rw [decide_eq_true hle] at hb'
      cases hb'
    exact decode_false x p r hpr (hq n) hlt

/-- **Exact strength**: `CauchyPointApprox K ↔ LocatedChoice K` (both directions). -/
theorem cauchyPointApprox_iff_locatedChoice :
    (CauchyPointApprox K → LocatedChoice K) ∧ (LocatedChoice K → CauchyPointApprox K) :=
  ⟨locatedChoice_of_cauchyPointApprox,
    fun h => cauchyPointApprox_of_seqApprox (seqApprox_of_locatedChoice h)⟩

/-- `CauchyPointApprox` is `CauchyApprox` with the approximation schedule fixed in advance to be
the identity: the two principles differ **only** in who chooses the schedule `M`. -/
theorem cauchyPointApprox_iff_idSchedule :
    (CauchyPointApprox K →
      ∀ (f : TreeN → TreeR K) (ν : TreeN → TreeN), RCauchyMod f ν →
        ∃ q : TreeN → K, ApproxData f q (fun k => k)) ∧
    ((∀ (f : TreeN → TreeR K) (ν : TreeN → TreeN), RCauchyMod f ν →
        ∃ q : TreeN → K, ApproxData f q (fun k => k)) → CauchyPointApprox K) := by
  refine ⟨fun h f ν hc => ?_, fun h f ν hc => ?_⟩
  · obtain ⟨q, hq⟩ := h f ν hc
    exact ⟨q, approxData_of_pointwise hq⟩
  · obtain ⟨q, hq⟩ := h f ν hc
    exact ⟨q, fun i => hq i i (TreeN.le_refl i)⟩

/-! ## Why `CauchyApprox` does not decode the encoding -/

/-- **Approximation data see only the limit.**  Two Cauchy sequences (with moduli) having the
same limit share every approximation function `q`, with an explicitly shifted schedule. -/
theorem approxData_of_same_limit {f g : TreeN → TreeR K} {ν μ : TreeN → TreeN}
    (hf : RCauchyMod f ν) (hg : RCauchyMod g μ) {L : TreeR K} (hfL : ConvergesTo f L)
    (hgL : ConvergesTo g L) {q : TreeN → K} {M : TreeN → TreeN} (hq : ApproxData f q M) :
    ApproxData g q (fun k => maxN (M (succ (succ k)))
      (maxN (ν (succ (succ k))) (μ (succ (succ k))))) := by
  intro k i hi
  have h1 := close_of_cauchy_of_converges hg hgL (k := succ (succ k))
    (TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_right hi))
  have h2 := rclose_symm (close_of_cauchy_of_converges hf hfL (k := succ (succ k))
    (TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_right hi)))
  have h3 := hq (succ (succ k)) i (TreeN.le_of_maxN_le_left hi)
  exact rclose_mono (rclose_trans (rclose_trans h1 h2) h3) (three_eps_le k)

/-- **The encoding defeats `CauchyApprox`**: unconditionally, the constant approximation `0`
with schedule `k ↦ k + 2` is approximation data for `encSeq`, whatever `x`, `p`, `r` are.  So
the data supplied by `CauchyApprox` (equivalently by unrestricted completeness) for this Cauchy
sequence can carry no information about the bits; what the decoding needs is the precision
`eps n` *at the index `n` itself* (`CauchyPointApprox`). -/
theorem approxData_encSeq_trivial (x : TreeN → TreeR K) (p r : TreeN → K)
    (hpr : ∀ n, p n < r n) :
    ApproxData (encSeq x p r hpr) (fun _ => 𝟘) (fun k => succ (succ k)) := by
  intro k i hi
  refine ⟨?_, ?_⟩
  · have h := TreeR.le_trans (encSeq_le x p r hpr i) (ofQ_le_ofQ (fourEps_le hi))
    rw [ofQ_zero, zero_add]
    exact h
  · have h := TreeR.add_le_add_right (ofQ (eps k)) (encSeq_nonneg x p r hpr i)
    rw [zero_add] at h
    exact TreeR.le_trans (ofQ_le_ofQ (eps_nonneg k)) h

/-! ## Forced decisions need no choice -/

/-- The motive used for quotient recursion into a uniquely determined bit. -/
def UniqueBitMotive (P : TreeR K → Bool → Prop) (y : TreeR K) : Type :=
  (∀ b b' : Bool, P y b → P y b' → b = b') → {b : Bool // P y b}

instance uniqueBitMotive_subsingleton (P : TreeR K → Bool → Prop) (y : TreeR K) :
    Subsingleton (UniqueBitMotive P y) :=
  ⟨fun g1 g2 => funext fun hu => Subtype.ext (hu _ _ (g1 hu).2 (g2 hu).2)⟩

/-- **Unique choice into `Bool` through the quotient**: a bit that is computable from every
representative and *uniquely determined by the class* is a function of the class.  Defined by
`Quot.recOnSubsingleton`; no representative is selected. -/
def uniqueBit (P : TreeR K → Bool → Prop) (d : CSeq K → Bool) (hd : ∀ c, P (mkR c) (d c))
    (y : TreeR K) : UniqueBitMotive P y :=
  @Quot.recOnSubsingleton _ _ (fun y => UniqueBitMotive P y)
    (fun c => uniqueBitMotive_subsingleton P (mkR c)) y (fun c _ => ⟨d c, hd c⟩)

/-- **Sequence form**: uniquely determined, representative-computable bits assemble into one
bit function, without any choice principle. -/
theorem boolChoice_of_unique (x : TreeN → TreeR K) (P : TreeN → TreeR K → Bool → Prop)
    (d : TreeN → CSeq K → Bool) (hd : ∀ n c, P n (mkR c) (d n c))
    (hu : ∀ n b b', P n (x n) b → P n (x n) b' → b = b') :
    ∃ β : TreeN → Bool, ∀ n, P n (x n) (β n) :=
  ⟨fun n => (uniqueBit (P n) (d n) (hd n) (x n) (hu n)).1,
    fun n => (uniqueBit (P n) (d n) (hd n) (x n) (hu n)).2⟩

/-- **Located choice holds unconditionally on separated instances**: if every `x n` lies
strictly outside `[p n, r n]`, then only one bit is admissible at each `n`, and the whole bit
function exists without any hypothesis.  Consequently all selection content of `LocatedChoice`
sits at indices where `x n` may lie in the overlap region `(p n, r n)`, where both bits are
admissible. -/
theorem locatedChoice_of_separated (x : TreeN → TreeR K) (p r : TreeN → K)
    (hpr : ∀ n, p n < r n) (hsep : ∀ n, x n < ofQ (p n) ∨ ofQ (r n) < x n) :
    ∃ b : TreeN → Bool, ∀ n, (b n = true → ofQ (p n) < x n) ∧ (b n = false → x n < ofQ (r n)) := by
  refine boolChoice_of_unique x
    (fun n y b => (b = true → ofQ (p n) < y) ∧ (b = false → y < ofQ (r n)))
    (fun n c => decideBit (p n) (r n) (approxAt c (succ (gapIndex (p n) (r n)))))
    (fun n c => decideBit_spec (hpr n) (approxAt_close c _)) ?_
  intro n b b' hb hb'
  cases b with
  | false =>
    cases b' with
    | false => rfl
    | true =>
      have h1 := hb.2 rfl
      have h2 := hb'.1 rfl
      cases hsep n with
      | inl h => exact absurd (TreeR.lt_trans h2 h) (TreeR.lt_irrefl _)
      | inr h => exact absurd (TreeR.lt_trans h1 h) (TreeR.lt_irrefl _)
  | true =>
    cases b' with
    | true => rfl
    | false =>
      have h1 := hb.1 rfl
      have h2 := hb'.2 rfl
      cases hsep n with
      | inl h => exact absurd (TreeR.lt_trans h1 h) (TreeR.lt_irrefl _)
      | inr h => exact absurd (TreeR.lt_trans h2 h) (TreeR.lt_irrefl _)

/-! ## The scalar carrier `TreeRStar = TreeR QStar` -/

theorem scalar_locatedChoice_of_cauchyPointApprox (h : CauchyPointApprox QStar) :
    LocatedChoice QStar :=
  locatedChoice_of_cauchyPointApprox h

theorem scalar_cauchyPointApprox_iff_locatedChoice :
    (CauchyPointApprox QStar → LocatedChoice QStar) ∧
      (LocatedChoice QStar → CauchyPointApprox QStar) :=
  cauchyPointApprox_iff_locatedChoice

/-- For `QStar`, the four principles in one statement: `CauchyPointApprox ↔ LocatedChoice`
(new), and `CauchyPointApprox → CauchyApprox → UnrestrictedCompleteness`. -/
theorem scalar_strength_chain :
    (CauchyPointApprox QStar → LocatedChoice QStar) ∧
    (LocatedChoice QStar → CauchyPointApprox QStar) ∧
    (CauchyPointApprox QStar → CauchyApprox QStar) ∧
    (CauchyApprox QStar → UnrestrictedCompleteness QStar) :=
  ⟨locatedChoice_of_cauchyPointApprox,
    fun h => cauchyPointApprox_of_seqApprox (seqApprox_of_locatedChoice h),
    cauchyApprox_of_cauchyPointApprox, complete_of_cauchyApprox⟩

/-- **Exact reformulation of the open problem**: the implication
`UnrestrictedCompleteness QStar → LocatedChoice QStar` holds iff
`CauchyApprox QStar → CauchyPointApprox QStar` holds (both directions proved).  Neither side is
proved here. -/
theorem open_implication_iff :
    ((UnrestrictedCompleteness QStar → LocatedChoice QStar) →
      (CauchyApprox QStar → CauchyPointApprox QStar)) ∧
    ((CauchyApprox QStar → CauchyPointApprox QStar) →
      (UnrestrictedCompleteness QStar → LocatedChoice QStar)) :=
  ⟨fun h hc => cauchyPointApprox_of_seqApprox
      (seqApprox_of_locatedChoice (h (complete_of_cauchyApprox hc))),
    fun h hu => locatedChoice_of_cauchyPointApprox (h (cauchyApprox_of_complete hu))⟩

/-! ## Checks -/

/-- Separated instance at `QStar`: `x n = 0`, `p n = eps (n+1)`, `r n = eps n`.  The bit is
forced, and the assembled bit function is identically `false`. -/
theorem test_separated_forced :
    ∃ b : TreeN → Bool, ∀ n, b n = false := by
  obtain ⟨b, hb⟩ := locatedChoice_of_separated (K := QStar) (fun _ => ofQ 𝟘)
    (fun n => eps (succ n)) (fun n => eps n) (fun n => eps_succ_lt n)
    (fun n => Or.inl (ofQ_lt_ofQ (eps_pos _)))
  refine ⟨b, fun n => ?_⟩
  cases h : b n with
  | false => rfl
  | true =>
    have h1 := (hb n).1 h
    exact absurd (TreeR.lt_trans h1 (ofQ_lt_ofQ (eps_pos (succ n)))) (TreeR.lt_irrefl _)

/-- The encoding at `QStar` of the unbounded sequence `x n = natR n` is Cauchy with modulus
`k ↦ k + 2`, and its `CauchyApprox` data are trivial. -/
theorem test_encSeq_unbounded :
    RCauchyMod (encSeq (K := QStar) (fun n => natR n) (fun n => eps (succ n)) (fun n => eps n)
      (fun n => eps_succ_lt n)) (fun k => succ (succ k)) ∧
    ApproxData (encSeq (K := QStar) (fun n => natR n) (fun n => eps (succ n)) (fun n => eps n)
      (fun n => eps_succ_lt n)) (fun _ => 𝟘) (fun k => succ (succ k)) :=
  ⟨encSeq_cauchy _ _ _ _, approxData_encSeq_trivial _ _ _ _⟩

end Scalar

end LocalStar

end
