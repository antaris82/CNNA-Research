module

public import TreeAnalysis.ApproxClosure
public import LocalStar.ScalarSearch

@[expose] public section

/-!
# Task 08 — §B. Located binary choice, uniform dyadic approximation, and scalar completeness

**Status.** `TreeR.UnrestrictedCompleteness QStar` is **not** proved here (it remains OPEN).  This
module identifies the exact selection content of the Foundation's scalar obstruction and proves
it is a principle about **countably many binary decisions**, not about selecting representatives
or Cauchy moduli.

* `located_pointwise` (proved, no hypothesis): for one real `x` and rationals `p < r`,
  *some* bit `c` satisfies `c = true → p < x` and `c = false → x < r` (cotransitivity of the
  Foundation's real order).
* `LocatedChoice K`: the **sequence** version — for every `x : TreeN → TreeR K` and rational
  thresholds `p n < r n` there is **one** bit function `b : TreeN → Bool` deciding all of these
  located comparisons at once.  This is exactly the `∀ n ∃ c` ⟶ `∃ b ∀ n` step applied to
  `located_pointwise`; it is a hypothesis only, never asserted.
* `BinaryChoice`: countable choice for binary disjunctions (`∀ n, P n ∨ Q n` gives a bit
  function).  `binaryChoice_of_choiceNN : ChoiceNN → BinaryChoice` and
  `locatedChoice_of_binaryChoice : BinaryChoice → LocatedChoice K`.

**Uniform approximation mechanism** (`seqApprox_of_locatedChoice`).  From two bit functions
`b₁, b₂` the approximant of `f i` is computed by a *deterministic finite search*
(`ScalarSearch.searchFirst`, termination proved from the `Prop`-level dyadic witness
`TreeR.exists_dyad_close`) over the explicit enumeration `pairDec` of dyadic candidates
`dyad (i+3) a c`; the quantitative bound is `RClose (f i) (ofQ (q i)) (eps i)`.

**Exact strength** (`locatedChoice_tfae`).  For every rational base `K`:
`LocatedChoice K ↔ TreeR.SequenceApprox K ↔ TreeR.SequenceLifting K`
(three implications, all proved; `seqLifting_of_seqApprox` is new: pointwise approximants at the
single precision `eps i` already give representatives, via the pairing decoder and the search).
Consequently `BinaryChoice` (weaker-looking than `ChoiceNN`: only `Bool` values) suffices for
unrestricted scalar completeness (`complete_of_binaryChoice`).

Not proved (OPEN): the unconditional statement; the converse `UnrestrictedCompleteness K →
LocatedChoice K`; any independence statement.
-/

open CSR CRing TField TOField TreeR
open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace Scalar

variable {K : Type} [TOField K]

/-! ## The principles -/

/-- Countable choice for binary disjunctions (a hypothesis only). -/
def BinaryChoice : Prop :=
  ∀ P Q : TreeN → Prop, (∀ n, P n ∨ Q n) →
    ∃ b : TreeN → Bool, ∀ n, (b n = true → P n) ∧ (b n = false → Q n)

/-- **Located choice**: one bit function deciding a whole sequence of located comparisons
`ofQ (p n) < x n ∨ x n < ofQ (r n)` (a hypothesis only). -/
def LocatedChoice (K : Type) [TOField K] : Prop :=
  ∀ (x : TreeN → TreeR K) (p r : TreeN → K), (∀ n, p n < r n) →
    ∃ b : TreeN → Bool, ∀ n, (b n = true → ofQ (p n) < x n) ∧ (b n = false → x n < ofQ (r n))

/-- **Pointwise located decision** (proved, no hypothesis): for a single real the bit exists. -/
theorem located_pointwise (x : TreeR K) {p r : K} (h : p < r) :
    ∃ c : Bool, (c = true → ofQ p < x) ∧ (c = false → x < ofQ r) := by
  cases lt_cotrans x (ofQ_lt_ofQ h) with
  | inl h1 => exact ⟨true, (fun _ => h1), (by intro e; cases e)⟩
  | inr h2 => exact ⟨false, (by intro e; cases e), (fun _ => h2)⟩

/-- Every finite stage of `LocatedChoice` holds (each instance is `located_pointwise`). -/
theorem located_each (x : TreeN → TreeR K) (p r : TreeN → K) (h : ∀ n, p n < r n) (n : TreeN) :
    ∃ c : Bool, (c = true → ofQ (p n) < x n) ∧ (c = false → x n < ofQ (r n)) :=
  located_pointwise (x n) (h n)

/-- Zero test on path counts. -/
def isZeroB : TreeN → Bool
  | [] => true
  | _ :: _ => false

theorem binaryChoice_of_choiceNN (hc : ChoiceNN) : BinaryChoice := by
  intro P Q h
  obtain ⟨g, hg⟩ := hc (fun n N => (N = TreeN.zero ∧ P n) ∨ (N ≠ TreeN.zero ∧ Q n)) (fun n => by
    cases h n with
    | inl hp => exact ⟨TreeN.zero, Or.inl ⟨rfl, hp⟩⟩
    | inr hq => exact ⟨TreeN.one, Or.inr ⟨TreeN.succ_ne_zero _, hq⟩⟩)
  refine ⟨fun n => isZeroB (g n), fun n => ?_⟩
  cases hg n with
  | inl h0 =>
    obtain ⟨e, hp⟩ := h0
    refine ⟨fun _ => hp, fun hb => ?_⟩
    have hb' : isZeroB (g n) = false := hb
    rw [e] at hb'
    cases hb'
  | inr h1 =>
    obtain ⟨hne, hq⟩ := h1
    refine ⟨fun hb => ?_, fun _ => hq⟩
    have hb' : isZeroB (g n) = true := hb
    revert hb' hne
    cases g n with
    | nil => intro hne _; exact absurd rfl hne
    | cons _ _ => intro _ hb'; cases hb'

theorem locatedChoice_of_binaryChoice (h : BinaryChoice) : LocatedChoice K :=
  fun x _ _ hpr => h _ _ (fun n => lt_cotrans (x n) (ofQ_lt_ofQ (hpr n)))

/-! ## Real estimates in difference form -/

theorem rclose_sub_bounds {x y : TreeR K} {e : K} (h : RClose x y e) :
    x + -y ≤ ofQ e ∧ -(x + -y) ≤ ofQ e := by
  obtain ⟨a, c⟩ := (rclose_zero_iff _ _).1 ((rclose_sub_iff _ _ _).1 h)
  refine ⟨a, ?_⟩
  show RNonneg (ofQ e + - -(x + -y))
  rw [neg_neg, add_comm]
  exact c

theorem rclose_of_sub_bounds {x y : TreeR K} {e : K} (h1 : x + -y ≤ ofQ e)
    (h2 : -(x + -y) ≤ ofQ e) : RClose x y e := by
  refine (rclose_sub_iff _ _ _).2 ((rclose_zero_iff _ _).2 ⟨h1, ?_⟩)
  have h : RNonneg (ofQ e + - -(x + -y)) := h2
  rw [neg_neg, add_comm] at h
  exact h

/-- Reals that are `eps j`-close for every `j` are equal. -/
theorem eq_of_rclose_all {x y : TreeR K} (h : ∀ j, RClose x y (eps j)) : x = y :=
  TreeR.le_antisymm (le_of_forall_le_add_eps fun j => (h j).1)
    (le_of_forall_le_add_eps fun j => (h j).2)

/-! ## The uniform approximation mechanism -/

section Mechanism

variable (f : TreeN → TreeR K)

/-- The dyadic candidate with code `m`: index `i = (pairDec m).1`, numerators decoded from
`(pairDec m).2`. -/
def apxDyad (m : TreeN) : K :=
  dyad (succ (succ (succ (pairDec m).1))) (pairDec (pairDec m).2).1 (pairDec (pairDec m).2).2

/-- The error of the candidate `m` against the real it is meant to approximate. -/
def apxErr (m : TreeN) : TreeR K := f (pairDec m).1 + -ofQ (apxDyad m)

/-- The lower threshold `eps (i+1)` of code `m`. -/
def apxLo (m : TreeN) : K := eps (succ (pairDec m).1)

/-- The upper threshold `eps i` of code `m`. -/
def apxHi (m : TreeN) : K := eps (pairDec m).1

theorem apxLo_lt_hi (m : TreeN) : apxLo (K := K) m < apxHi m := eps_succ_lt _

/-- The Boolean acceptance test for code `m` at index `i`: both bits report "close". -/
def goodB (b1 b2 : TreeN → Bool) (i m : TreeN) : Bool :=
  match b1 m with
  | true => false
  | false =>
    match b2 m with
    | true => false
    | false => fstIs i m

theorem goodB_spec {b1 b2 : TreeN → Bool} {i m : TreeN} (h : goodB b1 b2 i m = true) :
    b1 m = false ∧ b2 m = false ∧ (pairDec m).1 = i := by
  unfold goodB at h
  revert h
  cases b1 m <;> cases b2 m <;> intro h
  · exact ⟨rfl, rfl, fstIs_spec h⟩
  · cases h
  · cases h
  · cases h

theorem goodB_of {b1 b2 : TreeN → Bool} {i m : TreeN} (h1 : b1 m = false) (h2 : b2 m = false)
    (h3 : (pairDec m).1 = i) : goodB b1 b2 i m = true := by
  unfold goodB
  rw [h1, h2]
  exact fstIs_of_eq h3

/-- **Termination certificate**: for bit functions satisfying the located specification, every
index has an accepted code (from the `Prop`-level dyadic witness `exists_dyad_close`). -/
theorem exists_good {b1 b2 : TreeN → Bool}
    (hb1 : ∀ m, (b1 m = true → ofQ (apxLo m) < apxErr f m) ∧
      (b1 m = false → apxErr f m < ofQ (apxHi m)))
    (hb2 : ∀ m, (b2 m = true → ofQ (apxLo m) < -apxErr f m) ∧
      (b2 m = false → -apxErr f m < ofQ (apxHi m)))
    (i : TreeN) : ∃ m, goodB b1 b2 i m = true := by
  obtain ⟨a, c, hac⟩ := exists_dyad_close (f i) (succ (succ i))
  obtain ⟨r0, hr0⟩ := pairDec_surj a c
  obtain ⟨m, hm⟩ := pairDec_surj i r0
  have hi : (pairDec m).1 = i := by rw [hm]
  have hd : apxDyad (K := K) m = dyad (succ (succ (succ i))) a c := by
    unfold apxDyad
    rw [hm]
    show dyad _ (pairDec r0).1 (pairDec r0).2 = _
    rw [hr0]
  have he : apxErr f m = f i + -ofQ (dyad (succ (succ (succ i))) a c) := by
    unfold apxErr
    rw [hd, hi]
  have hlo : apxLo (K := K) m = eps (succ i) := by unfold apxLo; rw [hi]
  obtain ⟨u1, u2⟩ := rclose_sub_bounds hac
  have w : ofQ (eps (K := K) (succ (succ i))) ≤ ofQ (eps (succ i)) := ofQ_le_ofQ (eps_succ_le _)
  refine ⟨m, goodB_of ?_ ?_ hi⟩
  · cases hb : b1 m with
    | false => rfl
    | true =>
      have h := (hb1 m).1 hb
      rw [he, hlo] at h
      exact absurd h (TreeR.not_lt_of_le (TreeR.le_trans u1 w))
  · cases hb : b2 m with
    | false => rfl
    | true =>
      have h := (hb2 m).1 hb
      rw [he, hlo] at h
      exact absurd h (TreeR.not_lt_of_le (TreeR.le_trans u2 w))

/-- **The explicit approximant** computed from two bit functions by the terminating search. -/
def approxOfBits {b1 b2 : TreeN → Bool} (ex : ∀ i, ∃ m, goodB b1 b2 i m = true) (i : TreeN) : K :=
  apxDyad (searchFirst (goodB b1 b2 i) (ex i))

/-- **Quantitative bound of the mechanism**: `|f i − q i| ≤ eps i` for every index. -/
theorem approxOfBits_close {b1 b2 : TreeN → Bool}
    (hb1 : ∀ m, (b1 m = true → ofQ (apxLo m) < apxErr f m) ∧
      (b1 m = false → apxErr f m < ofQ (apxHi m)))
    (hb2 : ∀ m, (b2 m = true → ofQ (apxLo m) < -apxErr f m) ∧
      (b2 m = false → -apxErr f m < ofQ (apxHi m)))
    (ex : ∀ i, ∃ m, goodB b1 b2 i m = true) (i : TreeN) :
    RClose (f i) (ofQ (approxOfBits ex i)) (eps i) := by
  obtain ⟨h1, h2, hi⟩ := goodB_spec (searchFirst_spec (goodB b1 b2 i) (ex i))
  have u1 := (hb1 _).2 h1
  have u2 := (hb2 _).2 h2
  have he : apxErr f (searchFirst (goodB b1 b2 i) (ex i)) =
      f i + -ofQ (approxOfBits ex i) := by
    unfold apxErr approxOfBits
    rw [hi]
  have hhi : apxHi (K := K) (searchFirst (goodB b1 b2 i) (ex i)) = eps i := by
    unfold apxHi
    rw [hi]
  rw [he, hhi] at u1 u2
  exact rclose_of_sub_bounds (TreeR.le_of_lt u1) (TreeR.le_of_lt u2)

end Mechanism

/-- **Main mechanism theorem: located choice gives pointwise dyadic approximants.** -/
theorem seqApprox_of_locatedChoice (h : LocatedChoice K) : SequenceApprox K := by
  intro f
  obtain ⟨b1, hb1⟩ := h (apxErr f) apxLo apxHi apxLo_lt_hi
  obtain ⟨b2, hb2⟩ := h (fun m => -apxErr f m) apxLo apxHi apxLo_lt_hi
  have ex := exists_good f hb1 hb2
  exact ⟨approxOfBits ex, approxOfBits_close f hb1 hb2 ex⟩

/-! ## Pointwise approximants give representatives -/

section Lifting

variable (f : TreeN → TreeR K) (q : TreeN → K)

theorem exists_code_above (i k : TreeN) : ∃ d, fstIs i (d + k) = true := by
  obtain ⟨m, hm⟩ := pairDec_surj i k
  have hk : PathLE k m := by
    have := pairDec_snd_le m
    rw [hm] at this
    exact this
  obtain ⟨d, hd⟩ := TreeN.exists_of_le hk
  refine ⟨d, ?_⟩
  rw [TreeN.add_comm, ← hd]
  exact fstIs_of_eq (by rw [hm])

/-- The code used for precision `k` of the `i`-th real (explicit search above `k`). -/
def liftCode (i k : TreeN) : TreeN := searchAbove (fstIs i) k (exists_code_above i k)

/-- The representative sequence of the `i`-th real. -/
def liftSeq (i k : TreeN) : K := q (liftCode i k)

variable {f q}

theorem liftSeq_close (hq : ∀ m, RClose (f (pairDec m).1) (ofQ (q m)) (eps m)) (i k : TreeN) :
    RClose (f i) (ofQ (liftSeq q i k)) (eps k) := by
  obtain ⟨h1, h2⟩ := searchAbove_spec (fstIs i) k (exists_code_above i k)
  have hc := hq (liftCode i k)
  have e : (pairDec (liftCode i k)).1 = i := fstIs_spec h1
  rw [e] at hc
  exact rclose_mono hc (eps_le_eps h2)

theorem liftSeq_regular (hq : ∀ m, RClose (f (pairDec m).1) (ofQ (q m)) (eps m)) (i : TreeN) :
    IsRegular (liftSeq q i) := fun m n =>
  abs_le_of_rclose_ofQ (rclose_trans (rclose_symm (liftSeq_close hq i m)) (liftSeq_close hq i n))

theorem liftSeq_class (hq : ∀ m, RClose (f (pairDec m).1) (ofQ (q m)) (eps m)) (i : TreeN) :
    mkR (CSeq.ofRegular (liftSeq q i) (liftSeq_regular hq i)) = f i := by
  refine eq_of_rclose_all fun j => ?_
  have a := regular_close (liftSeq_regular hq i) (succ j)
  have c := liftSeq_close hq i (succ j)
  have t := rclose_trans (rclose_symm a) (rclose_symm c)
  rw [eps_succ_add] at t
  exact t

end Lifting

/-- **New**: pointwise approximants at the single precision `eps i` give representatives of
every sequence of reals. -/
theorem seqLifting_of_seqApprox (h : SequenceApprox K) : SequenceLifting K := by
  intro f
  obtain ⟨q, hq⟩ := h (fun m => f (pairDec m).1)
  exact ⟨fun i => CSeq.ofRegular (liftSeq q i) (liftSeq_regular hq i), liftSeq_class hq⟩

/-! ## Representatives decide located comparisons -/

section Decide

theorem sub_pos_of_lt' {p r : K} (h : p < r) : 𝟘 < r + -p := by
  have h1 := TOField.add_lt_add_right (-p) h
  rw [add_neg_cancel] at h1
  exact h1

/-- Precision index for the gap `r - p`. -/
def gapIndex (p r : K) : TreeN := succ (epsIndex (r + -p))

theorem gap_bound {p r : K} (h : p < r) : eps (K := K) (gapIndex p r) + eps (gapIndex p r) < r + -p := by
  unfold gapIndex
  rw [eps_succ_add]
  exact eps_epsIndex_lt (sub_pos_of_lt' h)

/-- The bit decided from a rational approximant `a` (error `eps (gapIndex p r + 1)`). -/
def decideBit (p r a : K) : Bool := decide (p + eps (gapIndex p r) ≤ a)

theorem decideBit_spec {x : TreeR K} {p r a : K} (hpr : p < r)
    (ha : RClose x (ofQ a) (eps (succ (gapIndex p r)))) :
    (decideBit p r a = true → ofQ p < x) ∧ (decideBit p r a = false → x < ofQ r) := by
  have hee : eps (K := K) (succ (gapIndex p r)) < eps (gapIndex p r) := eps_succ_lt _
  constructor
  · intro hb
    have hle : p + eps (gapIndex p r) ≤ a := of_decide_eq_true hb
    have h1 : p + eps (succ (gapIndex p r)) < a :=
      TOField.lt_of_lt_of_le (TOField.add_lt_add_left p hee) hle
    have h2 := TOField.add_lt_add_right (-eps (succ (gapIndex p r))) h1
    rw [CRing.add_sub_cancel_right] at h2
    have h3 : ofQ (a + -eps (K := K) (succ (gapIndex p r))) ≤ x := by
      have := TreeR.add_le_add_right (-ofQ (eps (succ (gapIndex p r)))) ha.2
      rw [CRing.add_sub_cancel_right, ← ofQ_neg, ← ofQ_add] at this
      exact this
    exact TreeR.lt_of_lt_of_le (ofQ_lt_ofQ h2) h3
  · intro hb
    have hlt : a < p + eps (gapIndex p r) := fun hle => by
      unfold decideBit at hb
      rw [decide_eq_true hle] at hb
      cases hb
    have h1 : a + eps (succ (gapIndex p r)) < p + eps (gapIndex p r) + eps (gapIndex p r) :=
      TOField.add_lt_add_of_lt_of_le hlt (TOField.le_of_lt hee)
    have h2 : p + eps (gapIndex p r) + eps (gapIndex p r) < r := by
      have := TOField.add_lt_add_left p (gap_bound hpr)
      rw [← add_assoc] at this
      have e : p + (r + -p) = r := by rw [add_comm r, ← add_assoc, add_neg_cancel, zero_add]
      rw [e] at this
      exact this
    have h3 : x ≤ ofQ (a + eps (succ (gapIndex p r))) := by
      rw [ofQ_add]
      exact ha.1
    exact TreeR.lt_of_le_of_lt h3 (ofQ_lt_ofQ (TOField.lt_trans h1 h2))

end Decide

/-- Representatives of a sequence of reals decide every sequence of located comparisons. -/
theorem locatedChoice_of_seqLifting (h : SequenceLifting K) : LocatedChoice K := by
  intro x p r hpr
  obtain ⟨g, hg⟩ := h x
  refine ⟨fun n => decideBit (p n) (r n) (approxAt (g n) (succ (gapIndex (p n) (r n)))),
    fun n => decideBit_spec (hpr n) ?_⟩
  have := approxAt_close (g n) (succ (gapIndex (p n) (r n)))
  rw [hg n] at this
  exact this

/-! ## Exact strength and consequences -/

theorem seqApprox_of_seqLifting' (h : SequenceLifting K) : SequenceApprox K :=
  seqApprox_of_lifting h

/-- **The three sequence-level principles coincide**:
`LocatedChoice K → SequenceApprox K → SequenceLifting K → LocatedChoice K`. -/
theorem locatedChoice_tfae :
    (LocatedChoice K → SequenceApprox K) ∧ (SequenceApprox K → SequenceLifting K) ∧
      (SequenceLifting K → LocatedChoice K) :=
  ⟨seqApprox_of_locatedChoice, seqLifting_of_seqApprox, locatedChoice_of_seqLifting⟩

theorem locatedChoice_iff_seqApprox :
    (LocatedChoice K → SequenceApprox K) ∧ (SequenceApprox K → LocatedChoice K) :=
  ⟨seqApprox_of_locatedChoice, fun h => locatedChoice_of_seqLifting (seqLifting_of_seqApprox h)⟩

theorem locatedChoice_iff_seqLifting :
    (LocatedChoice K → SequenceLifting K) ∧ (SequenceLifting K → LocatedChoice K) :=
  ⟨fun h => seqLifting_of_seqApprox (seqApprox_of_locatedChoice h), locatedChoice_of_seqLifting⟩

/-- Located choice gives the Foundation's `CauchyApprox`. -/
theorem cauchyApprox_of_locatedChoice (h : LocatedChoice K) : CauchyApprox K :=
  cauchyApprox_of_seqApprox (seqApprox_of_locatedChoice h)

theorem complete_of_locatedChoice (h : LocatedChoice K) : UnrestrictedCompleteness K :=
  complete_of_cauchyApprox (cauchyApprox_of_locatedChoice h)

/-- **Binary countable choice suffices for unrestricted completeness.** -/
theorem complete_of_binaryChoice (h : BinaryChoice) : UnrestrictedCompleteness K :=
  complete_of_locatedChoice (locatedChoice_of_binaryChoice h)

theorem cauchyApprox_of_binaryChoice (h : BinaryChoice) : CauchyApprox K :=
  cauchyApprox_of_locatedChoice (locatedChoice_of_binaryChoice h)

/-! ## The scalar carrier `TreeRStar = TreeR QStar` -/

theorem scalar_cauchyApprox_of_locatedChoice (h : LocatedChoice QStar) : CauchyApprox QStar :=
  cauchyApprox_of_locatedChoice h

theorem scalar_complete_of_locatedChoice (h : LocatedChoice QStar) :
    UnrestrictedCompleteness QStar :=
  complete_of_locatedChoice h

theorem scalar_complete_of_binaryChoice (h : BinaryChoice) : UnrestrictedCompleteness QStar :=
  complete_of_binaryChoice h

/-- For `QStar`: located choice, pointwise approximation and representative lifting of
sequences are the same principle. -/
theorem scalar_locatedChoice_tfae :
    (LocatedChoice QStar → SequenceApprox QStar) ∧ (SequenceApprox QStar → SequenceLifting QStar) ∧
      (SequenceLifting QStar → LocatedChoice QStar) :=
  locatedChoice_tfae

end Scalar

end LocalStar

end
