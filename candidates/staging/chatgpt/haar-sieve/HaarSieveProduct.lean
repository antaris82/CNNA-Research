import Phase3_0091.SpectralTrace
import LocalStar.NormalFormCompatibility

open CSR CRing TField TOField

namespace LocalStar.Rootless.HaarSieve

local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "ε" => (eps : TreeN → QStar)

set_option warningAsError true

private theorem weight_succ (q n : TreeN) (hq : 𝟘 < C q) :
    W q (TreeN.succ n) = inv (C q) * W q n := by
  have hn := ne_of_lt hq
  apply TField.mul_left_cancel' (fun e => hn e.symm)
  rw [omegaSectorCylinderWeight_step q hq n, ← mul_assoc,
    TField.mul_inv_cancel' (fun e => hn e.symm), one_mul]

private theorem weight_le_dyadic (q n : TreeN) (hq : TreeN.PathLE TreeN.two q) : W q n ≤ ε n := by
  have ht := natCast_pos (K := QStar) (TreeN.zero_lt_succ TreeN.one)
  have hq' := lt_of_lt_of_le ht (natCast_le hq)
  have hi := inv_le_inv ht (natCast_le hq)
  induction n with
  | nil =>
      change inv (𝟙 : QStar) ≤ ε TreeN.zero
      rw [inv_one, eps_zero]
      exact le_refl _
  | cons c n ih =>
      cases c
      change W q (TreeN.succ n) ≤ ε (TreeN.succ n)
      rw [weight_succ q n hq', ← TreeN.one_add n, eps_add]
      change inv (C q) * W q n ≤ inv (C TreeN.two) * ε n
      exact mul_le_mul (le_of_lt (inv_pos hq')) hi (omegaSectorCylinderWeight_nonneg q hq' n) ih

def selectedProduct (select : TreeN → Bool) (term : TreeN → QStar) : TreeN → QStar
  | [] => 𝟙
  | _ :: b =>
      if select (TreeN.succ (TreeN.succ b)) then
        selectedProduct select term b * term (TreeN.succ b)
      else selectedProduct select term b

def sieveFactor (b : TreeN) : QStar := 𝟙 + -inv (C (TreeN.succ b))

def normalizedTrace (N b : TreeN) : QStar := C b * p3coTraceTwo b N

def sieveProduct (select : TreeN → Bool) : TreeN → QStar := selectedProduct select sieveFactor

def traceProduct (select : TreeN → Bool) (N : TreeN) : TreeN → QStar :=
  selectedProduct select (normalizedTrace N)

def depthProduct (select : TreeN → Bool) (N : TreeN) : TreeN → QStar :=
  selectedProduct select (fun b => 𝟙 + -W (TreeN.succ b) N)

private theorem sieveFactor_ratio (b : TreeN) :
    sieveFactor b = C b * inv (C (TreeN.succ b)) := by
  have h := omegaHaarEnergyRate_weight (TreeN.succ b) TreeN.zero
    (natCast_pos (TreeN.zero_lt_succ b))
  change ((C (TreeN.succ b) + -𝟙) * 𝟙) * inv (C (TreeN.succ b) * 𝟙) = sieveFactor b at h
  rw [mul_one, mul_one, r181Arity_difference] at h
  exact h.symm

theorem sieveFactor_mul_normalizedTrace (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    sieveFactor b * normalizedTrace N b = 𝟙 + -W (TreeN.succ b) N := by
  have hq := natCast_pos (K := QStar) (TreeN.zero_lt_succ b)
  unfold normalizedTrace
  rw [sieveFactor_ratio, mul_comm (C b) (inv (C (TreeN.succ b))), mul_assoc,
    p3co_trace_two_closed b N hb, ← mul_assoc,
    TField.inv_mul_cancel' (fun e => ne_of_lt hq e.symm), one_mul]

theorem sieveProduct_pos (select : TreeN → Bool) (cutoff : TreeN) :
    𝟘 < sieveProduct select cutoff := by
  unfold sieveProduct
  induction cutoff with
  | nil => exact zero_lt_one
  | cons c b ih =>
      rw [selectedProduct]
      split
      · rw [sieveFactor_ratio]
        exact mul_pos ih (mul_pos (natCast_pos (TreeN.zero_lt_succ b))
          (inv_pos (natCast_pos (TreeN.zero_lt_succ (TreeN.succ b)))))
      · exact ih

theorem sieveProduct_mul_traceProduct (select : TreeN → Bool) (N cutoff : TreeN) :
    sieveProduct select cutoff * traceProduct select N cutoff = depthProduct select N cutoff := by
  unfold sieveProduct traceProduct depthProduct
  induction cutoff with
  | nil => change (𝟙 : QStar) * 𝟙 = 𝟙; exact one_mul _
  | cons c b ih =>
      by_cases hs : select (TreeN.succ (TreeN.succ b)) = true
      · simp only [selectedProduct, hs, ite_true]
        rw [mul_mul_mul_comm, ih, sieveFactor_mul_normalizedTrace _ N (TreeN.zero_lt_succ b)]
      · simp only [selectedProduct, hs]
        exact ih

private theorem reciprocal_gap (b : TreeN) :
    inv (C (TreeN.succ (TreeN.succ b))) * inv (C (TreeN.succ b)) =
      inv (C (TreeN.succ b)) + -inv (C (TreeN.succ (TreeN.succ b))) := by
  let a := C (TreeN.succ b)
  let q := C (TreeN.succ (TreeN.succ b))
  have ha : a ≠ 𝟘 := natCast_succ_ne_zero b
  have hq : q ≠ 𝟘 := natCast_succ_ne_zero (TreeN.succ b)
  have hqa : q = 𝟙 + a := rfl
  have h : q * inv a = 𝟙 + inv a := by
    rw [hqa, right_distrib, one_mul, TField.mul_inv_cancel' ha, add_comm]
  change inv q * inv a = inv a + -inv q
  apply TField.mul_left_cancel' hq
  rw [← mul_assoc, TField.mul_inv_cancel' hq, one_mul, left_distrib, mul_neg,
    TField.mul_inv_cancel' hq, h, add_comm 𝟙 (inv a), add_sub_cancel_right]

private theorem weight_le_reciprocal_gap (b k : TreeN) :
    W (TreeN.succ (TreeN.succ b)) (TreeN.succ (TreeN.succ k)) ≤
      ε k * (inv (C (TreeN.succ b)) + -inv (C (TreeN.succ (TreeN.succ b)))) := by
  let a := TreeN.succ b
  let q := TreeN.succ a
  have hq := natCast_pos (K := QStar) (TreeN.zero_lt_succ a)
  have ha := natCast_pos (K := QStar) (TreeN.zero_lt_succ b)
  have h2q : TreeN.PathLE TreeN.two q := .succ_le _ _ (.succ_le _ _ (TreeN.zero_le b))
  have hqa := inv_le_inv ha (natCast_le (TreeN.le_succ a))
  change W q (TreeN.succ (TreeN.succ k)) ≤ ε k * (inv (C a) + -inv (C q))
  rw [weight_succ q (TreeN.succ k) hq, weight_succ q k hq, ← mul_assoc,
    ← reciprocal_gap b, mul_comm (ε k)]
  exact mul_le_mul (mul_nonneg (le_of_lt (inv_pos hq)) (le_of_lt (inv_pos hq)))
    (mul_le_mul_of_nonneg_left (le_of_lt (inv_pos hq)) hqa)
    (omegaSectorCylinderWeight_nonneg q hq k) (weight_le_dyadic q k h2q)

private theorem retention_step {r w : QStar} (hr : 𝟘 ≤ r ∧ r ≤ 𝟙) (hw : 𝟘 ≤ w ∧ w ≤ 𝟙) :
    (𝟘 ≤ r * (𝟙 + -w) ∧ r * (𝟙 + -w) ≤ 𝟙) ∧
      𝟙 + -(r * (𝟙 + -w)) ≤ (𝟙 + -r) + w := by
  have hf0 : 𝟘 ≤ 𝟙 + -w := sub_nonneg_of_le hw.2
  have hf1 : 𝟙 + -w ≤ 𝟙 := by
    have h := add_le_add_left (𝟙 : QStar) (neg_le_neg hw.1)
    rw [neg_zero, add_zero] at h
    exact h
  have hw' := mul_le_mul_of_nonneg_right hw.1 hr.2
  rw [one_mul] at hw'
  refine ⟨⟨mul_nonneg hr.1 hf0, ?_⟩, ?_⟩
  · have h := mul_le_mul hr.1 hr.2 hf0 hf1
    rwa [one_mul] at h
  · rw [left_distrib, mul_one, mul_neg, neg_add, neg_neg, ← add_assoc]
    exact add_le_add_left _ hw'

private theorem cutoff_bound (select : TreeN → Bool) (k cutoff : TreeN) :
    (𝟘 ≤ depthProduct select (TreeN.succ (TreeN.succ k)) cutoff ∧
      depthProduct select (TreeN.succ (TreeN.succ k)) cutoff ≤ 𝟙) ∧
    𝟙 + -depthProduct select (TreeN.succ (TreeN.succ k)) cutoff ≤
      ε k * (𝟙 + -inv (C (TreeN.succ cutoff))) := by
  let N := TreeN.succ (TreeN.succ k)
  change (𝟘 ≤ depthProduct select N cutoff ∧ depthProduct select N cutoff ≤ 𝟙) ∧
    𝟙 + -depthProduct select N cutoff ≤ ε k * (𝟙 + -inv (C (TreeN.succ cutoff)))
  induction cutoff with
  | nil =>
      change (𝟘 ≤ (𝟙 : QStar) ∧ 𝟙 ≤ 𝟙) ∧ 𝟙 + -(𝟙 : QStar) ≤ ε k * (𝟙 + -inv (C TreeN.one))
      rw [natCast_one, inv_one, add_neg_cancel, mul_zero]
      exact ⟨⟨zero_le_one, le_refl _⟩, le_refl _⟩
  | cons c b ih =>
      cases c
      let a := TreeN.succ b
      let q := TreeN.succ a
      have hq := natCast_pos (K := QStar) (TreeN.zero_lt_succ a)
      have ha := natCast_pos (K := QStar) (TreeN.zero_lt_succ b)
      have hgap := sub_nonneg_of_le (inv_le_inv ha (natCast_le (TreeN.le_succ a)))
      have htel : ε k * (𝟙 + -inv (C a)) + ε k * (inv (C a) + -inv (C q)) =
          ε k * (𝟙 + -inv (C q)) := by
        rw [← left_distrib, add_assoc 𝟙, ← add_assoc (-inv (C a)), neg_add_cancel, zero_add]
      change (𝟘 ≤ depthProduct select N a ∧ depthProduct select N a ≤ 𝟙) ∧
        𝟙 + -depthProduct select N a ≤ ε k * (𝟙 + -inv (C q))
      rw [show depthProduct select N a =
        (if select q then depthProduct select N b * (𝟙 + -W q N) else depthProduct select N b) from rfl]
      split
      · have h2q : TreeN.PathLE TreeN.two q := .succ_le _ _ (.succ_le _ _ (TreeN.zero_le b))
        have hw : 𝟘 ≤ W q N ∧ W q N ≤ 𝟙 :=
          ⟨omegaSectorCylinderWeight_nonneg q hq N, le_trans (weight_le_dyadic q N h2q) (eps_le_one N)⟩
        have hs := retention_step ih.1 hw
        refine ⟨hs.1, le_trans hs.2 ?_⟩
        rw [← htel]
        exact add_le_add ih.2 (weight_le_reciprocal_gap b k)
      · refine ⟨ih.1, le_trans ih.2 ?_⟩
        rw [← htel]
        exact le_add_of_nonneg_right (mul_nonneg (eps_nonneg k) hgap)

theorem traceProduct_relative_error (select : TreeN → Bool) (k cutoff : TreeN) :
    let error := 𝟙 + -(sieveProduct select cutoff * traceProduct select (TreeN.succ (TreeN.succ k)) cutoff)
    𝟘 ≤ error ∧ error ≤ ε k := by
  dsimp only
  rw [sieveProduct_mul_traceProduct]
  have h := cutoff_bound select k cutoff
  refine ⟨sub_nonneg_of_le h.1.2, le_trans h.2 ?_⟩
  have hh := add_le_add_left (𝟙 : QStar)
    (neg_le_neg (le_of_lt (inv_pos (natCast_pos (TreeN.zero_lt_succ cutoff)))))
  rw [neg_zero, add_zero] at hh
  have hm := mul_le_mul_of_nonneg_left (eps_nonneg k) hh
  rwa [mul_one] at hm

theorem traceProduct_uniform_precision (δ : QStar) (hδ : 𝟘 < δ) :
    ∀ (select : TreeN → Bool) (cutoff k : TreeN), TreeN.PathLE (epsIndex δ) k →
      𝟙 + -(sieveProduct select cutoff * traceProduct select (TreeN.succ (TreeN.succ k)) cutoff) < δ := by
  intro select cutoff k hk
  exact lt_of_le_of_lt (le_trans (traceProduct_relative_error select k cutoff).2 (eps_le_eps hk))
    (eps_epsIndex_lt hδ)

theorem traceProduct_relative_error_with_cutoff (select : TreeN → Bool) (k cutoff : TreeN) :
    let error := 𝟙 + -(sieveProduct select cutoff * traceProduct select (TreeN.succ (TreeN.succ k)) cutoff)
    𝟘 ≤ error ∧ error ≤ ε k * (𝟙 + -inv (C (TreeN.succ cutoff))) := by
  dsimp only
  rw [sieveProduct_mul_traceProduct]
  have h := cutoff_bound select k cutoff
  exact ⟨sub_nonneg_of_le h.1.2, h.2⟩

open TreeN (PathLE PathLT succ)

open LocalStar.RatNF (DvdN quotN quotN_mul_of_dvd)

theorem dvdN_iff_quotN_mul_eq {d n : TreeN} (hd : PathLT TreeN.zero d) :
    DvdN d n ↔ quotN n d * d = n :=
  ⟨quotN_mul_of_dvd hd, fun h => ⟨quotN n d, h.symm⟩⟩

private def nonDivisor (n d : TreeN) : Bool :=
  if PathLE TreeN.two d then decide (quotN n d * d ≠ n) else true

private theorem nonDivisor_eq_true_iff (n d : TreeN) :
    nonDivisor n d = true ↔ (PathLE TreeN.two d → ¬ DvdN d n) := by
  unfold nonDivisor
  by_cases hd : PathLE TreeN.two d
  · have hpos := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.one) hd
    rw [ite_eq_left hd, decide_eq_true_eq, dvdN_iff_quotN_mul_eq hpos]
    exact ⟨fun h _ => h, fun h => h hd⟩
  · rw [ite_eq_right hd]
    exact ⟨fun _ h => False.elim (hd h), fun _ => rfl⟩

private def noDivisorBelow (n : TreeN) : TreeN → Bool
  | [] => true
  | _ :: b => nonDivisor n b && noDivisorBelow n b

private theorem noDivisorBelow_eq_true_iff (n b : TreeN) :
    noDivisorBelow n b = true ↔ ∀ d : TreeN, PathLE TreeN.two d → PathLT d b → ¬ DvdN d n := by
  induction b with
  | nil =>
      exact ⟨fun _ d _ hlt => False.elim (TreeN.not_lt_zero d hlt), fun _ => rfl⟩
  | cons c b ih =>
      cases c
      change (nonDivisor n b && noDivisorBelow n b) = true ↔
        ∀ d : TreeN, PathLE TreeN.two d → PathLT d (succ b) → ¬ DvdN d n
      rw [Bool.and_eq_true, nonDivisor_eq_true_iff, ih]
      constructor
      · rintro ⟨atBound, belowBound⟩ d hd hlt
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hlt) with hEq | hLt
        · subst d
          exact atBound hd
        · exact belowBound d hd hLt
      · intro h
        exact ⟨fun hb => h b hb (TreeN.lt_succ_self b),
          fun d hd hlt => h d hd (TreeN.lt_of_lt_of_le hlt (TreeN.le_succ b))⟩

def isPrime (n : TreeN) : Bool :=
  decide (PathLE TreeN.two n) && noDivisorBelow n n

theorem isPrime_eq_true_iff_no_proper_divisor (n : TreeN) : isPrime n = true ↔
    PathLE TreeN.two n ∧ ∀ d : TreeN, PathLE TreeN.two d → PathLT d n → ¬ DvdN d n := by
  rw [isPrime, Bool.and_eq_true, decide_eq_true_eq, noDivisorBelow_eq_true_iff]

def primeSieveProduct (y : TreeN) : QStar := sieveProduct isPrime (TreeN.pred y)

def primeTraceProduct (N y : TreeN) : QStar := traceProduct isPrime N (TreeN.pred y)

theorem primeSieveProduct_zero : primeSieveProduct TreeN.zero = 𝟙 := rfl

theorem primeSieveProduct_one : primeSieveProduct TreeN.one = 𝟙 := rfl

theorem primeSieveProduct_step (y : TreeN) :
    primeSieveProduct (succ (succ y)) =
      if isPrime (succ (succ y)) then
        primeSieveProduct (succ y) * (𝟙 + -inv (C (succ (succ y))))
      else primeSieveProduct (succ y) := rfl

theorem primeSieveProduct_pos (y : TreeN) : 𝟘 < primeSieveProduct y := sieveProduct_pos _ _

theorem primeSieveProduct_mul_primeTraceProduct (N y : TreeN) :
    primeSieveProduct y * primeTraceProduct N y = depthProduct isPrime N (TreeN.pred y) :=
  sieveProduct_mul_traceProduct _ _ _

theorem primeTraceProduct_relative_error (k y : TreeN) :
    let error := 𝟙 + -(primeSieveProduct y * primeTraceProduct (succ (succ k)) y)
    𝟘 ≤ error ∧ error ≤ ε k :=
  traceProduct_relative_error _ _ _

theorem primeTraceProduct_relative_error_with_cutoff (k y : TreeN) (hy : PathLT TreeN.zero y) :
    let error := 𝟙 + -(primeSieveProduct y * primeTraceProduct (succ (succ k)) y)
    𝟘 ≤ error ∧ error ≤ ε k * (𝟙 + -inv (C y)) := by
  have h := traceProduct_relative_error_with_cutoff isPrime k (TreeN.pred y)
  rw [TreeN.succ_pred hy] at h
  exact h

theorem primeTraceProduct_relative_defect (N y : TreeN) :
    primeSieveProduct y * (inv (primeSieveProduct y) + -primeTraceProduct N y) =
      𝟙 + -(primeSieveProduct y * primeTraceProduct N y) := by
  rw [left_distrib, TField.mul_inv_cancel' (fun h => ne_of_lt (primeSieveProduct_pos y) h.symm), mul_neg]

theorem primeTraceProduct_uniform_precision (δ : QStar) (hδ : 𝟘 < δ) :
    ∀ (y k : TreeN), PathLE (epsIndex δ) k →
      𝟙 + -(primeSieveProduct y * primeTraceProduct (succ (succ k)) y) < δ := by
  intro y k hk
  exact traceProduct_uniform_precision δ hδ isPrime _ k hk

end LocalStar.Rootless.HaarSieve
