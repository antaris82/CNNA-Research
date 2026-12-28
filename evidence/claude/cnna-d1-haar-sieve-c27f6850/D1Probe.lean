import HaarSieveProduct
open CSR CRing TField TOField LocalStar.Rootless LocalStar.Rootless.HaarSieve
open TreeN (PathLE PathLT succ)
local notation "C" => (natCast : TreeN → QStar)

/-! Statement pins: the theorems really have the types used in the paper. -/
example (b N : TreeN) (hb : PathLT TreeN.zero b) :
    (𝟙 + -inv (C (succ b))) * (C b * p3coTraceTwo b N) = 𝟙 + -omegaSectorCylinderWeight (succ b) N :=
  sieveFactor_mul_normalizedTrace b N hb
example (n : TreeN) : isPrime n = true ↔ PathLE TreeN.two n ∧
    ∀ d, PathLE TreeN.two d → PathLT d n → ¬ ∃ k, n = k * d := isPrime_eq_true_iff_no_proper_divisor n
example (k y : TreeN) (hy : PathLT TreeN.zero y) :
    𝟘 ≤ 𝟙 + -(primeSieveProduct y * primeTraceProduct (succ (succ k)) y) ∧
    𝟙 + -(primeSieveProduct y * primeTraceProduct (succ (succ k)) y) ≤ (eps k : QStar) * (𝟙 + -inv (C y)) :=
  primeTraceProduct_relative_error_with_cutoff k y hy

/-! Independent specification: the product over the list of all arities 2..Y, filtered. -/
def aritiesUpTo : TreeN → List TreeN
  | [] => []
  | _ :: b => succ (succ b) :: aritiesUpTo b
def listProd (s : TreeN → Bool) (f : TreeN → QStar) : List TreeN → QStar
  | [] => 𝟙
  | q :: l => if s q then listProd s f l * f q else listProd s f l
theorem sieve_is_filtered_product (s : TreeN → Bool) (c : TreeN) :
    sieveProduct s c = listProd s (fun q => 𝟙 + -inv (C q)) (aritiesUpTo c) := by
  unfold sieveProduct
  induction c with
  | nil => rfl
  | cons u b ih => cases u; simp only [selectedProduct, aritiesUpTo, listProd, ih]; rfl
theorem mem_arities (q c : TreeN) : q ∈ aritiesUpTo c ↔ PathLE TreeN.two q ∧ PathLE q (succ c) := by
  induction c with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨h2, h1⟩
        exact absurd (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self TreeN.one) (TreeN.le_trans h2 h1)) (TreeN.lt_irrefl _)
  | cons u b ih =>
      cases u
      constructor
      · intro h
        cases h with
        | head => exact ⟨.succ_le _ _ (.succ_le _ _ (TreeN.zero_le b)), TreeN.le_refl _⟩
        | tail _ h => exact ⟨(ih.mp h).1, TreeN.le_trans (ih.mp h).2 (TreeN.le_succ _)⟩
      · rintro ⟨h2, hq⟩
        rcases TreeN.eq_or_lt_of_le hq with e | l
        · subst e; exact .head _
        · exact .tail _ (ih.mpr ⟨h2, TreeN.le_of_lt_succ l⟩)

/-! Kernel table 0..13 against an independently typed list of primes. -/
def upto : TreeN → List TreeN | [] => [TreeN.zero] | _ :: b => succ b :: upto b
def t3 : TreeN := succ TreeN.two
def t5 : TreeN := succ (succ t3)
def t7 : TreeN := succ (succ t5)
def t11 : TreeN := succ (t5 + t5)
def t13 : TreeN := succ (succ t11)
example : (upto t13).filter isPrime = [t13, t11, t7, t5, t3, TreeN.two] := by decide +kernel

#print axioms sieve_is_filtered_product
#print axioms mem_arities
#print axioms LocalStar.Rootless.HaarSieve.selectedProduct
#print axioms LocalStar.Rootless.HaarSieve.sieveFactor
#print axioms LocalStar.Rootless.HaarSieve.normalizedTrace
#print axioms LocalStar.Rootless.HaarSieve.sieveProduct
#print axioms LocalStar.Rootless.HaarSieve.traceProduct
#print axioms LocalStar.Rootless.HaarSieve.depthProduct
#print axioms LocalStar.Rootless.HaarSieve.sieveFactor_mul_normalizedTrace
#print axioms LocalStar.Rootless.HaarSieve.sieveProduct_pos
#print axioms LocalStar.Rootless.HaarSieve.sieveProduct_mul_traceProduct
#print axioms LocalStar.Rootless.HaarSieve.traceProduct_relative_error
#print axioms LocalStar.Rootless.HaarSieve.traceProduct_uniform_precision
#print axioms LocalStar.Rootless.HaarSieve.traceProduct_relative_error_with_cutoff
#print axioms LocalStar.Rootless.HaarSieve.dvdN_iff_quotN_mul_eq
#print axioms LocalStar.Rootless.HaarSieve.isPrime
#print axioms LocalStar.Rootless.HaarSieve.isPrime_eq_true_iff_no_proper_divisor
#print axioms LocalStar.Rootless.HaarSieve.primeSieveProduct
#print axioms LocalStar.Rootless.HaarSieve.primeTraceProduct
#print axioms LocalStar.Rootless.HaarSieve.primeSieveProduct_zero
#print axioms LocalStar.Rootless.HaarSieve.primeSieveProduct_one
#print axioms LocalStar.Rootless.HaarSieve.primeSieveProduct_step
#print axioms LocalStar.Rootless.HaarSieve.primeSieveProduct_pos
#print axioms LocalStar.Rootless.HaarSieve.primeSieveProduct_mul_primeTraceProduct
#print axioms LocalStar.Rootless.HaarSieve.primeTraceProduct_relative_error
#print axioms LocalStar.Rootless.HaarSieve.primeTraceProduct_relative_error_with_cutoff
#print axioms LocalStar.Rootless.HaarSieve.primeTraceProduct_relative_defect
#print axioms LocalStar.Rootless.HaarSieve.primeTraceProduct_uniform_precision
