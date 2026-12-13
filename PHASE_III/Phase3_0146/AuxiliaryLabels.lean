import TreeAnalysis.RationalOrder
import TreeAnalysis.RealQuotient

namespace AuxHistory

open CSR CRing TField

variable {A : Type} [CRing A]

def signed (b : Bool) (x : A) : A := if b then -x else x

def mainPair (half a b : A) : A × A :=
  (half * (a+b), half * (a + -b))

def auxPair (half a b : A) : A × A :=
  (half * (a + -b), half * (a+b))

theorem signed_pair (f : Bool) (half a b : A) :
    auxPair half (signed f a) (signed (!f) b) =
      let q := mainPair half a b
      (signed f q.1, signed f q.2) := by
  cases f
  · simp only [signed, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, auxPair,
      mainPair, CRing.neg_neg]
  · simp only [signed, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, auxPair,
      mainPair]
    rw [← CRing.mul_neg, ← CRing.mul_neg, CRing.neg_add, CRing.neg_add, CRing.neg_neg]

def square (x : A) : A := x*x

theorem square_signed (f : Bool) (x : A) : square (signed f x) = square x := by
  cases f
  · rfl
  · simp only [signed, ite_true, square, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]

def read (r : A × A) : A × A := (square r.1, square r.2)

theorem signed_pair_reads (f : Bool) (half a b : A) :
    read (auxPair half (signed f a) (signed (!f) b)) = read (mainPair half a b) := by
  rw [signed_pair]
  simp only [read,square_signed]

def pairHistory (f : TreeN → A × A) : TreeN → A × A
  | [] => (𝟘,𝟘)
  | _::k => ((pairHistory f k).1 + (f k).1, (pairHistory f k).2 + (f k).2)

theorem pairHistory_congr (f g : TreeN → A × A) (h : ∀ i, f i = g i) (n : TreeN) :
    pairHistory f n = pairHistory g n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    rw [pairHistory,pairHistory,ih,h]

theorem signed_history_equal (phase : TreeN → Bool) (half : A)
    (a b : TreeN → A) (n : TreeN) :
    pairHistory (fun k => read (auxPair half (signed (phase k) (a k)) (signed (!(phase k)) (b k)))) n =
      pairHistory (fun k => read (mainPair half (a k) (b k))) n :=
  pairHistory_congr _ _ (fun k => signed_pair_reads (phase k) half (a k) (b k)) n

end AuxHistory

#print axioms AuxHistory.signed_pair
#print axioms AuxHistory.square_signed
#print axioms AuxHistory.signed_pair_reads
#print axioms AuxHistory.pairHistory_congr
#print axioms AuxHistory.signed_history_equal
