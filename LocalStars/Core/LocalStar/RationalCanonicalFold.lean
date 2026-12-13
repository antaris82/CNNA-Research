import LocalStar.RationalNormalOps

open CSR CRing TreeQ

namespace LocalStar
namespace RatNF

/-- All intermediate fraction sums are normalized, not only the final
    result. This is a Frac backend, NOT a replacement for QStar's field. -/
def canonicalFracSum : List Frac → Frac
  | [] => nf Frac.zero
  | f :: fs => nf (Frac.add f (canonicalFracSum fs))

/-- Algebraic reference on the existing intrinsic quotient carrier. -/
def quotientFracSum {α : Type} [TwoLetters α] : List Frac → TreeQ α
  | [] => TreeQ.ofF Frac.zero
  | f :: fs => TreeQ.ofF f + quotientFracSum fs

/-- A recursively normalized Frac sum represents precisely the ordinary
    sum of quotient values; no extra arithmetic carrier or axiom. -/
theorem canonicalFracSum_represents {α : Type} [TwoLetters α]
    (fs : List Frac) :
    TreeQ.ofF (α := α) (canonicalFracSum fs) = quotientFracSum (α := α) fs := by
  induction fs with
  | nil =>
      change TreeQ.ofF (α := α) (nf Frac.zero) = TreeQ.ofF Frac.zero
      exact TreeQ.ofF_sound (nf_eqv Frac.zero)
  | cons f rest ih =>
      change TreeQ.ofF (α := α) (nf (Frac.add f (canonicalFracSum rest))) =
        TreeQ.ofF f + quotientFracSum (α := α) rest
      calc
        TreeQ.ofF (nf (Frac.add f (canonicalFracSum rest))) =
            TreeQ.ofF (Frac.add f (canonicalFracSum rest)) :=
          TreeQ.ofF_sound (nf_eqv _)
        _ = TreeQ.ofF f + TreeQ.ofF (canonicalFracSum rest) :=
          (TreeQ.add_ofF f _).symm
        _ = TreeQ.ofF f + quotientFracSum (α := α) rest := by rw [ih]

/-- Each intermediate sum output is already a canonical representative. -/
theorem canonicalFracSum_normal (fs : List Frac) :
    nf (canonicalFracSum fs) = canonicalFracSum fs := by
  cases fs with
  | nil => rw [canonicalFracSum]; exact nf_idem Frac.zero
  | cons f rest => rw [canonicalFracSum]; exact nf_idem (Frac.add f (canonicalFracSum rest))

/-- Product, analogously normalized after EVERY multiplication. -/
def canonicalFracProduct : List Frac → Frac
  | [] => nf Frac.one
  | f :: fs => nf (Frac.mul f (canonicalFracProduct fs))

def quotientFracProduct {α : Type} [TwoLetters α] : List Frac → TreeQ α
  | [] => TreeQ.ofF Frac.one
  | f :: fs => TreeQ.ofF f * quotientFracProduct fs

theorem canonicalFracProduct_represents {α : Type} [TwoLetters α]
    (fs : List Frac) :
    TreeQ.ofF (α := α) (canonicalFracProduct fs) =
      quotientFracProduct (α := α) fs := by
  induction fs with
  | nil =>
      change TreeQ.ofF (α := α) (nf Frac.one) = TreeQ.ofF Frac.one
      exact TreeQ.ofF_sound (nf_eqv Frac.one)
  | cons f rest ih =>
      change TreeQ.ofF (α := α) (nf (Frac.mul f (canonicalFracProduct rest))) =
        TreeQ.ofF f * quotientFracProduct (α := α) rest
      calc
        TreeQ.ofF (nf (Frac.mul f (canonicalFracProduct rest))) =
            TreeQ.ofF (Frac.mul f (canonicalFracProduct rest)) :=
          TreeQ.ofF_sound (nf_eqv _)
        _ = TreeQ.ofF f * TreeQ.ofF (canonicalFracProduct rest) :=
          (TreeQ.mul_ofF f _).symm
        _ = TreeQ.ofF f * quotientFracProduct (α := α) rest := by rw [ih]

theorem canonicalFracProduct_normal (fs : List Frac) :
    nf (canonicalFracProduct fs) = canonicalFracProduct fs := by
  cases fs with
  | nil => rw [canonicalFracProduct]; exact nf_idem Frac.one
  | cons f rest =>
      rw [canonicalFracProduct]; exact nf_idem (Frac.mul f (canonicalFracProduct rest))

end RatNF
end LocalStar
