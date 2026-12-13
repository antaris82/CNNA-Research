import LocalStar.RationalNormalForm

open CSR CRing TreeQ

namespace LocalStar
namespace RatNF

variable {α : Type} [TwoLetters α]

/-- Canonical fraction arithmetic built from the preexisting project normal form.
    It does NOT change the runtime representation of QStar operations. -/
def canonicalAdd (x y : TreeQ α) : Frac :=
  nf (Frac.add (canonQ x) (canonQ y))

def canonicalMul (x y : TreeQ α) : Frac :=
  nf (Frac.mul (canonQ x) (canonQ y))

def canonicalNeg (x : TreeQ α) : Frac :=
  nf (Frac.neg (canonQ x))

def canonicalInv (x : TreeQ α) : Frac :=
  nf (Frac.inv (canonQ x))

theorem canonicalAdd_represents (x y : TreeQ α) :
    TreeQ.ofF (canonicalAdd x y) = x + y := by
  calc
    TreeQ.ofF (canonicalAdd x y) =
        TreeQ.ofF (Frac.add (canonQ x) (canonQ y)) :=
      TreeQ.ofF_sound (nf_eqv _)
    _ = TreeQ.ofF (canonQ x) + TreeQ.ofF (canonQ y) :=
      (TreeQ.add_ofF _ _).symm
    _ = x + y := by rw [ofF_canonQ, ofF_canonQ]

theorem canonicalMul_represents (x y : TreeQ α) :
    TreeQ.ofF (canonicalMul x y) = x * y := by
  calc
    TreeQ.ofF (canonicalMul x y) =
        TreeQ.ofF (Frac.mul (canonQ x) (canonQ y)) :=
      TreeQ.ofF_sound (nf_eqv _)
    _ = TreeQ.ofF (canonQ x) * TreeQ.ofF (canonQ y) :=
      (TreeQ.mul_ofF _ _).symm
    _ = x * y := by rw [ofF_canonQ, ofF_canonQ]

theorem canonicalNeg_represents (x : TreeQ α) :
    TreeQ.ofF (canonicalNeg x) = -x := by
  calc
    TreeQ.ofF (canonicalNeg x) = TreeQ.ofF (Frac.neg (canonQ x)) :=
      TreeQ.ofF_sound (nf_eqv _)
    _ = -(TreeQ.ofF (canonQ x)) := (TreeQ.neg_ofF _).symm
    _ = -x := by rw [ofF_canonQ]

theorem canonicalInv_represents (x : TreeQ α) :
    TreeQ.ofF (canonicalInv x) = TreeQ.invQ x := by
  calc
    TreeQ.ofF (canonicalInv x) = TreeQ.ofF (Frac.inv (canonQ x)) :=
      TreeQ.ofF_sound (nf_eqv _)
    _ = TreeQ.invQ (TreeQ.ofF (canonQ x)) := (TreeQ.inv_ofF _).symm
    _ = TreeQ.invQ x := by rw [ofF_canonQ]

omit [TwoLetters α] in
theorem canonicalAdd_idempotent (x y : TreeQ α) :
    nf (canonicalAdd x y) = canonicalAdd x y := nf_idem _

omit [TwoLetters α] in
theorem canonicalMul_idempotent (x y : TreeQ α) :
    nf (canonicalMul x y) = canonicalMul x y := nf_idem _

omit [TwoLetters α] in
theorem canonicalNeg_idempotent (x : TreeQ α) :
    nf (canonicalNeg x) = canonicalNeg x := nf_idem _

omit [TwoLetters α] in
theorem canonicalInv_idempotent (x : TreeQ α) :
    nf (canonicalInv x) = canonicalInv x := nf_idem _

end RatNF
end LocalStar
