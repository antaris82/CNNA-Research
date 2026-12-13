module

public import LocalStar.LinearInformation

@[expose] public section

/-!
# Task 18 — exact image of the longitudinal/transverse split (transition T09)

The accepted sources prove that `LinInfo.split x = (projL x, projS x)` is injective with left
inverse `addV` (`split_injective`, `split_leftInv`) and the Foundation projection laws.  The
closure audit found no single statement characterizing the **image** of `split`.  This module
closes that gap with the exact equivalence (Task 18, §45 A):

  `(∃ x, split x = (l, s)) ↔ InL l ∧ InS s`     (for `b > 0`),

i.e. `split` is a bijection `F K b ≅ L × T`, with explicit inverse `(l, s) ↦ addV l s`.
The hypothesis `TreeN.zero.PathLT b` is the Foundation's hypothesis for `projS` to land in `T`
(the mean `1/b` needs `natCast b ≠ 0`, `LinPre.natCast_ne_zero_iff`); it is used in both
directions.  No carrier or operation is introduced.
-/

open CSR CRing TField FinSum

namespace LocalStar
namespace LinInfo

open ChildModule

variable {K : Type} [TField K] {b : TreeN}

/-- **Exact image of `split`** (for `b > 0`): a pair is in the image iff its first component is
longitudinal and its second component is transverse. -/
theorem split_image (hb : TreeN.zero.PathLT b) (l s : F K b) :
    (∃ x, split x = (l, s)) ↔ InL l ∧ InS s := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 : projL x = l := congrArg Prod.fst hx
    have h2 : projS x = s := congrArg Prod.snd hx
    exact ⟨h1 ▸ projL_inL x, h2 ▸ projS_inS hb x⟩
  · rintro ⟨hl, hs⟩
    refine ⟨addV l s, ?_⟩
    show (projL (addV l s), projS (addV l s)) = (l, s)
    rw [projL_addV, projS_addV, projL_of_inL hb hl, projL_of_inS hb hs, projS_of_inL hb hl,
      projS_of_inS hb hs, addV_zeroV, zero_addV]

/-- The explicit inverse on the image: `split (addV l s) = (l, s)` for `l ∈ L`, `s ∈ T`. -/
theorem split_addV (hb : TreeN.zero.PathLT b) {l s : F K b} (hl : InL l) (hs : InS s) :
    split (addV l s) = (l, s) := by
  show (projL (addV l s), projS (addV l s)) = (l, s)
  rw [projL_addV, projS_addV, projL_of_inL hb hl, projL_of_inS hb hs, projS_of_inL hb hl,
    projS_of_inS hb hs, addV_zeroV, zero_addV]

end LinInfo
end LocalStar
end
