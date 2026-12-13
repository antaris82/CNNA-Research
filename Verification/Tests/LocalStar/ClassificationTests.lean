module

public import LocalStar.CompletionClassification
public import LocalStar.ComplexObstruction
public import LocalStar.CompositionTransport
public import LocalStar.DepthGeometry
public import LocalStar.PermutationClassification
public import LocalStar.Tests

@[expose] public section

/-!
# Task 10 continuation — regression instances at `b = 1, 2, 4`

Kernel-checked specializations of the new general theorems (spectra, permutation classes,
complex obstruction, depth-boundary geometry, composition transport).  They supplement and do not
replace the general theorems.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.ClassificationTests

open LocalStar LocalStar.FTree LocalStar.Tests

/-! ## D1 — spectra -/

/-- `b = 4`, full selection (`k = 4`): eigenvalues `0`, `1`, `k+1 = 5`. -/
example /- spec_R_b4 -/ := respR_spectrum (b := four) (fun _ => true) (i0 := c4a) rfl

/-- `b = 4`, center eliminated, full selection: eigenvalues `0`, `1`. -/
example /- spec_P_b4 -/ := respP_spectrum (b := four) (fun _ => true) (i0 := c4a) rfl

/-- `b = 2`, empty selection (`k = 0`): `R_∅ = 0`. -/
example /- spec_R_empty_b2 -/ := respR_empty_spec (b := TreeN.two) (fun _ => false) (fun _ => rfl)

/-- `b = 1`, singleton (`k = 1`): `P_{i} = 0` and its transverse space is trivial. -/
example /- spec_P_single_b1 -/ := respP_single_spec c1

/-- `b = 2`, one retained child of two (`k = 1`, center retained): eigenvalues `0` and `2`. -/
example /- spec_R_single_b2 -/ := respR_spectrum (b := TreeN.two) (single c2a) (i0 := c2a)
  rfl

/-! ## D2 — permutation classes -/

example /- perm_crit_b4 -/ := perm_equiv_iff (b := four)

/-- Equivalent but different response matrices (`b = 2`). -/
example /- perm_equiv_not_opEq_b2 -/ := equiv_not_opEq (b := TreeN.two) (fun e => c2_ne e.symm)

/-- Equal (zero) responses but inequivalent configurations (`b = 4`). -/
example /- perm_opEq_not_equiv_b4 -/ := opEq_not_equiv c4a

theorem census_b4_nine : countL reps9 = nine := census9_count
example /- census_b4_split -/ := census9_split

/-! ## D3 — complex structures -/

example /- no_complex_b4 -/ := no_complex_T4
example /- complex_plane_b3 -/ := complex_T3

/-! ## D4 — depth boundaries at `b = 4`: `N = 4, 16, 64` terminals, affine dimension `N − 1` -/

theorem level1_count : countL (Ground.levelL four TreeN.one) = four := by decide +kernel
theorem level2_count : countL (Ground.levelL four TreeN.two) = four * four := by decide +kernel
theorem level3_count : countL (Ground.levelL four three) = four * (four * four) := by
  decide +kernel

example /- level1_affine -/ := levelL_affine_indep (b := four) TreeN.one
example /- level2_affine -/ := levelL_affine_indep (b := four) TreeN.two
example /- level3_affine -/ := levelL_affine_indep (b := four) three

/-! ## D5 — composition transport -/

example /- C10_not_transport_b1 -/ := C10_not_transport c1
example /- C10_not_transport_b2 -/ := C10_not_transport c2a
example /- C10_not_transport_b4 -/ := C10_not_transport c4a

/-- `b = 1`: the exceptional commuting pair `C₁₂ = 0` is a (zero) transport. -/
theorem C12_transport_b1 : ∃ X : Op TreeN.one, ∀ x y, C12 c1 x y = tr X x y :=
  (C12_transport_iff c1).mpr rfl

/-- `b = 2`, `b = 4`: `C₁₂` is not a transport. -/
theorem C12_not_transport_b2 : ¬ ∃ X : Op TreeN.two, ∀ x y, C12 c2a x y = tr X x y :=
  fun h => nomatch (C12_transport_iff c2a).mp h

theorem C12_not_transport_b4 : ¬ ∃ X : Op four, ∀ x y, C12 c4a x y = tr X x y :=
  fun h => nomatch (C12_transport_iff c4a).mp h

example /- C10_compress_b4 -/ := C10_compress_not_RR c4a

end LocalStar.ClassificationTests
end
