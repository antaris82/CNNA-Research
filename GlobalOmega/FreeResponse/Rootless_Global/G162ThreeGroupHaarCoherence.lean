import Rootless_Global.G147OmegaMarkedHaarEnergy
import Rootless_Global.G146OmegaHaarGroupMerge

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Every nonempty left list remains nonempty after a finite extension. -/
theorem omegaHaar_append_nonempty {α : Type}
    (cs ds : List α) (hcs : ∃ c, InL c cs) :
    ∃ c, InL c (appL cs ds) := by
  obtain ⟨c, hc⟩ := hcs
  exact ⟨c, inL_appL_left ds hc⟩

/-- Three successive nonempty finite groups have the same full transverse
energy ledger under both bracketings. This compares the actual between-group
modes, rather than merely the associativity of an underlying list sum.
The selected lists need not be disjoint for the algebraic identity; physical
primitive-edge accounting must separately establish disjointness. -/
theorem omegaHaar_three_group_merge_confluence {α : Type}
    (cs ds es : List α)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (hes : ∃ e, InL e es) (a : α → QStar) :
    ((omegaHaarWithinTwo cs ds a + omegaHaarBetweenTwo cs ds a) +
      omegaHaarVariance es a) +
        omegaHaarBetweenTwo (appL cs ds) es a =
    (omegaHaarVariance cs a +
      (omegaHaarWithinTwo ds es a + omegaHaarBetweenTwo ds es a)) +
        omegaHaarBetweenTwo cs (appL ds es) a := by
  have hAB := omegaHaar_merged_variance cs ds hcs hds a
  have hBC := omegaHaar_merged_variance ds es hds hes a
  have hABC := omegaHaar_merged_variance (appL cs ds) es
    (omegaHaar_append_nonempty cs ds hcs) hes a
  have hA_BC := omegaHaar_merged_variance cs (appL ds es)
    hcs (omegaHaar_append_nonempty ds es hds) a
  unfold omegaHaarWithinTwo at hABC hA_BC
  rw [hAB] at hABC
  rw [hBC] at hA_BC
  calc
    ((omegaHaarWithinTwo cs ds a + omegaHaarBetweenTwo cs ds a) +
      omegaHaarVariance es a) +
        omegaHaarBetweenTwo (appL cs ds) es a =
      omegaHaarVariance (appL (appL cs ds) es) a := hABC.symm
    _ = omegaHaarVariance (appL cs (appL ds es)) a := by
      rw [appL_assoc]
    _ = (omegaHaarVariance cs a +
      (omegaHaarWithinTwo ds es a + omegaHaarBetweenTwo ds es a)) +
        omegaHaarBetweenTwo cs (appL ds es) a := hA_BC

/-- The genuine between-group correction is a scalar two-cocycle for
successive nonempty mergers. It has no path-order curvature: the energy
correction is identical for both binary bracketings. This is NOT an
operator-valued historical commutator. -/
theorem omegaHaar_between_three_group_cocycle {α : Type}
    (cs ds es : List α)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (hes : ∃ e, InL e es) (a : α → QStar) :
    omegaHaarBetweenTwo cs ds a +
      omegaHaarBetweenTwo (appL cs ds) es a =
    omegaHaarBetweenTwo ds es a +
      omegaHaarBetweenTwo cs (appL ds es) a := by
  let A := omegaHaarVariance cs a
  let B := omegaHaarVariance ds a
  let C := omegaHaarVariance es a
  let x := omegaHaarBetweenTwo cs ds a
  let y := omegaHaarBetweenTwo (appL cs ds) es a
  let z := omegaHaarBetweenTwo ds es a
  let w := omegaHaarBetweenTwo cs (appL ds es) a
  have hledger := omegaHaar_three_group_merge_confluence cs ds es hcs hds hes a
  change (((A + B) + x) + C) + y =
    (A + (((B + C) + z))) + w at hledger
  have hl : (((A + B) + x) + C) + y =
      ((A + B) + C) + (x + y) := by
    calc
      (((A + B) + x) + C) + y =
        ((A + B) + (x + C)) + y := by rw [add_assoc (A + B) x C]
      _ = ((A + B) + (C + x)) + y := by rw [add_comm x C]
      _ = (((A + B) + C) + x) + y := by rw [← add_assoc (A + B) C x]
      _ = ((A + B) + C) + (x + y) := by rw [add_assoc ((A + B) + C) x y]
  have hr : (A + (((B + C) + z))) + w =
      ((A + B) + C) + (z + w) := by
    calc
      (A + (((B + C) + z))) + w = ((A + (B + C)) + z) + w := by
        rw [← add_assoc A (B + C) z]
      _ = (((A + B) + C) + z) + w := by rw [← add_assoc A B C]
      _ = ((A + B) + C) + (z + w) := by rw [add_assoc ((A + B) + C) z w]
  have hcancel : ((A + B) + C) + (x + y) =
      ((A + B) + C) + (z + w) := by
    calc
      ((A + B) + C) + (x + y) = (((A + B) + x) + C) + y := hl.symm
      _ = (A + (((B + C) + z))) + w := hledger
      _ = ((A + B) + C) + (z + w) := hr
  exact CRing.add_left_cancel hcancel

/-- The coherence law also applies to actual Ω-child potentials at an
arbitrary primitive center. It cannot manufacture a preferred ordering. -/
theorem omegaMarkedHaar_three_group_merge_confluence
    (v : OmegaNode TreeN.zero)
    (cs ds es : List TreeN)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (hes : ∃ e, InL e es)
    (U : OmegaNode TreeN.zero → QStar) :
    ((omegaHaarWithinTwo cs ds (omegaMarkedHaarTrace v U) +
        omegaHaarBetweenTwo cs ds (omegaMarkedHaarTrace v U)) +
        omegaHaarVariance es (omegaMarkedHaarTrace v U)) +
        omegaHaarBetweenTwo (appL cs ds) es (omegaMarkedHaarTrace v U) =
    (omegaHaarVariance cs (omegaMarkedHaarTrace v U) +
      (omegaHaarWithinTwo ds es (omegaMarkedHaarTrace v U) +
        omegaHaarBetweenTwo ds es (omegaMarkedHaarTrace v U))) +
        omegaHaarBetweenTwo cs (appL ds es) (omegaMarkedHaarTrace v U) :=
  omegaHaar_three_group_merge_confluence cs ds es hcs hds hes
    (omegaMarkedHaarTrace v U)

end Rootless
end LocalStar
