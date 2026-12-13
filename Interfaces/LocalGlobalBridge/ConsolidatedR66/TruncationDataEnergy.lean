-- R66C (Claude): choice-free closure on the data-carrying sub-carrier.
-- `OmegaPrimitiveTruncationData p U` = explicit tail-modulus function (`cuts`)
-- together with names on the finite cut lists (G507).  G546 identifies its
-- inhabitation with Haar representability, choice-free.  Hence the whole
-- R62-R64 energy / pairing / Cauchy–Schwarz package holds on this carrier
-- WITHOUT ChoiceNN.  ChoiceNN is only needed to turn the Prop-level
-- `OmegaRealTailTight` (∀ k, ∃ A) into such data.
import ConsolidatedR64.HaarRepresentableLimits
import Rootless_Global.G546HaarTrackedEnergyCompletion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

/-- Truncation data (as `Nonempty`) is exactly Haar representability. -/
theorem r66C_truncationData_iff_haarRep (p : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier p) :
    Nonempty (OmegaPrimitiveTruncationData p U.potential) ↔ r26HaarRepresentable p U :=
  (omegaHaarNamedEnergyCompletion_range p U).symm

/-- **Choice-free energy limit** for every pinned potential carrying truncation data. -/
theorem r66C_truncationData_energyLimit (p : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier p)
    (D : Nonempty (OmegaPrimitiveTruncationData p U.potential)) :
    ∃ E : TreeR QStar, r62EnergyConverges U.potential E :=
  r64_haarRepresentable_has_energyLimit p U ((r66C_truncationData_iff_haarRep p U).mp D)

/-- **Choice-free cross convergence** on the truncation-data carrier. -/
theorem r66C_truncationData_crossLimit (p : OmegaNode TreeN.zero)
    (U V : OmegaPinnedRealEnergyCarrier p)
    (DU : Nonempty (OmegaPrimitiveTruncationData p U.potential))
    (DV : Nonempty (OmegaPrimitiveTruncationData p V.potential)) :
    ∃ B : TreeR QStar,
      TreeR.ConvergesTo
        (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U.potential V.potential) B :=
  r64_haarRepresentable_has_crossLimit p U V
    ((r66C_truncationData_iff_haarRep p U).mp DU)
    ((r66C_truncationData_iff_haarRep p V).mp DV)

/-- **Choice-free additivity** of the energy-limit property on this carrier. -/
theorem r66C_truncationData_sum_energyLimit (p : OmegaNode TreeN.zero)
    (U V : OmegaPinnedRealEnergyCarrier p)
    (DU : Nonempty (OmegaPrimitiveTruncationData p U.potential))
    (DV : Nonempty (OmegaPrimitiveTruncationData p V.potential)) :
    ∃ E : TreeR QStar,
      r62EnergyConverges (fun x => U.potential x + V.potential x) E :=
  r64_haarRepresentable_sum_has_energyLimit p U V
    ((r66C_truncationData_iff_haarRep p U).mp DU)
    ((r66C_truncationData_iff_haarRep p V).mp DV)

/-- **Choice-free direct Cauchy–Schwarz** on the truncation-data carrier. -/
theorem r66C_truncationData_direct_cauchySchwarz (p : OmegaNode TreeN.zero)
    (U V : OmegaPinnedRealEnergyCarrier p)
    (DU : Nonempty (OmegaPrimitiveTruncationData p U.potential))
    (DV : Nonempty (OmegaPrimitiveTruncationData p V.potential)) :
    ∃ EU EV EUV : TreeR QStar,
      r62EnergyConverges U.potential EU ∧
      r62EnergyConverges V.potential EV ∧
      r62EnergyConverges (fun x => U.potential x + V.potential x) EUV ∧
      r62EnergyCrossValue EU EV EUV * r62EnergyCrossValue EU EV EUV ≤ EU * EV :=
  r64_haarRepresentable_direct_cauchySchwarz p U V
    ((r66C_truncationData_iff_haarRep p U).mp DU)
    ((r66C_truncationData_iff_haarRep p V).mp DV)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r66C_truncationData_iff_haarRep
#print axioms LocalStar.Rootless.r66C_truncationData_energyLimit
#print axioms LocalStar.Rootless.r66C_truncationData_crossLimit
#print axioms LocalStar.Rootless.r66C_truncationData_sum_energyLimit
#print axioms LocalStar.Rootless.r66C_truncationData_direct_cauchySchwarz
