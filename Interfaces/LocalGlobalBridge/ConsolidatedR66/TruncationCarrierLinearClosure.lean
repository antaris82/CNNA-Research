import ConsolidatedR66.TruncationDataEnergy
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G553HaarCompletionRealScaling

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

theorem r66D_truncationData_zero (p : OmegaNode TreeN.zero) :
    Nonempty (OmegaPrimitiveTruncationData p (omegaPinnedRealZero p).potential) := by
  apply (r66C_truncationData_iff_haarRep p (omegaPinnedRealZero p)).mpr
  exact ⟨omegaHaarCompletion_zero p, omegaHaarCompletion_zero_pinned p⟩

theorem r66D_truncationData_add (p : OmegaNode TreeN.zero)
    (U V : OmegaPinnedRealEnergyCarrier p)
    (hU : Nonempty (OmegaPrimitiveTruncationData p U.potential))
    (hV : Nonempty (OmegaPrimitiveTruncationData p V.potential)) :
    Nonempty (OmegaPrimitiveTruncationData p (omegaPinnedRealAdd U V).potential) := by
  obtain ⟨A,hA⟩ := (r66C_truncationData_iff_haarRep p U).mp hU
  obtain ⟨B,hB⟩ := (r66C_truncationData_iff_haarRep p V).mp hV
  apply (r66C_truncationData_iff_haarRep p (omegaPinnedRealAdd U V)).mpr
  refine ⟨omegaHaarCompletion_add p A B, ?_⟩
  rw [omegaHaarCompletion_add_pinned p A B, hA, hB]

theorem r66D_truncationData_neg (p : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier p)
    (hU : Nonempty (OmegaPrimitiveTruncationData p U.potential)) :
    Nonempty (OmegaPrimitiveTruncationData p (omegaPinnedRealNeg U).potential) := by
  obtain ⟨A,hA⟩ := (r66C_truncationData_iff_haarRep p U).mp hU
  apply (r66C_truncationData_iff_haarRep p (omegaPinnedRealNeg U)).mpr
  refine ⟨omegaHaarCompletion_neg p A, ?_⟩
  rw [omegaHaarCompletion_neg_pinned p A, hA]

theorem r66D_truncationData_scale (p : OmegaNode TreeN.zero)
    (r : TreeR QStar) (U : OmegaPinnedRealEnergyCarrier p)
    (hU : Nonempty (OmegaPrimitiveTruncationData p U.potential)) :
    Nonempty (OmegaPrimitiveTruncationData p (omegaPinnedRealScale r U).potential) := by
  obtain ⟨A,hA⟩ := (r66C_truncationData_iff_haarRep p U).mp hU
  apply (r66C_truncationData_iff_haarRep p (omegaPinnedRealScale r U)).mpr
  refine ⟨omegaHaarCompletion_scale p r A, ?_⟩
  rw [omegaHaarCompletion_scale_pinned p r A, hA]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r66D_truncationData_zero
#print axioms LocalStar.Rootless.r66D_truncationData_add
#print axioms LocalStar.Rootless.r66D_truncationData_neg
#print axioms LocalStar.Rootless.r66D_truncationData_scale
