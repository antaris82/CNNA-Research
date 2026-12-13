import Rootless_Global.G677HaarCliffordFormPencil
import Rootless_Global.G581HaarReflectionTwistedPair

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

theorem run3SectorConjugation (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U V : R174Vector p) :
    r179HermitianForm p (omegaHaarSpectralComplex p a d r) U V =
      r179ComplexForm p (omegaHaarCompletion_reflection p a)
        (fun W => omegaHaarSpectralComplex p a d r (omegaHaarCompletion_reflection p a W))
        (omegaHaarCompletion_reflection p a U) V := by
  unfold r179HermitianForm r179ComplexForm
  apply Prod.ext
  · exact (omegaHaarCompletion_reflection_pair p a U V).symm
  · change omegaHaarCompletion_pair p (omegaHaarSpectralComplex p a d r U) V =
      omegaHaarCompletion_pair p (omegaHaarCompletion_reflection p a U)
        (omegaHaarSpectralComplex p a d r (omegaHaarCompletion_reflection p a V))
    unfold omegaHaarSpectralComplex
    rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_reflection_selfAdjoint, r161Reflection_commutator_conj,
      omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_commutator_skew]

#check @run3SectorConjugation
#print axioms run3SectorConjugation

end LocalStar.Rootless
