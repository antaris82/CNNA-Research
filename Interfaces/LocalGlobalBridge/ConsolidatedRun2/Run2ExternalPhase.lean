import Rootless_Global.G681HaarExternalPhaseInverse
import Rootless_Global.G675HaarMixtureDilationAndSymmetry

open CSR CRing TField TOField

namespace LocalStar.Rootless.Run2

theorem phaseRealInputs_directPair (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U) = P U)
    (q : r173RotationCoord) (hq : r173RotationUnit q) (U V : R174Vector p) :
    r179DirectPair p (r179PhaseReal p P q U, r179PhaseImag p P q U)
      (r179PhaseReal p P q V, r179PhaseImag p P q V) =
      omegaHaarCompletion_pair p U V := by
  unfold r179DirectPair
  rw [r179Phase_pullback_real p P hP hi q U V, r179Phase_imag_pair p P hP hi q U V]
  let g := omegaHaarCompletion_pair p U V
  let h := omegaHaarCompletion_pair p U (P V)
  change (g + -h + (q.1*q.1)*h) + (q.2*q.2)*h = g
  change q.1*q.1 + q.2*q.2 = 𝟙 at hq
  calc
    (g + -h + (q.1*q.1)*h) + (q.2*q.2)*h =
        (g + -h) + ((q.1*q.1)*h + (q.2*q.2)*h) := add_assoc _ _ _
    _ = (g + -h) + (q.1*q.1 + q.2*q.2)*h := by rw [right_distrib]
    _ = (g + -h) + h := by rw [hq, one_mul]
    _ = g := by rw [add_assoc, neg_add_cancel, add_zero]

end LocalStar.Rootless.Run2

#print axioms LocalStar.Rootless.Run2.phaseRealInputs_directPair
