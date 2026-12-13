import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion

set_option maxHeartbeats 10000000

-- R238C: the ternary reflection and the ternary Lorentz form are obtained from the
-- binary ones by one response step.
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

abbrev r238CLprime (o : OmegaNode TreeN.zero) :=
  omegaHaarCompletion_reflection o (omegaHaarWitnessTernaryIndex o)

theorem r238C_L_T (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r237L o (r234T o X) = r238CLprime o X := by
  unfold r237L r234T r238CLprime omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_involution]

theorem r238C_Tinv_L (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r234Reverse o (r237L o X) = r238CLprime o X := by
  unfold r237L r234Reverse r238CLprime omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_involution]

theorem r238C_ternary_form (o : OmegaNode TreeN.zero) (X Y : R174Vector o) :
    r161TwistedPair o (omegaHaarWitnessTernaryIndex o) X Y = r237g o X (r234T o Y) := by
  unfold r237g r161TwistedPair
  rw [show omegaHaarCompletion_reflection o (omegaHaarWitnessBinaryIndex o) (r234T o Y) =
    r238CLprime o Y from r238C_L_T o Y]

end LocalStar.Rootless
