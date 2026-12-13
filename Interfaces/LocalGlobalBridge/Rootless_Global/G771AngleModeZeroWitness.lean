import Rootless_Global.G570HaarAngleEigenplane
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G557HaarCompletionModuleLaws

/-!
# G771 (Kandidat): der Nullvektor erfüllt jeden Winkel-Eigenmodus

`OmegaHaarAngleMode p a d l U` ist für `U = 0` und jedes `l` erfüllt.
Die Hypothese ist also bewohnt, aber nur degeneriert. Eine Schließung von P55
muss deshalb `U ≠ 0` (wie in `r163BinaryComplex_square`, wo der konkrete
nichtverschwindende G575-Zeuge verwendet wird) ausdrücklich verlangen.
-/

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem r42AngleMode_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) :
    OmegaHaarAngleMode p a d l (omegaHaarCompletion_zero p) := by
  refine ⟨omegaHaarCompletion_reminimize_zero p a, ?_⟩
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_zero, omegaHaarCompletion_reminimize_zero,
    omegaHaarCompletion_reminimize_zero, omegaHaarCompletion_scale_zeroVector]

end Rootless
end LocalStar
