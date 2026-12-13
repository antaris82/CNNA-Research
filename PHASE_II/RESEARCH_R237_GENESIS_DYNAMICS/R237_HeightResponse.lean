import LocalStar.FiveNonSquare
import TreeAnalysis.FoundationsClosure
import Rootless_Global.G565HaarResponseIteration
import Rootless_Global.G637HaarRotationCoordinates
import ConsolidatedR96.P55Closed
import Rootless_Global.G568HaarResponseCovariance
import Rootless_Ends.H1cForwardSeparation
import Rootless_Global.G0tPrimitiveEdgeCut
import Rootless_Global.G569HaarAngleCompression
import LocalStar.PolyIdentity
import Rootless_Global.G590HaarConcreteNormalizerBridge
import Rootless_Global.G420IntrinsicShiftedHaarMode
import Rootless_Global.G573HaarAngleSpectralDefect
import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import Rootless_Global.G615HaarPolarFrameTransport
import Rootless_Global.G572HaarSpectralCliffordPlane
import ConsolidatedRun2.B05DoubledResponseAction
import Rootless_Global.G604MarkedShellRationalRotor
import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G735GreenMedianReconstruction
import Rootless_Global.G440SelectedConeLaminarity
import Rootless_Global.G249ResponseClockVersusHeight
import Rootless_Global.G581HaarReflectionTwistedPair
import ConsolidatedR84.SqrtTotal
import Rootless_Global.G457HaarCommonCutDtN
import LocalStar.NormalFormCompatibility

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r237_cert_height_left : polyCheck ((((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.var TreeN.zero)))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) ((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r237_alg_height_left (a u d : TreeZ) : (a+u)+(-a)+(-d) = u+(-d) :=
  polyCheck_sound (ρ := lookup [a,u,d]) r237_cert_height_left

private theorem r237_cert_height_right : polyCheck ((((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var TreeN.zero)))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) ((PE.var (TreeN.succ TreeN.zero))+(-(PE.var TreeN.zero))) = true := by decide +kernel
private theorem r237_alg_height_right (a b d : TreeZ) : (b+d)+(-a)+(-d) = b+(-a) :=
  polyCheck_sound (ρ := lookup [a,b,d]) r237_cert_height_right

private theorem r237_cert_clock_defect : polyCheck ((((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero))))*((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero)))))+(-(((PE.var (TreeN.succ TreeN.zero))+(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))+(PE.var TreeN.zero))))) (-((((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero)))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))))) = true := by decide +kernel
private theorem r237_alg_clock_defect (u d : TreeZ) : (u+(-d))*(u+(-d))+(-((d+u)*(d+u))) = -((d*u+d*u)+(d*u+d*u)) :=
  polyCheck_sound (ρ := lookup [u,d]) r237_cert_clock_defect

theorem r237_height_interval (x y : OmegaNode TreeN.zero) :
    omegaHeight TreeN.zero y + -omegaHeight TreeN.zero x =
      TreeZ.ofN (omegaUpSteps x y) + -TreeZ.ofN (omegaDownSteps x y) := by
  have h := congrArg (fun t : TreeZ => t + -omegaHeight TreeN.zero x + -TreeZ.ofN (omegaDownSteps x y))
    (omegaHeight_steps x y)
  exact (r237_alg_height_right _ _ _).symm.trans (h.symm.trans (r237_alg_height_left _ _ _))

theorem r237_height_response_square_defect (x y : OmegaNode TreeN.zero) :
    let H := omegaHeight TreeN.zero y + -omegaHeight TreeN.zero x
    let R := TreeZ.ofN (omegaComputedDistance x y)
    let D := TreeZ.ofN (omegaDownSteps x y)
    let U := TreeZ.ofN (omegaUpSteps x y)
    H*H + -(R*R) = -((D*U+D*U)+(D*U+D*U)) := by
  dsimp only
  rw [r237_height_interval,omegaResponseClock_steps,TreeZ.ofN_add]
  exact r237_alg_clock_defect _ _

end LocalStar.Rootless
