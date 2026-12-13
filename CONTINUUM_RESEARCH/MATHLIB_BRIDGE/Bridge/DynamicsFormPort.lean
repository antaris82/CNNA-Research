import Bridge.ScalarChartPort
import Dynamics.NullSectorTask01.Basic

namespace CNNAComparison
open LocalStar LocalStar.Rootless Energy CSR CRing TField TOField
noncomputable section

theorem dynamics_actual_marked_form (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x : R175Coordinates) :
    realValue (r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
        (r175Embed o (p3fFrame4 o b c ρ) x) (r175Embed o (p3fFrame4 o b c ρ) x)) =
      NullSectorTask01.Q4 (frameEquiv x) := by
  rw [frame_signed]
  unfold signed NullSectorTask01.Q4
  ring

end
end CNNAComparison

#print axioms CNNAComparison.dynamics_actual_marked_form
