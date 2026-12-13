import Rootless_Global.G12FiniteMin

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- This version fixes the additive gauge explicitly. In G12 the anchor appears
-- in the proof, but not in the conclusion.

theorem omegaGradientCutCoordinates_reconstruct_at
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hSupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (anchor : OmegaNode TreeN.zero) :
    U = omegaFiniteCutSum
      (U anchor +
        -omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates U F) anchor)
      (omegaGradientCutCoordinates U F) := by
  obtain ⟨a, hEq⟩ :=
    omegaGradientCutCoordinates_reconstruct U F hF hSupport anchor
  let W := omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates U F)
  have ha : U anchor = a + W anchor := by
    have hh := congrFun hEq anchor
    change U anchor = a + sumL (omegaGradientCutCoordinates U F)
      (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 anchor) at hh
    change U anchor = a + (𝟘 + sumL (omegaGradientCutCoordinates U F)
      (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 anchor))
    rw [zero_add]
    exact hh
  have hx : U anchor + -W anchor = a := by
    rw [ha, add_assoc, add_neg_cancel, add_zero]
  change U = omegaFiniteCutSum (U anchor + -W anchor)
    (omegaGradientCutCoordinates U F)
  rw [hx]
  exact hEq

end Rootless
end LocalStar
