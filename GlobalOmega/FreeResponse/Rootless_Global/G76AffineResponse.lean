import Rootless_Global.G71AffineFiniteResponse
import Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence
import Rootless_Global.G73MinimalOrthogonality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteFreeResponse_affine_computedHull_of_orthogonal
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g h U V : OmegaNode TreeN.zero → QStar) (E D a : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs h V D)
    (horthU : ∀ W : OmegaNode TreeN.zero → QStar,
      (∀ x, InL x vs → W x = 𝟘) →
        omegaFiniteCrossEnergy TreeN.zero
          (omegaComputedTerminalHullEdges anchor vs) U W = 𝟘)
    (horthV : ∀ W : OmegaNode TreeN.zero → QStar,
      (∀ x, InL x vs → W x = 𝟘) →
        omegaFiniteCrossEnergy TreeN.zero
          (omegaComputedTerminalHullEdges anchor vs) V W = 𝟘) :
    OmegaFiniteFreeResponse vs (fun x => g x + a * h x)
      (fun x => U x + a * V x)
      (E + (a + a) * omegaFiniteCrossEnergy TreeN.zero
        (omegaComputedTerminalHullEdges anchor vs) U V + (a * a) * D) := by
  let F := omegaComputedTerminalHullEdges anchor vs
  have hsupportU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘 := by
    intro e he
    exact omegaFreeResponse_computedHull_exterior_zero anchor vs g U E hU e he
  have hsupportV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘 := by
    intro e he
    exact omegaFreeResponse_computedHull_exterior_zero anchor vs h V D hV e he
  have hAffine := omegaFiniteFreeResponse_affine_of_orthogonal vs F
    (omegaComputedTerminalHullEdges_nodup anchor vs) g h U V a
    hU.1 hV.1 horthU horthV hsupportU hsupportV
  have hUE : omegaEnergyOn TreeN.zero U F = E :=
    omegaFreeResponse_computedHull_saturates anchor vs g U E hU
  have hVE : omegaEnergyOn TreeN.zero V F = D :=
    omegaFreeResponse_computedHull_saturates anchor vs h V D hV
  have hEnergy : omegaEnergyOn TreeN.zero (fun x => U x + a * V x) F =
      E + (a + a) * omegaFiniteCrossEnergy TreeN.zero F U V + (a * a) * D := by
    calc
      omegaEnergyOn TreeN.zero (fun x => U x + a * V x) F =
          omegaEnergyOn TreeN.zero U F +
            (a + a) * omegaFiniteCrossEnergy TreeN.zero F U V +
              (a * a) * omegaEnergyOn TreeN.zero V F :=
        omegaEnergyOn_add_scaled TreeN.zero F U V a
      _ = E + (a + a) * omegaFiniteCrossEnergy TreeN.zero F U V + (a * a) * D := by
        rw [hUE, hVE]
  rw [hEnergy] at hAffine
  exact hAffine

theorem omegaFiniteFreeResponse_affine_computedHull
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g h U V : OmegaNode TreeN.zero → QStar) (E D a : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs h V D) :
    OmegaFiniteFreeResponse vs (fun x => g x + a * h x)
      (fun x => U x + a * V x)
      (E + (a + a) * omegaFiniteCrossEnergy TreeN.zero
        (omegaComputedTerminalHullEdges anchor vs) U V + (a * a) * D) := by
  apply omegaFiniteFreeResponse_affine_computedHull_of_orthogonal
    anchor vs g h U V E D a hU hV
  · intro W hW
    exact omegaFiniteFreeResponse_computedHull_orthogonal anchor vs g U E hU W hW
  · intro W hW
    exact omegaFiniteFreeResponse_computedHull_orthogonal anchor vs h V D hV W hW

end Rootless
end LocalStar
