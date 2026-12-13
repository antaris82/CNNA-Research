import Rootless_Global.G70FiniteOrthogonality
import Rootless_Global.G71AffineEnergyPositivity
import Rootless_Global.G0zPrimitiveCarrierMinimum

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteCrossEnergy_add_scaled_left
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (U V W : OmegaNode axis → QStar) (a : QStar) :
    omegaFiniteCrossEnergy axis F (fun x => U x + a * V x) W =
      omegaFiniteCrossEnergy axis F U W + a * omegaFiniteCrossEnergy axis F V W := by
  unfold omegaFiniteCrossEnergy
  calc
    sumL F (fun e =>
        omegaEdgeDrop axis (fun x => U x + a * V x) e * omegaEdgeDrop axis W e) =
      sumL F (fun e =>
        omegaEdgeDrop axis U e * omegaEdgeDrop axis W e +
          a * (omegaEdgeDrop axis V e * omegaEdgeDrop axis W e)) := by
      apply sumL_congr
      intro e _
      rw [omegaEdgeDrop_add_scaled, right_distrib, mul_assoc]
    _ = sumL F (fun e => omegaEdgeDrop axis U e * omegaEdgeDrop axis W e) +
        a * sumL F (fun e => omegaEdgeDrop axis V e * omegaEdgeDrop axis W e) := by
      rw [sumL_add, sumL_mul_left]

theorem omegaFiniteDirichletLeast_affine_of_orthogonal
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (g h U V : OmegaNode axis → QStar) (a : QStar)
    (htraceU : ∀ x, B x → U x = g x)
    (htraceV : ∀ x, B x → V x = h x)
    (horthU : ∀ W : OmegaNode axis → QStar,
      (∀ x, B x → W x = 𝟘) → omegaFiniteCrossEnergy axis F U W = 𝟘)
    (horthV : ∀ W : OmegaNode axis → QStar,
      (∀ x, B x → W x = 𝟘) → omegaFiniteCrossEnergy axis F V W = 𝟘) :
    omegaFiniteDirichletLeast axis F B
      (fun x => g x + a * h x) (fun x => U x + a * V x) := by
  apply omegaFiniteDirichletLeast_of_orthogonal
  · intro x hx
    rw [htraceU x hx, htraceV x hx]
  · intro W hzero
    rw [omegaFiniteCrossEnergy_add_scaled_left axis F U V W a,
      horthU W hzero, horthV W hzero, mul_zero, add_zero]

theorem omegaFiniteFreeResponse_affine_of_orthogonal
    (vs : List (OmegaNode TreeN.zero))
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (g h U V : OmegaNode TreeN.zero → QStar) (a : QStar)
    (htraceU : ∀ x, InL x vs → U x = g x)
    (htraceV : ∀ x, InL x vs → V x = h x)
    (horthU : ∀ W : OmegaNode TreeN.zero → QStar,
      (∀ x, InL x vs → W x = 𝟘) →
        omegaFiniteCrossEnergy TreeN.zero F U W = 𝟘)
    (horthV : ∀ W : OmegaNode TreeN.zero → QStar,
      (∀ x, InL x vs → W x = 𝟘) →
        omegaFiniteCrossEnergy TreeN.zero F V W = 𝟘)
    (hsupportU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (hsupportV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘) :
    OmegaFiniteFreeResponse vs (fun x => g x + a * h x)
      (fun x => U x + a * V x)
      (omegaEnergyOn TreeN.zero (fun x => U x + a * V x) F) := by
  apply omegaFiniteDirichletLeast_global_of_finite_support vs
    (fun x => g x + a * h x) (fun x => U x + a * V x) F hF
  · exact omegaFiniteDirichletLeast_affine_of_orthogonal TreeN.zero F
      (fun x => InL x vs) g h U V a htraceU htraceV horthU horthV
  · intro e he
    rw [omegaEdgeDrop_add_scaled, hsupportU e he, hsupportV e he,
      mul_zero, add_zero]

end Rootless
end LocalStar
