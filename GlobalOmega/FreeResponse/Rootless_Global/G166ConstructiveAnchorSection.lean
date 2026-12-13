import Rootless_Global.G148OmegaRelativeLinearCarrier
import Rootless_Global.G139OmegaQuotientRefinement

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A fully explicit representative of a relative terminal trace: subtract
one terminal anchor potential, then extend by zero off the terminal list.
This is a coordinate section, not an ontically distinguished ground. -/
def omegaAnchorNormalizeTrace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) : QStar :=
  if memB v vs then g v + -g anchor else 𝟘

/-- Terminal gauge transformations cancel in the chosen-anchor section.
The anchor must be present in the terminal list. -/
theorem omegaAnchorNormalizeTrace_gauge
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar)
    (hgh : OmegaTraceGaugeEq vs g h) :
    omegaAnchorNormalizeTrace anchor vs g =
      omegaAnchorNormalizeTrace anchor vs h := by
  obtain ⟨a, hshift⟩ := hgh
  funext v
  cases hb : memB v vs with
  | false =>
      simp only [omegaAnchorNormalizeTrace, hb]
      rfl
  | true =>
      have hv : InL v vs := (memB_iff v vs).mp hb
      simp only [omegaAnchorNormalizeTrace, hb, hshift v hv,
        hshift anchor ha, neg_add]
      rw [add_add_add_comm, add_neg_cancel, add_zero]

/-- Constructive representative map on the actual `Quot` carrier.
No excluded middle or `Classical.choice` selects a representative. -/
def omegaRelativeAnchorSection
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) :
    OmegaRelativeBoundary vs → (OmegaNode TreeN.zero → QStar) :=
  Quot.lift
    (fun g => omegaAnchorNormalizeTrace anchor vs g)
    (by
      intro g h hgh
      exact omegaAnchorNormalizeTrace_gauge anchor vs ha g h hgh)

/-- Evaluation on any given class computes the explicit normalization. -/
theorem omegaRelativeAnchorSection_class
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaRelativeAnchorSection anchor vs ha (omegaRelativeBoundaryClass vs g) =
      omegaAnchorNormalizeTrace anchor vs g := rfl

/-- The section is a right inverse of quotient projection for all finite
terminal trace classes, including the one-terminal zero-dimensional case. -/
theorem omegaRelativeAnchorSection_right_inverse
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeBoundaryClass vs
      (omegaRelativeAnchorSection anchor vs ha x) = x := by
  induction x using Quot.ind with
  | _ g =>
      change omegaRelativeBoundaryClass vs
        (omegaAnchorNormalizeTrace anchor vs g) =
          omegaRelativeBoundaryClass vs g
      apply omegaRelativeBoundary_gauge_sound
      refine ⟨-g anchor, ?_⟩
      intro v hv
      change omegaAnchorNormalizeTrace anchor vs g v = g v + -g anchor
      unfold omegaAnchorNormalizeTrace
      rw [memB_true hv]
      rfl

/-- The chosen anchor is mapped to the additive zero, while the primitive
height and the original global potential remain unchanged. -/
theorem omegaRelativeAnchorSection_anchor_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeAnchorSection anchor vs ha x anchor = 𝟘 := by
  induction x using Quot.ind with
  | _ g =>
      change omegaAnchorNormalizeTrace anchor vs g anchor = 𝟘
      unfold omegaAnchorNormalizeTrace
      rw [memB_true ha, add_neg_cancel]
      rfl

/-- The section vanishes off the designated terminal list. -/
theorem omegaRelativeAnchorSection_outside_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs)
    (v : OmegaNode TreeN.zero) (hv : ¬ InL v vs) :
    omegaRelativeAnchorSection anchor vs ha x v = 𝟘 := by
  induction x using Quot.ind with
  | _ g =>
      change omegaAnchorNormalizeTrace anchor vs g v = 𝟘
      unfold omegaAnchorNormalizeTrace
      rw [memB_false hv]
      rfl

end Rootless
end LocalStar
