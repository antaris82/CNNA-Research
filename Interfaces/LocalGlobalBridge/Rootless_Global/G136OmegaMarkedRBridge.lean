import Rootless_Global.G133OmegaMarkedStarEnergy
import LocalStar.Operators

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

/-- A chosen finite labelled chart of an arbitrary primitive Ω outward star.
The map label -> primitive child direction is explicit; no canonical
finite arity is silently attached to Ω. -/
def omegaMarkedRChart {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (U : OmegaNode TreeN.zero → QStar) : LV b → QStar
  | LV.center => U v
  | LV.leaf i => U (omegaStep TreeN.zero v (label i))

/-- The Ω-edge cost along one chosen primitive direction equals the
squared chart voltage difference; orientation drops out only after squaring. -/
theorem omegaMarkedRChart_edgeCost {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (U : OmegaNode TreeN.zero → QStar) (i : Child b) :
    (omegaMarkedRChart v label U (LV.leaf i) +
      -omegaMarkedRChart v label U LV.center) *
      (omegaMarkedRChart v label U (LV.leaf i) +
      -omegaMarkedRChart v label U LV.center) =
      omegaEdgeCost TreeN.zero U (v, label i) := by
  change (U (omegaStep TreeN.zero v (label i)) + -U v) *
    (U (omegaStep TreeN.zero v (label i)) + -U v) =
      (U v + -U (omegaStep TreeN.zero v (label i))) *
      (U v + -U (omegaStep TreeN.zero v (label i)))
  have h : U (omegaStep TreeN.zero v (label i)) + -U v =
    -(U v + -U (omegaStep TreeN.zero v (label i))) := by
    rw [neg_sub_eq]
  rw [h, neg_mul_neg]

/-- **H2/H3 core comparison**. The actual primitive Ω selected edge energy
is exactly the quadratic form of the LocalStar center-retained R matrix,
for every chosen finite chart and every Ω-potential. -/
theorem omegaMarkedR_quadratic_eq_primitive {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (A : Child b → Bool) (U : OmegaNode TreeN.zero → QStar) :
    pair (omegaMarkedRChart v label U)
      (act (respR A) (omegaMarkedRChart v label U)) =
      sumC b (fun i => ind (A i) * omegaEdgeCost TreeN.zero U (v, label i)) := by
  rw [quad_respR]
  exact sumC_congr fun i => by
    rw [omegaMarkedRChart_edgeCost v label U i]

end Rootless
end LocalStar
