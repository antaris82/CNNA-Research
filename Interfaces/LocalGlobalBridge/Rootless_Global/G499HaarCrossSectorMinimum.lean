import Rootless_Global.G496HaarLiftParameterIndependence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b d : TreeN) (root other : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
variable (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
variable (x : Comp (omegaHaarFormNorm _ hq hp)) (y : Comp (omegaHaarFormNorm _ hr hs))
local notation "U" => omegaHaarRealLift b root hq hp z label hl x
local notation "W" => omegaHaarRealLift d other hr hs z label hl y
local notation "E" => omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)
local notation "M" => omegaHaarFormEnergyValue hr hs (omegaHaarFormBalanceProjection hr hs y)
local notation "fx" => omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)
local notation "fy" => omegaHaarFormEmbed hr hs (omegaHaarFormBalanceProjection hr hs y)

include hpos in
theorem omegaHaarRealLift_crossSector_trace_lower (ht : OmegaRealCylinderTraceOf hq root W fx)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    E + omegaRealEnergyOn (fun v => W v + -U v) F ≤ M := by
  exact omegaHaarRealLift_globalSameTrace_lower b root hq hp hpos z label hl x W ht M
    (fun G hG => (omegaHaarRealLift_energy_exact d other hr hs z label hl y).1 _ ⟨G,hG,rfl⟩) F hF

include hpos in
theorem omegaHaarRealLift_crossSector_trace_minimum (ht : OmegaRealCylinderTraceOf hq root W fx) : E ≤ M :=
  omegaHaarRealLift_globalSameTrace_minimum b root hq hp hpos z label hl x W ht M
    (fun G hG => (omegaHaarRealLift_energy_exact d other hr hs z label hl y).1 _ ⟨G,hG,rfl⟩)

include hpos in
theorem omegaHaarRealLift_crossSector_trace_unique (ht : OmegaRealCylinderTraceOf hq root W fx)
    (hEM : M ≤ E) : W = U :=
  omegaHaarRealLift_globalSameTrace_unique b root hq hp hpos z label hl x W ht
    (fun G hG => TreeR.le_trans ((omegaHaarRealLift_energy_exact d other hr hs z label hl y).1 _ ⟨G,hG,rfl⟩) hEM)

include hpos hposr in
theorem omegaHaarRealLift_crossSector_mutualTrace_iff : W = U ↔
    OmegaRealCylinderTraceOf hq root W fx ∧ OmegaRealCylinderTraceOf hr other U fy := by
  constructor
  · intro h
    constructor
    · rw [h]
      exact omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x
    · rw [← h]
      exact omegaHaarRealLift_trace_projected d other hr hs hposr z label hl y
  · intro h
    have hME : M ≤ E := omegaHaarRealLift_globalSameTrace_minimum d other hr hs hposr z label hl y U h.2 E
      (fun G hG => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨G,hG,rfl⟩)
    exact omegaHaarRealLift_globalSameTrace_unique b root hq hp hpos z label hl x W h.1
      (fun G hG => TreeR.le_trans ((omegaHaarRealLift_energy_exact d other hr hs z label hl y).1 _ ⟨G,hG,rfl⟩) hME)

end

end Rootless
end LocalStar
