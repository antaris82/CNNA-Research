import Rootless_Global.G147OmegaMarkedHaarEnergy
import Rootless_Global.G103InfiniteBranchMean

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Global finite primitive energy forces a sharp bound on every selected
finite Haar longitudinal coefficient. This is NOT an infinite Kirchhoff
sum, and does not identify the primitive height function with voltage. -/
theorem omegaMarkedHaarLongitudinal_energyBound
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (hcs : NodupL cs)
    (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E) :
    natCast (countL cs) *
      (omegaMarkedHaarLongitudinal v cs U *
        omegaMarkedHaarLongitudinal v cs U) ≤ E := by
  have h := omegaSiblingMeanDrop_energyBound
    v cs hne hcs U E hE
  unfold omegaMarkedHaarLongitudinal omegaHaarLongitudinal
  rw [omegaSquareDifference_symm
    (U v) (omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c)))] at h
  exact h

/-- Normalized bound, valid for any finite nonempty list of distinct
primitive Ω-children. It is the G103 bound interpreted as a Haar mode. -/
theorem omegaMarkedHaarLongitudinal_normalizedBound
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (hcs : NodupL cs)
    (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E) :
    omegaMarkedHaarLongitudinal v cs U *
      omegaMarkedHaarLongitudinal v cs U ≤
        inv (natCast (countL cs)) * E := by
  have h := omegaSiblingMeanDrop_normalizedEnergyBound
    v cs hne hcs U E hE
  unfold omegaMarkedHaarLongitudinal omegaHaarLongitudinal
  rw [omegaSquareDifference_symm
    (U v) (omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c)))] at h
  exact h

end Rootless
end LocalStar
