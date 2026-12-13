import Rootless_Global.G332NestedRealStrongIntegration
import Rootless_Global.G295OneEdgeExactGlobalEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Entirely edge-based sample energies of a (possibly infinite) real family.
    Unlike a claimed infinite sum, this set requires only finite sums. -/
def OmegaRealEdgeSquareSampleSet
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (x : TreeR QStar) : Prop :=
  ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
    x = SComplex.sumRL F (fun e => g e * g e)

/-- Exact isometry on every finite probe, even when the global primitive
    gradient is supported on infinitely many edges. -/
theorem omegaNestedRealIntegratedLimit_energyOn
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaNestedRealIntegratedLimit a D C).potential F =
      SComplex.sumRL F (fun e => D.value e * D.value e) := by
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_congr
  intro e _
  unfold omegaRealEdgeCost
  rw [omegaNestedRealIntegratedLimit_edge a D C e]

/-- This is not a mere isometry estimate: *all* finite energy samples of the
    constructed global potential equal the samples of the input l2-family. -/
theorem omegaNestedRealIntegratedLimit_sampleSet_eq
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) :
    OmegaRealSampleEnergySet (omegaNestedRealIntegratedLimit a D C).potential =
      OmegaRealEdgeSquareSampleSet D.value := by
  funext x
  apply propext
  constructor
  · intro hx
    obtain ⟨F, hF, hx⟩ := hx
    exact ⟨F, hF, hx.trans (omegaNestedRealIntegratedLimit_energyOn a D C F)⟩
  · intro hx
    obtain ⟨F, hF, hx⟩ := hx
    exact ⟨F, hF, hx.trans (omegaNestedRealIntegratedLimit_energyOn a D C F).symm⟩

/-- The global energy supremum exists with a given value iff the same value
    is the LUB of the actual primitive edge square samples.  This statement
    does not manufacture a supremum from a non-constructive boundedness fact. -/
theorem omegaNestedRealIntegratedLimit_energyLUB_iff
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) (E : TreeR QStar) :
    TreeR.IsLUB
      (OmegaRealSampleEnergySet (omegaNestedRealIntegratedLimit a D C).potential) E ↔
    TreeR.IsLUB (OmegaRealEdgeSquareSampleSet D.value) E := by
  rw [omegaNestedRealIntegratedLimit_sampleSet_eq a D C]

/-- A certified edge energy supremum transfers to the actual constructed
    infinite pinned Omega potential without a separate spectral assumption. -/
theorem omegaNestedRealIntegratedLimit_energyLUB
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) (E : TreeR QStar)
    (h : TreeR.IsLUB (OmegaRealEdgeSquareSampleSet D.value) E) :
    TreeR.IsLUB
      (OmegaRealSampleEnergySet (omegaNestedRealIntegratedLimit a D C).potential) E :=
  (omegaNestedRealIntegratedLimit_energyLUB_iff a D C E).mpr h

end Rootless
end LocalStar
