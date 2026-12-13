import Rootless_Global.G288SqrtFiveEnergyCauchy
import TreeAnalysis.SupremumScope

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaRealSampleEnergySet (V : OmegaNode TreeN.zero → TreeR QStar)
    (x : TreeR QStar) : Prop :=
  ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧ x = omegaRealEnergyOn V F

theorem omegaOneEdgeReal_energy_upper (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (omegaOneEdgeReal v c α).potential F ≤ α * α := by
  unfold omegaOneEdgeReal
  rw [omegaPinnedRealScale_energyOn]
  change (α * α) * omegaRealEnergyOn
    (fun w => TreeR.ofQ (omegaOneEdgeUnit v c w) +
      -TreeR.ofQ (omegaOneEdgeUnit v c v)) F ≤ α * α
  rw [omegaRealEnergyOn_shift, omegaRealEnergyOn_ofQ]
  have h := TreeR.ofQ_le_ofQ (omegaOneEdgeUnit_energy_one v c F hF)
  rw [TreeR.ofQ_one] at h
  have hmul := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg α) h
  rw [mul_one] at hmul
  exact hmul

theorem omegaOneEdgeReal_energy_attained (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) :
    omegaRealEnergyOn (omegaOneEdgeReal v c α).potential [(v, c)] = α * α := by
  rw [omegaRealEnergyOn_singleton]
  unfold omegaRealEdgeCost
  rw [omegaOneEdgeReal_drop, neg_mul_neg]

theorem omegaOneEdgeReal_energy_isLUB (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaOneEdgeReal v c α).potential) (α * α) := by
  constructor
  · intro x hx
    obtain ⟨F, hF, rfl⟩ := hx
    exact omegaOneEdgeReal_energy_upper v c α F hF
  · intro y hy
    apply hy
    refine ⟨[(v, c)], ⟨fun h => h, trivial⟩, ?_⟩
    exact (omegaOneEdgeReal_energy_attained v c α).symm

theorem omegaSqrtFiveEdge_energy_isLUB (v : OmegaNode TreeN.zero) (c : TreeN) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaSqrtFiveEdge v c).potential)
      (TreeR.ofQ FiveSq.fiveQ) := by
  change TreeR.IsLUB (OmegaRealSampleEnergySet (omegaOneEdgeReal v c omegaSqrtFiveReal).potential)
    (TreeR.ofQ FiveSq.fiveQ)
  rw [← omegaSqrtFiveReal_square]
  exact omegaOneEdgeReal_energy_isLUB v c omegaSqrtFiveReal

end Rootless
end LocalStar
