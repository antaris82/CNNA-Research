import Rootless_Global.G295OneEdgeExactGlobalEnergy
import Rootless_Global.G269SectorTailBound

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaMatchedSide_total_le_cut_add_eps
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (k : TreeN) :
    omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude ≤
      omegaEnergyOn TreeN.zero (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
          (TreeN.succ (TreeN.succ b)) (omegaMatchedSideTailModulus b z label hl amplitude k)) +
        eps (K := QStar) k := by
  have h := omegaMatchedSide_geometric_le_eps b z label hl amplitude k
  rw [← omegaMatchedSide_cut_exact_residual] at h
  have hh := add_le_add_right
    (omegaEnergyOn TreeN.zero (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
        (TreeN.succ (TreeN.succ b)) (omegaMatchedSideTailModulus b z label hl amplitude k))) h
  rw [add_assoc, neg_add_cancel, add_zero, add_comm (eps (K := QStar) k)] at hh
  exact hh

theorem omegaMatchedSide_exact_global_energy
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (a : OmegaNode TreeN.zero) :
    TreeR.IsLUB
      (OmegaRealSampleEnergySet
        (omegaPinnedRationalPotential a (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
          ⟨_, omegaMatchedSide_global_energy_bound b z label hl amplitude⟩).potential)
      (TreeR.ofQ (omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude)) := by
  constructor
  · intro x hx
    obtain ⟨F, hF, rfl⟩ := hx
    change omegaRealEnergyOn
      (fun v => TreeR.ofQ (omegaMatchedSidePotential (TreeN.succ b) z label amplitude v) +
        -TreeR.ofQ (omegaMatchedSidePotential (TreeN.succ b) z label amplitude a)) F ≤ _
    rw [omegaRealEnergyOn_shift, omegaRealEnergyOn_ofQ]
    exact TreeR.ofQ_le_ofQ (omegaMatchedSide_global_energy_bound b z label hl amplitude F hF)
  · intro y hy
    apply TreeR.le_of_forall_le_add_eps
    intro k
    let F := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
      (TreeN.succ (TreeN.succ b)) (omegaMatchedSideTailModulus b z label hl amplitude k)
    have hsample : TreeR.ofQ (omegaEnergyOn TreeN.zero
        (omegaMatchedSidePotential (TreeN.succ b) z label amplitude) F) ≤ y := by
      apply hy
      refine ⟨F, omegaSectorEdgeCut_nodup _ _ _ _, ?_⟩
      change TreeR.ofQ (omegaEnergyOn TreeN.zero
        (omegaMatchedSidePotential (TreeN.succ b) z label amplitude) F) =
        omegaRealEnergyOn (fun v => TreeR.ofQ
          (omegaMatchedSidePotential (TreeN.succ b) z label amplitude v) +
            -TreeR.ofQ (omegaMatchedSidePotential (TreeN.succ b) z label amplitude a)) F
      rw [omegaRealEnergyOn_shift, omegaRealEnergyOn_ofQ]
    have hbound := TreeR.ofQ_le_ofQ (omegaMatchedSide_total_le_cut_add_eps b z label hl amplitude k)
    rw [TreeR.ofQ_add] at hbound
    exact TreeR.le_trans hbound (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k)) hsample)

end Rootless
end LocalStar
