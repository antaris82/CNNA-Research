import Rootless_Global.G495HaarGlobalDirichlet

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealSectorBoundary_eq_of_sameLeaves (q : TreeN) (root : OmegaNode TreeN.zero)
    (U V W : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN)
    (h : ∀ w, InL w (omegaSectorWords q n) → V (omegaSelectedWordNode TreeN.zero root w) = W (omegaSelectedWordNode TreeN.zero root w)) :
    omegaRealSectorBoundary q root U V n = omegaRealSectorBoundary q root U W n := by
  unfold omegaRealSectorBoundary
  apply SComplex.sumRL_congr
  intro w hw
  rw [h w hw]

theorem omegaRealSectorBoundary_zero_of_zeroLeaves (q : TreeN) (root : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN)
    (h : ∀ w, InL w (omegaSectorWords q n) → V (omegaSelectedWordNode TreeN.zero root w) = 𝟘) :
    omegaRealSectorBoundary q root U V n = 𝟘 := by
  unfold omegaRealSectorBoundary
  apply SComplex.sumRL_eq_zero
  intro w hw
  rw [h w hw,mul_zero]

theorem omegaRealSector_cut_cross_eq_boundaryFlux (b : TreeN) (root : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → TreeR QStar) (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b))
    (hroot : omegaRealIncomingDrop U root = 𝟘) (n : TreeN) :
    omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) U V =
      -omegaRealSectorBoundary (TreeN.succ b) root U V n := by
  rw [omegaRealSector_cut_green b root U V hK n,hroot,zero_mul,zero_add]

theorem omegaRealSector_cut_fixedLeaves_exact (b : TreeN) (root : OmegaNode TreeN.zero)
    (U W : OmegaNode TreeN.zero → TreeR QStar) (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b))
    (hroot : omegaRealIncomingDrop U root = 𝟘) (n : TreeN)
    (hW : ∀ w, InL w (omegaSectorWords (TreeN.succ b) n) → W (omegaSelectedWordNode TreeN.zero root w) = U (omegaSelectedWordNode TreeN.zero root w)) :
    omegaRealEnergyOn W (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) =
      omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) +
      omegaRealEnergyOn (fun v => W v + -U v) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) := by
  let V := fun v => W v + -U v
  let F := omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n
  have hV : ∀ w, InL w (omegaSectorWords (TreeN.succ b) n) → V (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
    intro w hw
    dsimp only [V]
    rw [hW w hw,add_neg_cancel]
  have hz : omegaRealPrimitiveCross F U V = 𝟘 := by
    change omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) U V = 𝟘
    rw [omegaRealSector_cut_cross_eq_boundaryFlux b root U V hK hroot n,
      omegaRealSectorBoundary_zero_of_zeroLeaves _ root U V n hV,neg_zero]
  have he : (fun v => U v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (U v) (W v),add_assoc,add_neg_cancel,add_zero]
  calc
    omegaRealEnergyOn W F = omegaRealEnergyOn (fun v => U v + V v) F := by rw [he]
    _ = omegaRealEnergyOn U F + omegaRealEnergyOn V F := by
      rw [omegaRealEnergyOn_polarize F U V,hz,mul_zero,add_zero]

theorem omegaRealSector_cut_fixedLeaves_minimum (b : TreeN) (root : OmegaNode TreeN.zero)
    (U W : OmegaNode TreeN.zero → TreeR QStar) (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b))
    (hroot : omegaRealIncomingDrop U root = 𝟘) (n : TreeN)
    (hW : ∀ w, InL w (omegaSectorWords (TreeN.succ b) n) → W (omegaSelectedWordNode TreeN.zero root w) = U (omegaSelectedWordNode TreeN.zero root w)) :
    omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) ≤
      omegaRealEnergyOn W (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) := by
  rw [omegaRealSector_cut_fixedLeaves_exact b root U W hK hroot n hW]
  have hh := TreeR.add_le_add_left (omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n))
    (omegaRealEnergyOn_nonneg (fun v => W v + -U v) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n))
  rw [add_zero] at hh
  exact hh

end Rootless
end LocalStar
