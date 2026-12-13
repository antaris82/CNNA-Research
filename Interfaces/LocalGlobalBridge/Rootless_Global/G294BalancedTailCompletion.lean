import Rootless_Global.G293DominatedCutTails
import Rootless_Global.G272BalancedAmplitudeBounds
import Rootless_Global.G280CertifiedCutCompletion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaBalancedSideTailModulus (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (B : QStar) : TreeN → TreeN :=
  omegaDominatedTailModulus (omegaMatchedSideTailModulus b z label hl 𝟙) B

theorem omegaBalancedSide_tail_modulus (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (B : QStar)
    (hB : ∀ c, amplitude c * amplitude c ≤ B) :
    OmegaPrimitiveCutTailMod
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
        (TreeN.succ (TreeN.succ b)))
      (omegaBalancedSideTailModulus b z label hl B) := by
  have hBn : (𝟘 : QStar) ≤ B := le_trans (mul_self_nonneg (amplitude TreeN.zero)) (hB TreeN.zero)
  apply omegaPrimitiveCutTailMod_dominated
    (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
    (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙)
    (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
      (TreeN.succ (TreeN.succ b)))
    (omegaMatchedSideTailModulus b z label hl 𝟙)
    (omegaMatchedSide_tail_modulus b z label hl 𝟙) B hBn
  intro e
  exact omegaBalancedSide_edge_cost_le_scaled (TreeN.succ b) z label amplitude B hB e

def omegaBalancedSideCertifiedCut (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (B : QStar)
    (hB : ∀ c, amplitude c * amplitude c ≤ B) :
    OmegaCertifiedCut (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) where
  cuts := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
    (TreeN.succ (TreeN.succ b))
  nodup := omegaSectorEdgeCut_nodup _ _ _
  nested := omegaSectorEdgeCut_nested _ _ _
  modulus := omegaBalancedSideTailModulus b z label hl B
  tail := omegaBalancedSide_tail_modulus b z label hl amplitude B hB

theorem omegaBalancedSide_certified_limit (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (B : QStar)
    (hB : ∀ c, amplitude c * amplitude c ≤ B) (a : OmegaNode TreeN.zero) :
    omegaCertifiedCutLimit a (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaBalancedSideCertifiedCut b z label hl amplitude B hB) =
    omegaPinnedRationalPotential a (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      ⟨_, omegaBalancedSide_global_energy_scaled b z label hl amplitude B hB
        (le_trans (mul_self_nonneg (amplitude TreeN.zero)) (hB TreeN.zero))⟩ := by
  exact omegaCertifiedCutLimit_identified a _ _ _

theorem omegaBalancedSide_strong_free_response_approximation
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (B : QStar)
    (hB : ∀ c, amplitude c * amplitude c ≤ B)
    (anchor : OmegaNode TreeN.zero) (k n : TreeN)
    (hn : TreeN.PathLE (omegaBalancedSideTailModulus b z label hl B k) n) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
            (TreeN.succ (TreeN.succ b)) n)
          (omegaBalancedSidePotential (TreeN.succ b) z label amplitude))
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
            (TreeN.succ (TreeN.succ b)) n)
          (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)) E ∧
      omegaEnergyBound TreeN.zero
        (fun v => omegaBalancedSidePotential (TreeN.succ b) z label amplitude v +
          -omegaFiniteCutTruncation anchor
            (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
              (TreeN.succ (TreeN.succ b)) n)
            (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) v)
        (eps (K := QStar) k) := by
  apply omegaCutTailMod_freeResponse_strong_approximation anchor _ _
    (omegaSectorEdgeCut_nodup _ _ _) (omegaSectorEdgeCut_nested _ _ _)
    (omegaBalancedSideTailModulus b z label hl B)
    (omegaBalancedSide_tail_modulus b z label hl amplitude B hB) k n hn

end Rootless
end LocalStar
