import Rootless_Global.G301CertifiedEnergyExchange
import Rootless_Global.G114IndependentFluxBilinearity
import Rootless_Global.G173ExecutableFiniteDtN
import Rootless_Global.G307BalancedPairGeometry
import Rootless_Global.G310SimplifiedSectorEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaCutSupportTerminals (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) : List (OmegaNode TreeN.zero) :=
  a :: omegaGradientSupportTerminals F

def omegaCutFiniteDtNEnergy (a : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) : QStar :=
  omegaIndependentBoundaryCurrentValue a (omegaCutSupportTerminals a F) (Or.inl rfl)
    (omegaFiniteCutTruncation a F U) (omegaFiniteCutTruncation a F U)

theorem omegaCutFiniteDtNEnergy_exact (a : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaCutFiniteDtNEnergy a U F = omegaEnergyOn TreeN.zero U F := by
  let W := omegaFiniteCutTruncation a F U
  let S := omegaGradientSupportTerminals F
  let E := omegaEnergyOn TreeN.zero W (FTree.dedupL F)
  have hresp : OmegaFiniteFreeResponse (omegaCutSupportTerminals a F) W W E := by
    have hs := omegaFiniteGradient_is_primitiveFreeResponse W F
      (omegaFiniteCutTruncation_drop_outside a F U)
    exact omegaIndependent_refinesTrace S (a :: S)
      (fun v hv => Or.inr hv) W W E hs
  have hvalue : omegaCutFiniteDtNEnergy a U F = E := by
    unfold omegaCutFiniteDtNEnergy
    exact omegaIndependentFlux_self_energy a (omegaCutSupportTerminals a F) (Or.inl rfl)
      W W E _ hresp (omegaIndependentBoundaryCurrentValue_correct a
        (omegaCutSupportTerminals a F) (Or.inl rfl) W W)
  rw [hvalue]
  change omegaEnergyOn TreeN.zero W (FTree.dedupL F) = omegaEnergyOn TreeN.zero U F
  have hsum : omegaEnergyOn TreeN.zero W (FTree.dedupL F) =
      omegaEnergyOn TreeN.zero W F := by
    unfold omegaEnergyOn
    exact sumL_perm (FTree.nodup_dedupL F) hF (FTree.mem_dedupL F)
      (omegaEdgeCost TreeN.zero W)
  rw [hsum, omegaFiniteCutTruncation_energyOn a F hF U]

theorem omegaCertifiedCutFiniteDtNEnergy_converges
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) :
    TreeR.ConvergesTo
      (fun k => TreeR.ofQ (omegaCutFiniteDtNEnergy a U (C.cuts (C.modulus k))))
      (omegaCertifiedCutEnergySupData U C).sup := by
  have hf : (fun k => TreeR.ofQ (omegaCutFiniteDtNEnergy a U (C.cuts (C.modulus k)))) =
      (fun k => TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts (C.modulus k)))) := by
    funext k
    rw [omegaCutFiniteDtNEnergy_exact a U _ (C.nodup _)]
  rw [hf]
  exact omegaCertifiedCutEnergy_samples_converge U C

theorem omegaBalancedSectorCutFiniteDtNEnergy_converges
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun k => TreeR.ofQ (omegaCutFiniteDtNEnergy a
        (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
        ((omegaBalancedSideDerivedCut b z label hl amplitude).cuts
          ((omegaBalancedSideDerivedCut b z label hl amplitude).modulus k))))
      (omegaBalancedSideEnergySupData b z label hl amplitude).sup :=
  omegaCertifiedCutFiniteDtNEnergy_converges a _
    (omegaBalancedSideDerivedCut b z label hl amplitude)

theorem omegaBalancedPairCutFiniteDtNEnergy_converges
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun k => TreeR.ofQ (omegaCutFiniteDtNEnergy a
        (fun v => omegaBalancedSidePotential (TreeN.succ b) z label A v +
          -omegaBalancedSidePotential (TreeN.succ b) z label B v)
        ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).cuts
          ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).modulus k))))
      (omegaBalancedSectorPairEnergy b z label hl A B) := by
  have h := omegaBalancedSectorCutFiniteDtNEnergy_converges b z label hl (fun c => A c + -B c) a
  have hf : (fun k => TreeR.ofQ (omegaCutFiniteDtNEnergy a
        (fun v => omegaBalancedSidePotential (TreeN.succ b) z label A v +
          -omegaBalancedSidePotential (TreeN.succ b) z label B v)
        ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).cuts
          ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).modulus k)))) =
      (fun k => TreeR.ofQ (omegaCutFiniteDtNEnergy a
        (omegaBalancedSidePotential (TreeN.succ b) z label (fun c => A c + -B c))
        ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).cuts
          ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).modulus k)))) := by
    funext k
    exact congrArg (fun U => TreeR.ofQ (omegaCutFiniteDtNEnergy a U
      ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).cuts
        ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).modulus k))))
      (omegaBalancedSidePotential_sub (TreeN.succ b) z label A B).symm
  rw [hf]
  exact h

theorem omegaBalancedPairCutFiniteDtNEnergy_converges_closed
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun k => TreeR.ofQ (omegaCutFiniteDtNEnergy a
        (fun v => omegaBalancedSidePotential (TreeN.succ b) z label A v +
          -omegaBalancedSidePotential (TreeN.succ b) z label B v)
        ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).cuts
          ((omegaBalancedSideDerivedCut b z label hl (fun c => A c + -B c)).modulus k))))
      (TreeR.ofQ (omegaBalancedAmplitudeNorm (TreeN.succ b) (fun c => A c + -B c) *
        (𝟙 + -inv (omegaNoteArity (TreeN.succ b))))) := by
  have h := omegaBalancedPairCutFiniteDtNEnergy_converges b z label hl A B a
  unfold omegaBalancedSectorPairEnergy at h
  rw [omegaBalancedSide_global_energy_simple] at h
  exact h

end Rootless
end LocalStar
