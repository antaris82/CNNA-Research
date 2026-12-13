import Rootless_Global.G281CertifiedCutEnergyIsometry
import Rootless_Global.G0j49FiniteEdgeEnergyConvergence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaTrackedPair_drop_converges
    (T S : OmegaTrackedRationalEnergyData)
    (a : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop
        (fun v => (omegaTrackedRationalStage T a n).potential v +
          -(omegaTrackedRationalStage S a n).potential v) e)
      (omegaRealEdgeDrop
        (fun v => (omegaTrackedRationalLimit T a).potential v +
          -(omegaTrackedRationalLimit S a).potential v) e) := by
  have hT := omegaTrackedRationalLimit_edgewiseConverges T a e
  have hS := omegaTrackedRationalLimit_edgewiseConverges S a e
  have h := TreeR.converges_add hT (TreeR.converges_neg hS)
  have hf :
      (fun n => omegaRealEdgeDrop
        (fun v => (omegaTrackedRationalStage T a n).potential v +
          -(omegaTrackedRationalStage S a n).potential v) e) =
      (fun n => omegaRealEdgeDrop (omegaTrackedRationalStage T a n).potential e +
        -omegaRealEdgeDrop (omegaTrackedRationalStage S a n).potential e) := by
    funext n
    exact omegaRealEdgeDrop_sub _ _ e
  rw [hf, omegaRealEdgeDrop_sub]
  exact h

theorem omegaTrackedPair_cost_converges
    (T S : OmegaTrackedRationalEnergyData)
    (a : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => omegaRealEdgeCost
        (fun v => (omegaTrackedRationalStage T a n).potential v +
          -(omegaTrackedRationalStage S a n).potential v) e)
      (omegaRealEdgeCost
        (fun v => (omegaTrackedRationalLimit T a).potential v +
          -(omegaTrackedRationalLimit S a).potential v) e) := by
  have h := omegaTrackedPair_drop_converges T S a e
  exact TreeR.converges_mul h h

theorem omegaTrackedPair_energyOn_converges
    (T S : OmegaTrackedRationalEnergyData)
    (a : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun n => omegaRealEnergyOn
        (fun v => (omegaTrackedRationalStage T a n).potential v +
          -(omegaTrackedRationalStage S a n).potential v) F)
      (omegaRealEnergyOn
        (fun v => (omegaTrackedRationalLimit T a).potential v +
          -(omegaTrackedRationalLimit S a).potential v) F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo (fun _ : TreeN => (𝟘 : TreeR QStar)) 𝟘
      exact omegaRealConverges_constant 𝟘
  | cons e es ih =>
      exact TreeR.converges_add (omegaTrackedPair_cost_converges T S a e) ih

theorem omegaTrackedPair_rationalEnergyOn_converges
    (T S : OmegaTrackedRationalEnergyData)
    (a : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero
        (fun v => T.potential n v + -S.potential n v) F))
      (omegaRealEnergyOn
        (fun v => (omegaTrackedRationalLimit T a).potential v +
          -(omegaTrackedRationalLimit S a).potential v) F) := by
  have h := omegaTrackedPair_energyOn_converges T S a F
  have hf :
      (fun n => omegaRealEnergyOn
        (fun v => (omegaTrackedRationalStage T a n).potential v +
          -(omegaTrackedRationalStage S a n).potential v) F) =
      (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero
        (fun v => T.potential n v + -S.potential n v) F)) := by
    funext n
    exact omegaPinnedRational_difference_energyOn a (T.potential n)
      (S.potential n) (T.bounded n) (S.bounded n) F
  rw [hf] at h
  exact h

end Rootless
end LocalStar
