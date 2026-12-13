import Rootless_Global.G0j28ExactPrimitiveEnergy
import Rootless_Global.G112FiniteGradientFreeResponse
import Rootless_Global.G70FiniteOrthogonality
import Rootless_Global.G26PrimitiveGradientUniqueness
import Rootless_Global.G0yFiniteCutSuperposition

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaEdgeCoefficientCuts
    (F : List (OmegaOrientedEdge TreeN.zero))
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun e => (e, -c e)) F

theorem omegaEdgeCoefficientCuts_edges
    (F : List (OmegaOrientedEdge TreeN.zero))
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    mapL Prod.fst (omegaEdgeCoefficientCuts F c) = F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
    change e :: mapL Prod.fst (omegaEdgeCoefficientCuts es c) = e :: es
    rw [ih]

def omegaFiniteEdgeIntegral
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (c : OmegaOrientedEdge TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  let L := omegaEdgeCoefficientCuts F c
  omegaFiniteCutSum (-omegaFiniteCutSum 𝟘 L a) L

theorem omegaFiniteEdgeIntegral_anchor
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    omegaFiniteEdgeIntegral a F c a = 𝟘 := by
  let L := omegaEdgeCoefficientCuts F c
  let S := sumL L (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 a)
  have hS : omegaFiniteCutSum 𝟘 L a = S := by
    change 𝟘 + S = S
    exact zero_add _
  change -omegaFiniteCutSum 𝟘 L a + S = 𝟘
  rw [hS, add_comm, add_neg_cancel]

theorem omegaFiniteEdgeIntegral_drop_inside
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    omegaEdgeDrop TreeN.zero (omegaFiniteEdgeIntegral a F c) e = c e := by
  let L := omegaEdgeCoefficientCuts F c
  have hn : NodupL (mapL Prod.fst L) := by
    rw [omegaEdgeCoefficientCuts_edges]
    exact hF
  have hm : InL (e, -c e) L := inL_mapL (fun x => (x, -c x)) he
  change omegaEdgeDrop TreeN.zero
    (omegaFiniteCutSum (-omegaFiniteCutSum 𝟘 L a) L) e = c e
  rw [omegaFiniteCutSum_drop_unique _ L hn e (-c e) hm, neg_neg]

theorem omegaFiniteEdgeIntegral_drop_outside
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (c : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    omegaEdgeDrop TreeN.zero (omegaFiniteEdgeIntegral a F c) e = 𝟘 := by
  let L := omegaEdgeCoefficientCuts F c
  change omegaEdgeDrop TreeN.zero (omegaFiniteCutSum (-omegaFiniteCutSum 𝟘 L a) L) e = 𝟘
  apply omegaFiniteCutSum_noExterior
  rw [omegaEdgeCoefficientCuts_edges]
  exact he

theorem omegaFiniteEdgeIntegral_drops
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar)
    (hSupport : ∀ e, ¬ InL e F → c e = 𝟘)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaFiniteEdgeIntegral a F c) e = c e := by
  cases hb : memB e F with
  | true => exact omegaFiniteEdgeIntegral_drop_inside a F hF c e ((memB_iff e F).mp hb)
  | false =>
    have he : ¬ InL e F := (memB_false_iff e F).mp hb
    rw [omegaFiniteEdgeIntegral_drop_outside a F c e he, hSupport e he]

theorem omegaFiniteEdgeIntegral_unique
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar)
    (hSupport : ∀ e, ¬ InL e F → c e = 𝟘)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : U a = 𝟘)
    (hDrop : ∀ e, omegaEdgeDrop TreeN.zero U e = c e) :
    U = omegaFiniteEdgeIntegral a F c := by
  apply omegaPotential_eq_of_anchor_and_drops U _ a
  · rw [hU, omegaFiniteEdgeIntegral_anchor]
  · intro e
    rw [hDrop e, omegaFiniteEdgeIntegral_drops a F hF c hSupport e]

theorem omegaFiniteEdgeIntegral_energy
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero (omegaFiniteEdgeIntegral a F c) F =
      sumL F (fun e => c e * c e) := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e he
  unfold omegaEdgeCost
  rw [omegaFiniteEdgeIntegral_drop_inside a F hF c e he]

theorem omegaFiniteEdgeIntegral_energyBound
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    omegaEnergyBound TreeN.zero (omegaFiniteEdgeIntegral a F c)
      (sumL F (fun e => c e * c e)) := by
  intro H hH
  have h := omegaSupportedSum_le F H hF hH
    (omegaEdgeCost TreeN.zero (omegaFiniteEdgeIntegral a F c))
    (fun e => mul_self_nonneg _)
    (fun e he => by
      unfold omegaEdgeCost
      rw [omegaFiniteEdgeIntegral_drop_outside a F c e he, zero_mul])
  change omegaEnergyOn TreeN.zero (omegaFiniteEdgeIntegral a F c) H ≤
    omegaEnergyOn TreeN.zero (omegaFiniteEdgeIntegral a F c) F at h
  rw [omegaFiniteEdgeIntegral_energy a F hF c] at h
  exact h

theorem omegaFiniteEdgeIntegral_freeResponse
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    ∃ vs E, InL a vs ∧ OmegaFiniteFreeResponse vs
      (omegaFiniteEdgeIntegral a F c) (omegaFiniteEdgeIntegral a F c) E := by
  apply omegaFiniteGradient_nonemptyFreeResponse a
  exact ⟨F, omegaFiniteEdgeIntegral_drop_outside a F c⟩

theorem omegaFiniteEdgeIntegral_support_independent
    (a : OmegaNode TreeN.zero)
    (F G : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (hG : NodupL G)
    (c : OmegaOrientedEdge TreeN.zero → QStar)
    (hSF : ∀ e, ¬ InL e F → c e = 𝟘)
    (hSG : ∀ e, ¬ InL e G → c e = 𝟘) :
    omegaFiniteEdgeIntegral a F c = omegaFiniteEdgeIntegral a G c := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ a
  · rw [omegaFiniteEdgeIntegral_anchor, omegaFiniteEdgeIntegral_anchor]
  · intro e
    rw [omegaFiniteEdgeIntegral_drops a F hF c hSF e,
      omegaFiniteEdgeIntegral_drops a G hG c hSG e]

theorem omegaFiniteEdgeIntegral_linear
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c d : OmegaOrientedEdge TreeN.zero → QStar) (s : QStar)
    (hC : ∀ e, ¬ InL e F → c e = 𝟘)
    (hD : ∀ e, ¬ InL e F → d e = 𝟘) :
    omegaFiniteEdgeIntegral a F (fun e => c e + s * d e) =
      (fun x => omegaFiniteEdgeIntegral a F c x +
        s * omegaFiniteEdgeIntegral a F d x) := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ a
  · change omegaFiniteEdgeIntegral a F (fun e => c e + s * d e) a = _
    rw [omegaFiniteEdgeIntegral_anchor, omegaFiniteEdgeIntegral_anchor,
      omegaFiniteEdgeIntegral_anchor, mul_zero, add_zero]
  · intro e
    have hCD : ∀ e, ¬ InL e F → c e + s * d e = 𝟘 := by
      intro e he
      rw [hC e he, hD e he, mul_zero, add_zero]
    rw [omegaFiniteEdgeIntegral_drops a F hF (fun e => c e + s * d e) hCD e,
      omegaEdgeDrop_add_scaled, omegaFiniteEdgeIntegral_drops a F hF c hC e,
      omegaFiniteEdgeIntegral_drops a F hF d hD e]

theorem omegaFiniteEdgeIntegral_exactEnergy
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaFiniteEdgeIntegral a F c)
      (sumL F (fun e => c e * c e)) := by
  constructor
  · exact omegaFiniteEdgeIntegral_energyBound a F hF c
  · intro M hM
    have h := hM F hF
    rw [omegaFiniteEdgeIntegral_energy a F hF c] at h
    exact h

end Rootless
end LocalStar
