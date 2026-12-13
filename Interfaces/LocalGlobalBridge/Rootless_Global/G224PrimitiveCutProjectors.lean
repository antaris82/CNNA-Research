import Rootless_Global.G213PrimitiveCutParseval
import Rootless_Global.G26PrimitiveGradientUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A finite gradient cut truncation is genuinely a projection, not merely
    a finite-energy approximation. -/
theorem omegaCutProjection_idempotent
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor F U) =
      omegaFiniteCutTruncation anchor F U := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ anchor
  · rw [omegaFiniteCutTruncation_anchor]
  · intro e
    haveI : Decidable (InL e F) :=
      decidable_of_iff _ (memB_iff e F)
    by_cases he : InL e F
    · exact omegaFiniteCutTruncation_drop_inside anchor F hF
        (omegaFiniteCutTruncation anchor F U) e he
    · rw [omegaFiniteCutTruncation_drop_outside anchor F
        (omegaFiniteCutTruncation anchor F U) e he,
        omegaFiniteCutTruncation_drop_outside anchor F U e he]

/-- Cut projections commute even when their primitive edge lists overlap. -/
theorem omegaCutProjection_commute
    (anchor : OmegaNode TreeN.zero)
    (F G : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (hG : NodupL G)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U) =
      omegaFiniteCutTruncation anchor G (omegaFiniteCutTruncation anchor F U) := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ anchor
  · simp only [omegaFiniteCutTruncation_anchor]
  · intro e
    haveI : Decidable (InL e F) :=
      decidable_of_iff _ (memB_iff e F)
    by_cases hf : InL e F
    · haveI : Decidable (InL e G) :=
        decidable_of_iff _ (memB_iff e G)
      by_cases hg : InL e G
      · calc
          omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U)) e =
              omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor G U) e :=
                omegaFiniteCutTruncation_drop_inside anchor F hF _ e hf
          _ = omegaEdgeDrop TreeN.zero U e :=
                omegaFiniteCutTruncation_drop_inside anchor G hG U e hg
          _ = omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F U) e :=
                (omegaFiniteCutTruncation_drop_inside anchor F hF U e hf).symm
          _ = omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor G (omegaFiniteCutTruncation anchor F U)) e :=
                (omegaFiniteCutTruncation_drop_inside anchor G hG _ e hg).symm
      · calc
          omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U)) e =
              omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor G U) e :=
                omegaFiniteCutTruncation_drop_inside anchor F hF _ e hf
          _ = 𝟘 := omegaFiniteCutTruncation_drop_outside anchor G U e hg
          _ = omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor G (omegaFiniteCutTruncation anchor F U)) e :=
                (omegaFiniteCutTruncation_drop_outside anchor G _ e hg).symm
    · haveI : Decidable (InL e G) :=
        decidable_of_iff _ (memB_iff e G)
      by_cases hg : InL e G
      · calc
          omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U)) e =
              𝟘 := omegaFiniteCutTruncation_drop_outside anchor F _ e hf
          _ = omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F U) e :=
              (omegaFiniteCutTruncation_drop_outside anchor F U e hf).symm
          _ = omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor G (omegaFiniteCutTruncation anchor F U)) e :=
              (omegaFiniteCutTruncation_drop_inside anchor G hG _ e hg).symm
      · calc
          omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U)) e =
              𝟘 := omegaFiniteCutTruncation_drop_outside anchor F _ e hf
          _ = omegaEdgeDrop TreeN.zero
              (omegaFiniteCutTruncation anchor G (omegaFiniteCutTruncation anchor F U)) e :=
              (omegaFiniteCutTruncation_drop_outside anchor G _ e hg).symm

/-- Inclusion of primitive cut carriers makes successive projections absorb. -/
theorem omegaCutProjection_absorb
    (anchor : OmegaNode TreeN.zero)
    (F G : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (hG : NodupL G)
    (hFG : ∀ e, InL e F → InL e G)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U) =
      omegaFiniteCutTruncation anchor F U := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ anchor
  · simp only [omegaFiniteCutTruncation_anchor]
  · intro e
    haveI : Decidable (InL e F) :=
      decidable_of_iff _ (memB_iff e F)
    by_cases hf : InL e F
    · calc
        omegaEdgeDrop TreeN.zero
            (omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U)) e =
            omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor G U) e :=
              omegaFiniteCutTruncation_drop_inside anchor F hF _ e hf
        _ = omegaEdgeDrop TreeN.zero U e :=
              omegaFiniteCutTruncation_drop_inside anchor G hG U e (hFG e hf)
        _ = omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F U) e :=
              (omegaFiniteCutTruncation_drop_inside anchor F hF U e hf).symm
    · rw [omegaFiniteCutTruncation_drop_outside anchor F _ e hf,
          omegaFiniteCutTruncation_drop_outside anchor F U e hf]

/-- Finite-gradient cut truncation is nonexpansive in every finite primitive energy. -/
theorem omegaCutProjection_energy_le
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F U) H ≤
      omegaEnergyOn TreeN.zero U H := by
  unfold omegaEnergyOn
  apply sumL_le
  intro e _
  unfold omegaEdgeCost
  haveI : Decidable (InL e F) :=
    decidable_of_iff _ (memB_iff e F)
  by_cases he : InL e F
  · rw [omegaFiniteCutTruncation_drop_inside anchor F hF U e he]
    exact TOField.le_refl _
  · rw [omegaFiniteCutTruncation_drop_outside anchor F U e he,
      zero_mul]
    exact mul_self_nonneg _

end Rootless
end LocalStar
