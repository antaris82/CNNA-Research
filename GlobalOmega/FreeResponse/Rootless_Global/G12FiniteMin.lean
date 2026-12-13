import Rootless_Global.G0yFiniteCutSuperposition

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaGradientCutCoordinates
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun e => (e, -omegaEdgeDrop TreeN.zero U e)) F

theorem omegaGradientCutCoordinates_edges
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    mapL Prod.fst (omegaGradientCutCoordinates U F) = F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change e :: mapL Prod.fst (omegaGradientCutCoordinates U es) = e :: es
      rw [ih]

theorem omegaGradientCutCoordinates_nodup
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    NodupL (mapL Prod.fst (omegaGradientCutCoordinates U F)) := by
  rw [omegaGradientCutCoordinates_edges]
  exact hF

theorem omegaGradientCutCoordinates_drop
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hSupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (a : QStar) (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero
        (omegaFiniteCutSum a (omegaGradientCutCoordinates U F)) e =
      omegaEdgeDrop TreeN.zero U e := by
  cases hmem : memB e F with
  | true =>
    have he : InL e F := (memB_iff e F).mp hmem
    have hm : InL (e, -omegaEdgeDrop TreeN.zero U e)
        (omegaGradientCutCoordinates U F) := by
      exact inL_mapL (fun x => (x, -omegaEdgeDrop TreeN.zero U x)) he
    rw [omegaFiniteCutSum_drop_unique a (omegaGradientCutCoordinates U F)
      (omegaGradientCutCoordinates_nodup U F hF) e
      (-omegaEdgeDrop TreeN.zero U e) hm, neg_neg]
  | false =>
    have he : ¬ InL e F := by
      intro hin
      have ht := (memB_iff e F).mpr hin
      rw [hmem] at ht
      cases ht
    have hn : ¬ InL e (mapL Prod.fst (omegaGradientCutCoordinates U F)) := by
      rw [omegaGradientCutCoordinates_edges]
      exact he
    rw [omegaFiniteCutSum_noExterior a (omegaGradientCutCoordinates U F) e hn,
      hSupport e he]

theorem omegaGradientCutCoordinates_energy
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hSupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (a : QStar) :
    omegaEnergyOn TreeN.zero
        (omegaFiniteCutSum a (omegaGradientCutCoordinates U F)) F =
      sumL F (fun e => omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero U e) := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e _
  unfold omegaEdgeCost
  rw [omegaGradientCutCoordinates_drop U F hF hSupport a e]

theorem omegaGradientCutCoordinates_reconstruct
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hSupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (anchor : OmegaNode TreeN.zero) :
    ∃ a : QStar,
      U = omegaFiniteCutSum a (omegaGradientCutCoordinates U F) := by
  let W := omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates U F)
  let a := U anchor + -W anchor
  have hW : ∀ v, omegaFiniteCutSum a (omegaGradientCutCoordinates U F) v =
      omegaAddConstant TreeN.zero W a v := by
    intro v
    change a + sumL (omegaGradientCutCoordinates U F)
        (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 v) =
      (𝟘 + sumL (omegaGradientCutCoordinates U F)
        (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 v)) + a
    rw [zero_add, add_comm]
  have hAnchor : U anchor = omegaFiniteCutSum a (omegaGradientCutCoordinates U F) anchor := by
    rw [hW]
    change U anchor = W anchor + (U anchor + -W anchor)
    rw [add_left_comm, add_neg_cancel, add_zero]
  have hDrop : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaEdgeDrop TreeN.zero U e =
        omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a (omegaGradientCutCoordinates U F)) e := by
    intro e
    exact (omegaGradientCutCoordinates_drop U F hF hSupport a e).symm
  refine ⟨a, ?_⟩
  funext w
  have hcompat : ∀ {x y : OmegaNode TreeN.zero}, OmegaReach TreeN.zero x y →
      (U x = omegaFiniteCutSum a (omegaGradientCutCoordinates U F) x ↔
        U y = omegaFiniteCutSum a (omegaGradientCutCoordinates U F) y) := by
    intro x y h
    induction h with
    | refl x => exact Iff.rfl
    | forward x d =>
      have hd := hDrop (x, d)
      change U x + -U (omegaStep TreeN.zero x d) =
        omegaFiniteCutSum a (omegaGradientCutCoordinates U F) x +
          -omegaFiniteCutSum a (omegaGradientCutCoordinates U F) (omegaStep TreeN.zero x d) at hd
      constructor
      · intro hx
        rw [hx] at hd
        have hn : -U (omegaStep TreeN.zero x d) =
            -omegaFiniteCutSum a (omegaGradientCutCoordinates U F) (omegaStep TreeN.zero x d) :=
          CRing.add_left_cancel hd
        have hn' := congrArg (fun q : QStar => -q) hn
        rw [neg_neg, neg_neg] at hn'
        exact hn'
      · intro hx
        rw [hx] at hd
        exact CRing.add_right_cancel hd
    | reverse _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hcompat (omega_primitive_connected anchor w)).mp hAnchor

end Rootless
end LocalStar
