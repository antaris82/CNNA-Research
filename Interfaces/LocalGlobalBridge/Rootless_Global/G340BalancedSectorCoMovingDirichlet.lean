import Rootless_Global.G339CoMovingKirchhoffVariation
import Rootless_Global.G268BalancedNontrivial

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSelectedChildIndices (b : TreeN) : List TreeN :=
  mapL Child.idx (Child.enum (TreeN.succ b))

theorem omegaChildIndices_nodup {b : TreeN} :
    (L : List (Child b)) → NodupL L → NodupL (mapL Child.idx L)
  | [], _ => trivial
  | c :: cs, h => by
      constructor
      · intro hx
        obtain ⟨d, hd, he⟩ := inL_mapL_inv hx
        exact h.1 (by
          have hc : c = d := Child.ext he
          rw [hc]
          exact hd)
      · exact omegaChildIndices_nodup cs h.2

theorem omegaSelectedChildIndices_nodup (b : TreeN) :
    NodupL (omegaSelectedChildIndices b) :=
  omegaChildIndices_nodup (Child.enum (TreeN.succ b))
    (Child.nodup_enum (TreeN.succ b))

theorem omegaSelectedChildIndices_sum (b : TreeN) (f : TreeN → QStar) :
    sumL (omegaSelectedChildIndices b) f =
      FinSum.sumC (TreeN.succ b) (fun c => f c.idx) := by
  unfold omegaSelectedChildIndices
  rw [omegaSiblingSumMap, FinSum.sumC_eq_fold, ← sumL_eq_sumList]

theorem omegaMeanKirchhoff_implies_flux
    (B : TreeN) (p m : QStar) (u : Child B → QStar)
    (h : p + FinSum.sumC B u = (natCast B + 𝟙) * m) :
    p + -m = FinSum.sumC B (fun c => m + -u c) := by
  have hsum : FinSum.sumC B (fun c => m + -u c) =
      natCast B * m + -(FinSum.sumC B u) := by
    rw [FinSum.sumC_add, FinSum.sumC_neg, LocalStar.sumC_const]
  rw [hsum]
  have hEq : p + FinSum.sumC B u = natCast B * m + m := by
    rw [right_distrib, one_mul] at h
    exact h
  apply add_right_cancel (show
    (p + -m) + (FinSum.sumC B u + m) =
      (natCast B * m + -(FinSum.sumC B u)) +
        (FinSum.sumC B u + m) from by
      calc
        (p + -m) + (FinSum.sumC B u + m) =
            (p + FinSum.sumC B u) + (-m + m) := by
              rw [add_add_add_comm]
        _ = p + FinSum.sumC B u := by rw [neg_add_cancel, add_zero]
        _ = natCast B * m + m := hEq
        _ = (natCast B * m + -(FinSum.sumC B u)) +
              (FinSum.sumC B u + m) := by
              rw [add_assoc (natCast B * m) (-(FinSum.sumC B u)),
                ← add_assoc (-(FinSum.sumC B u)), neg_add_cancel, zero_add])

theorem omegaBalancedSide_selectedNodeKirchhoff
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (v : OmegaNode TreeN.zero) :
    omegaSelectedNodeKirchhoff
      (omegaBalancedSidePotential b z label amplitude)
      v (omegaSelectedChildIndices b) := by
  let U := omegaBalancedSidePotential b z label amplitude
  have hMean := (omegaBalancedSide_global_kirchhoff b z label amplitude hbal v).2
  have hMeans : U (omegaParent TreeN.zero v) +
      FinSum.sumC (TreeN.succ b) (fun c => U (omegaStep TreeN.zero v c.idx)) =
      (natCast (TreeN.succ b) + 𝟙) * U v := by
    change U (omegaParent TreeN.zero v) +
      FinSum.sumC (TreeN.succ b) (fun c => U (omegaStep TreeN.zero v c.idx)) =
      (omegaNoteArity b + 𝟙) * U v at hMean
    exact hMean
  have hFlux := omegaMeanKirchhoff_implies_flux (TreeN.succ b)
    (U (omegaParent TreeN.zero v)) (U v)
    (fun c => U (omegaStep TreeN.zero v c.idx)) hMeans
  unfold omegaSelectedNodeKirchhoff
  rw [omegaSelectedChildIndices_sum]
  change U (omegaParent TreeN.zero v) + -U
    (omegaStep TreeN.zero (omegaParent TreeN.zero v)
      (omegaIncoming TreeN.zero v)) =
      FinSum.sumC (TreeN.succ b)
        (fun c => U v + -U (omegaStep TreeN.zero v c.idx))
  rw [omegaStep_parent]
  exact hFlux

theorem omegaBalancedSide_coMovingEnergyGap
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (v : OmegaNode TreeN.zero) (t : QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hCover : ∀ e, InL e (omegaCoMovingCenterEdges v (omegaSelectedChildIndices b)) →
      InL e F) :
    omegaEnergyOn TreeN.zero
      (fun x => omegaBalancedSidePotential b z label amplitude x +
        (𝟙 : QStar) * omegaCoMovingPotential v (omegaSelectedChildIndices b) t x) F =
      omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude) F +
        (t * t + natCast (countL (omegaSelectedChildIndices b)) * (t * t)) := by
  exact omegaCoMovingEnergyGap_onAnyCover
    (omegaBalancedSidePotential b z label amplitude) v
    (omegaSelectedChildIndices b) (omegaSelectedChildIndices_nodup b) t
    (omegaBalancedSide_selectedNodeKirchhoff b z label amplitude hbal v)
    F hF hCover

theorem omegaSectorDipole_coMovingEnergyGap
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (v : OmegaNode TreeN.zero) (t : QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hCover : ∀ e, InL e
      (omegaCoMovingCenterEdges v (omegaSelectedChildIndices (TreeN.succ b))) →
        InL e F) :
    omegaEnergyOn TreeN.zero
      (fun x => omegaBalancedSidePotential (TreeN.succ b) z label
        omegaSectorDipole x +
        (𝟙 : QStar) * omegaCoMovingPotential v
          (omegaSelectedChildIndices (TreeN.succ b)) t x) F =
      omegaEnergyOn TreeN.zero
        (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) F +
        (t * t + natCast (countL (omegaSelectedChildIndices (TreeN.succ b))) *
          (t * t)) := by
  exact omegaBalancedSide_coMovingEnergyGap
    (TreeN.succ b) z label omegaSectorDipole (omegaSectorDipole_balanced b)
    v t F hF hCover

end Rootless
end LocalStar
