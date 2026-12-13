import Rootless_Global.G151OmegaFiniteHaarForest
import Rootless_Global.G103InfiniteBranchMean
import Rootless_Global.G26PrimitiveGradientUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaMarkedHaarMean_gauge
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (U : OmegaNode TreeN.zero → QStar) (a : QStar) :
    omegaMarkedHaarMean v cs (fun x => U x + a) =
      omegaMarkedHaarMean v cs U + a := by
  unfold omegaMarkedHaarMean omegaMarkedHaarTrace
  rw [omegaFiniteMean_add, omegaFiniteMean_constant_of_nonempty cs hne]

theorem omegaMarkedHaarLongitudinal_gauge
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (U : OmegaNode TreeN.zero → QStar) (a : QStar) :
    omegaMarkedHaarLongitudinal v cs (fun x => U x + a) =
      omegaMarkedHaarLongitudinal v cs U := by
  unfold omegaMarkedHaarLongitudinal omegaHaarLongitudinal
  change omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c) + a) +
      -(U v + a) = _
  rw [omegaFiniteMean_add, omegaFiniteMean_constant_of_nonempty cs hne, neg_add]
  rw [add_add_add_comm, add_neg_cancel, add_zero]
  rfl

theorem omegaMarkedHaarDetail_gauge
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (U : OmegaNode TreeN.zero → QStar) (a : QStar)
    (c : TreeN) :
    omegaMarkedHaarDetail v cs (fun x => U x + a) c =
      omegaMarkedHaarDetail v cs U c := by
  unfold omegaMarkedHaarDetail omegaHaarTransverse omegaFiniteLeafProjection
  change (U (omegaStep TreeN.zero v c) + a) +
      -omegaFiniteMean cs (fun d => U (omegaStep TreeN.zero v d) + a) = _
  rw [omegaFiniteMean_add, omegaFiniteMean_constant_of_nonempty cs hne, neg_add]
  rw [add_add_add_comm, add_neg_cancel, add_zero]
  rfl

theorem omegaMarkedHaar_reconstruct_from_relative
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (U V : OmegaNode TreeN.zero → QStar) (c : TreeN)
    (hL : omegaMarkedHaarLongitudinal v cs U = omegaMarkedHaarLongitudinal v cs V)
    (hT : omegaMarkedHaarDetail v cs U c = omegaMarkedHaarDetail v cs V c) :
    U (omegaStep TreeN.zero v c) + -U v =
      V (omegaStep TreeN.zero v c) + -V v := by
  have hU := omegaHaar_longitudinal_from_reconstruction cs
    (omegaMarkedHaarTrace v U) (U v) c
  have hV := omegaHaar_longitudinal_from_reconstruction cs
    (omegaMarkedHaarTrace v V) (V v) c
  change U (omegaStep TreeN.zero v c) + -U v =
    omegaMarkedHaarDetail v cs U c + omegaMarkedHaarLongitudinal v cs U at hU
  change V (omegaStep TreeN.zero v c) + -V v =
    omegaMarkedHaarDetail v cs V c + omegaMarkedHaarLongitudinal v cs V at hV
  rw [hU, hV, hL, hT]

theorem omegaHaarForest_relative_drops
    (stars : List (OmegaNode TreeN.zero × List TreeN))
    (U V : OmegaNode TreeN.zero → QStar)
    (hL : ∀ p, InL p stars →
      omegaMarkedHaarLongitudinal p.1 p.2 U =
        omegaMarkedHaarLongitudinal p.1 p.2 V)
    (hT : ∀ p, InL p stars → ∀ c, InL c p.2 →
      omegaMarkedHaarDetail p.1 p.2 U c = omegaMarkedHaarDetail p.1 p.2 V c)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (omegaHaarForestEdges stars)) :
    omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero V e := by
  unfold omegaHaarForestEdges at he
  obtain ⟨p, hp, he⟩ := (inL_bindL_iff
    (fun p : OmegaNode TreeN.zero × List TreeN => omegaMarkedStarEdges p.1 p.2)
    stars e).mp he
  unfold omegaMarkedStarEdges at he
  obtain ⟨c, hc, heq⟩ := inL_mapL_inv he
  rw [heq]
  have h := omegaMarkedHaar_reconstruct_from_relative p.1 p.2 U V c
    (hL p hp) (hT p hp c hc)
  have hn := congrArg (fun q : QStar => -q) h
  rw [CRing.neg_sub', CRing.neg_sub'] at hn
  exact hn

theorem omegaHaarForest_finiteGradient_injective
    (stars : List (OmegaNode TreeN.zero × List TreeN))
    (U V : OmegaNode TreeN.zero → QStar) (anchor : OmegaNode TreeN.zero)
    (hanchor : U anchor = V anchor)
    (hL : ∀ p, InL p stars →
      omegaMarkedHaarLongitudinal p.1 p.2 U =
        omegaMarkedHaarLongitudinal p.1 p.2 V)
    (hT : ∀ p, InL p stars → ∀ c, InL c p.2 →
      omegaMarkedHaarDetail p.1 p.2 U c = omegaMarkedHaarDetail p.1 p.2 V c)
    (hU : ∀ e, ¬ InL e (omegaHaarForestEdges stars) →
      omegaEdgeDrop TreeN.zero U e = 𝟘)
    (hV : ∀ e, ¬ InL e (omegaHaarForestEdges stars) →
      omegaEdgeDrop TreeN.zero V e = 𝟘) : U = V := by
  apply omegaPotential_eq_of_finite_support_drops U V anchor (omegaHaarForestEdges stars) hanchor
  · exact omegaHaarForest_relative_drops stars U V hL hT
  · exact hU
  · exact hV

theorem omegaHaarForest_finiteGradient_injective_mod_constant
    (stars : List (OmegaNode TreeN.zero × List TreeN))
    (U V : OmegaNode TreeN.zero → QStar) (anchor : OmegaNode TreeN.zero)
    (hne : ∀ p, InL p stars → ∃ c, InL c p.2)
    (hL : ∀ p, InL p stars →
      omegaMarkedHaarLongitudinal p.1 p.2 U =
        omegaMarkedHaarLongitudinal p.1 p.2 V)
    (hT : ∀ p, InL p stars → ∀ c, InL c p.2 →
      omegaMarkedHaarDetail p.1 p.2 U c = omegaMarkedHaarDetail p.1 p.2 V c)
    (hU : ∀ e, ¬ InL e (omegaHaarForestEdges stars) →
      omegaEdgeDrop TreeN.zero U e = 𝟘)
    (hV : ∀ e, ¬ InL e (omegaHaarForestEdges stars) →
      omegaEdgeDrop TreeN.zero V e = 𝟘) :
    ∃ a : QStar, ∀ x, U x = V x + a := by
  let a := U anchor + -V anchor
  let W := omegaAddConstant TreeN.zero V a
  have ha : U anchor = W anchor := by
    change U anchor = V anchor + (U anchor + -V anchor)
    rw [add_comm (V anchor), LocalStar.sub_add_cancel']
  have hLW : ∀ p, InL p stars →
      omegaMarkedHaarLongitudinal p.1 p.2 U =
        omegaMarkedHaarLongitudinal p.1 p.2 W := by
    intro p hp
    change omegaMarkedHaarLongitudinal p.1 p.2 U =
      omegaMarkedHaarLongitudinal p.1 p.2 (fun x => V x + a)
    rw [omegaMarkedHaarLongitudinal_gauge p.1 p.2 (hne p hp) V a]
    exact hL p hp
  have hTW : ∀ p, InL p stars → ∀ c, InL c p.2 →
      omegaMarkedHaarDetail p.1 p.2 U c = omegaMarkedHaarDetail p.1 p.2 W c := by
    intro p hp c hc
    change omegaMarkedHaarDetail p.1 p.2 U c =
      omegaMarkedHaarDetail p.1 p.2 (fun x => V x + a) c
    rw [omegaMarkedHaarDetail_gauge p.1 p.2 (hne p hp) V a c]
    exact hT p hp c hc
  have hW : ∀ e, ¬ InL e (omegaHaarForestEdges stars) →
      omegaEdgeDrop TreeN.zero W e = 𝟘 := by
    intro e he
    change omegaEdgeDrop TreeN.zero (omegaAddConstant TreeN.zero V a) e = 𝟘
    rw [omegaEdgeDrop_addConstant]
    exact hV e he
  have heq := omegaHaarForest_finiteGradient_injective stars U W anchor ha hLW hTW hU hW
  refine ⟨a, ?_⟩
  intro x
  exact congrFun heq x

end Rootless
end LocalStar
