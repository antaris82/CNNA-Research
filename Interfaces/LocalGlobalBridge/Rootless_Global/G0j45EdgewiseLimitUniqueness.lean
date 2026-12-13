import Rootless_Global.G0j44GaugeTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealEdgeDrop_eq_step
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (h : omegaRealEdgeDrop V (v, c) = omegaRealEdgeDrop W (v, c)) :
    V v + -W v =
      V (omegaStep TreeN.zero v c) + -W (omegaStep TreeN.zero v c) := by
  let t := omegaStep TreeN.zero v c
  let d := W v + -W t
  have he : V v + -V t = d := h
  have hv : V v = V t + d := by
    have hs := CRing.eq_add_of_sub_eq he
    exact hs.trans (add_comm d (V t))
  have hw : W v = W t + d := by
    have hs : W v + -W t = d := rfl
    exact (CRing.eq_add_of_sub_eq hs).trans (add_comm d (W t))
  calc
    V v + -W v = (V t + d) + -(W t + d) := by
      exact (congrArg (fun x : TreeR QStar => x + -W v) hv).trans
        (congrArg (fun x : TreeR QStar => (V t + d) + -x) hw)
    _ = V t + -W t := CRing.add_sub_add_right (W t) (V t) d

theorem omegaRealEdgeDrop_eq_walk
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop V e = omegaRealEdgeDrop W e)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) :
    V u + -W u = V v + -W v := by
  induction p with
  | refl _ => rfl
  | forward v c => exact omegaRealEdgeDrop_eq_step V W v c (h (v, c))
  | reverse _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem omegaRealEdgeDrop_eq_constant
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop V e = omegaRealEdgeDrop W e)
    (anchor v : OmegaNode TreeN.zero) :
    V v = W v + (V anchor + -W anchor) := by
  have hp := omegaRealEdgeDrop_eq_walk V W h
    (omegaCanonicalDataWalk anchor v)
  have hs : V v + -W v = V anchor + -W anchor := hp.symm
  exact (CRing.eq_add_of_sub_eq hs).trans (add_comm _ _)

theorem omegaRealEdgeDrop_eq_of_constant
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (d : TreeR QStar)
    (h : ∀ v, V v = W v + d)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop V e = omegaRealEdgeDrop W e := by
  have hf : V = fun v => W v + d := funext h
  rw [hf]
  exact omegaRealEdgeDrop_shift W d e

theorem omegaRealEdgeDrop_eq_iff_constant
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (anchor : OmegaNode TreeN.zero) :
    (∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop V e = omegaRealEdgeDrop W e) ↔
      ∀ v, V v = W v + (V anchor + -W anchor) := by
  constructor
  · intro h v
    exact omegaRealEdgeDrop_eq_constant V W h anchor v
  · intro h e
    exact omegaRealEdgeDrop_eq_of_constant V W _ h e

theorem omegaRealEdgeDrop_eq_of_same_anchor
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (anchor : OmegaNode TreeN.zero)
    (hAnchor : V anchor = W anchor)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop V e = omegaRealEdgeDrop W e) :
    V = W := by
  apply funext
  intro v
  have hv := omegaRealEdgeDrop_eq_constant V W h anchor v
  rw [hAnchor, CRing.sub_self, CSR.add_zero] at hv
  exact hv

theorem omegaRealEnergyOn_eq_of_drops
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop V e = omegaRealEdgeDrop W e)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn V F = omegaRealEnergyOn W F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost V e + omegaRealEnergyOn V es =
        omegaRealEdgeCost W e + omegaRealEnergyOn W es
      unfold omegaRealEdgeCost
      rw [h e, ih]

theorem omegaPinnedReal_eq_of_edgeDrops
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop A.potential e = omegaRealEdgeDrop B.potential e) :
    A = B := by
  apply omegaPinnedReal_ext
  intro v
  have hv := omegaRealEdgeDrop_eq_constant A.potential B.potential h anchor v
  rw [A.gauge, B.gauge, CRing.sub_self, CSR.add_zero] at hv
  exact hv

theorem omegaPinnedReal_eq_iff_edgeDrops
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor) :
    A = B ↔ ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop A.potential e = omegaRealEdgeDrop B.potential e := by
  constructor
  · intro h e
    rw [h]
  · exact omegaPinnedReal_eq_of_edgeDrops A B

theorem omegaPinnedRealGradient_injective
    (anchor : OmegaNode TreeN.zero) :
    Function.Injective
      (fun A : OmegaPinnedRealEnergyCarrier anchor =>
        fun e : OmegaOrientedEdge TreeN.zero => omegaRealEdgeDrop A.potential e) := by
  intro A B h
  apply omegaPinnedReal_eq_of_edgeDrops A B
  intro e
  exact congrFun h e

theorem omegaPinnedRealRebase_eq_of_edgeDrops
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    {b : OmegaNode TreeN.zero}
    (B : OmegaPinnedRealEnergyCarrier b)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop A.potential e = omegaRealEdgeDrop B.potential e) :
    omegaPinnedRealRebase A b = B := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  rw [omegaPinnedRealRebase_edgeDrop]
  exact h e

def OmegaPinnedRealEdgewiseConverges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∀ e : OmegaOrientedEdge TreeN.zero,
    TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e)
      (omegaRealEdgeDrop L.potential e)

theorem omegaPinnedRealEdgewiseLimit_unique
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (hA : OmegaPinnedRealEdgewiseConverges V A)
    (hB : OmegaPinnedRealEdgewiseConverges V B) :
    A = B := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  exact TreeR.limit_unique (hA e) (hB e)

theorem omegaPinnedRealEdgewiseConverges_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (L : OmegaPinnedRealEnergyCarrier a)
    (h : OmegaPinnedRealEdgewiseConverges V L)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealEdgewiseConverges
      (fun n => omegaPinnedRealRebase (V n) b)
      (omegaPinnedRealRebase L b) := by
  intro e
  have hf :
      (fun n => omegaRealEdgeDrop (omegaPinnedRealRebase (V n) b).potential e) =
        (fun n => omegaRealEdgeDrop (V n).potential e) := by
    funext n
    exact omegaPinnedRealRebase_edgeDrop (V n) b e
  change TreeR.ConvergesTo
    (fun n => omegaRealEdgeDrop (omegaPinnedRealRebase (V n) b).potential e)
    (omegaRealEdgeDrop (omegaPinnedRealRebase L b).potential e)
  rw [hf, omegaPinnedRealRebase_edgeDrop]
  exact h e

theorem omegaTrackedRationalLimit_edgewiseConverges
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealEdgewiseConverges
      (omegaTrackedRationalStage T anchor)
      (omegaTrackedRationalLimit T anchor) := by
  intro e
  have hf :
      (fun n => omegaRealEdgeDrop (omegaTrackedRationalStage T anchor n).potential e) =
        (fun n => TreeR.ofQ (omegaEdgeDrop TreeN.zero (T.potential n) e)) := by
    funext n
    change omegaRealEdgeDrop
      (fun v => TreeR.ofQ (T.potential n v) + -TreeR.ofQ (T.potential n anchor)) e = _
    rw [omegaRealEdgeDrop_shift, omegaRealEdgeDrop_ofQ]
  change TreeR.ConvergesTo
    (fun n => omegaRealEdgeDrop (omegaTrackedRationalStage T anchor n).potential e)
    (omegaRealEdgeDrop (omegaTrackedRationalLimit T anchor).potential e)
  rw [hf]
  have hlim :
      omegaRealEdgeDrop (omegaTrackedRationalLimit T anchor).potential e =
        omegaGeneralLimitGradient T.potential T.modulus T.cauchy e :=
    omegaGeneralLimitPotential_realEdgeDrop T.potential T.modulus T.cauchy anchor e
  rw [hlim]
  exact omegaGeneralLimitGradient_converges T.potential T.modulus T.cauchy e

theorem omegaTrackedRationalLimit_unique_edgewise
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealEdgewiseConverges
      (omegaTrackedRationalStage T anchor) L) :
    L = omegaTrackedRationalLimit T anchor :=
  omegaPinnedRealEdgewiseLimit_unique
    (omegaTrackedRationalStage T anchor) L
    (omegaTrackedRationalLimit T anchor) h
    (omegaTrackedRationalLimit_edgewiseConverges T anchor)

end Rootless
end LocalStar
