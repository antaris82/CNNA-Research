import Rootless_Global.G0yFiniteCutSuperposition
import Rootless_Global.G15FiniteVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- Every index in cs denotes an actual primitive edge; no chart, free response,
-- or finite local star is imported.

def omegaSiblingEdges (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    List (OmegaOrientedEdge TreeN.zero) :=
  mapL (fun c => (v, c)) cs

def omegaSiblingCutCoefficients (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (a : TreeN → QStar) (m : QStar) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun c => ((v, c), a c + -m)) cs

def omegaSiblingFinitePotential (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (a : TreeN → QStar) (m : QStar) :
    OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum m (omegaSiblingCutCoefficients v cs a m)

theorem omegaSiblingSumMap {α β : Type} (f : α → β)
    (cs : List α) (g : β → QStar) :
    sumL (mapL f cs) g = sumL cs (fun c => g (f c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      change g (f c) + sumL (mapL f cs) g =
        g (f c) + sumL cs (fun d => g (f d))
      rw [ih]

theorem omegaSiblingEdges_nodup (v : OmegaNode TreeN.zero) :
    (cs : List TreeN) → NodupL cs → NodupL (omegaSiblingEdges v cs)
  | [], _ => trivial
  | c :: cs, h => by
      change NodupL ((v, c) :: omegaSiblingEdges v cs)
      constructor
      · intro hx
        obtain ⟨d, hd, he⟩ := inL_mapL_inv hx
        have hcd : c = d := congrArg Prod.snd he
        exact h.1 (by rw [hcd]; exact hd)
      · exact omegaSiblingEdges_nodup v cs h.2

theorem omegaSiblingCutCoefficients_edges (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (a : TreeN → QStar) (m : QStar) :
    mapL Prod.fst (omegaSiblingCutCoefficients v cs a m) =
      omegaSiblingEdges v cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      change (v, c) :: mapL Prod.fst (omegaSiblingCutCoefficients v cs a m) =
        (v, c) :: omegaSiblingEdges v cs
      rw [ih]

theorem omegaSiblingFinitePotential_parent (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (a : TreeN → QStar) (m : QStar) :
    omegaSiblingFinitePotential v cs a m v = m := by
  change m + sumL (omegaSiblingCutCoefficients v cs a m)
    (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 v) = m
  have hz : sumL (omegaSiblingCutCoefficients v cs a m)
      (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 v) = 𝟘 := by
    apply sumL_eq_zero
    intro x hx
    obtain ⟨c, _, he⟩ := inL_mapL_inv hx
    rw [he]
    exact omegaPrimitiveCutPotential_outside v c 𝟘 (a c + -m) v
      (omega_not_inCone_child_parent TreeN.zero v c)
  rw [hz, add_zero]

theorem omegaSiblingFinitePotential_drop (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar) (c : TreeN) (hc : InL c cs) :
    omegaEdgeDrop TreeN.zero (omegaSiblingFinitePotential v cs a m) (v, c) =
      -(a c + -m) := by
  change omegaEdgeDrop TreeN.zero
    (omegaFiniteCutSum m (omegaSiblingCutCoefficients v cs a m)) (v, c) = _
  apply omegaFiniteCutSum_drop_unique m (omegaSiblingCutCoefficients v cs a m)
  · rw [omegaSiblingCutCoefficients_edges]
    exact omegaSiblingEdges_nodup v cs hcs
  · exact inL_mapL (fun d => ((v, d), a d + -m)) hc

theorem omegaSiblingFinitePotential_leaf (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar) (c : TreeN) (hc : InL c cs) :
    omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) = a c := by
  have hd := omegaSiblingFinitePotential_drop v cs hcs a m c hc
  change omegaSiblingFinitePotential v cs a m v +
    -omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) =
    -(a c + -m) at hd
  rw [omegaSiblingFinitePotential_parent] at hd
  have hneg : -omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) =
      -a c := CRing.add_left_cancel (hd.trans (CRing.neg_sub' m (a c)))
  have hval := congrArg (fun q : QStar => -q) hneg
  rw [neg_neg, neg_neg] at hval
  exact hval

theorem omegaSiblingFinitePotential_noExterior (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (a : TreeN → QStar) (m : QStar)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaSiblingEdges v cs)) :
    omegaEdgeDrop TreeN.zero (omegaSiblingFinitePotential v cs a m) e = 𝟘 := by
  change omegaEdgeDrop TreeN.zero
    (omegaFiniteCutSum m (omegaSiblingCutCoefficients v cs a m)) e = 𝟘
  apply omegaFiniteCutSum_noExterior
  rw [omegaSiblingCutCoefficients_edges]
  exact he

theorem omegaSiblingFinitePotential_energyOn (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (a : TreeN → QStar) (m : QStar) :
    omegaEnergyOn TreeN.zero (omegaSiblingFinitePotential v cs a m)
      (omegaSiblingEdges v cs) =
      sumL cs (fun c => (m + -a c) * (m + -a c)) := by
  unfold omegaEnergyOn
  change sumL (mapL (fun c => (v, c)) cs)
    (omegaEdgeCost TreeN.zero (omegaSiblingFinitePotential v cs a m)) = _
  rw [omegaSiblingSumMap]
  apply sumL_congr
  intro c hc
  unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
  simp only [omegaSiblingFinitePotential_parent,
    omegaSiblingFinitePotential_leaf v cs hcs a m c hc]

theorem omegaSiblingFinitePotential_energyBound (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (a : TreeN → QStar) (m : QStar) :
    omegaEnergyBound TreeN.zero (omegaSiblingFinitePotential v cs a m)
      (sumL cs (fun c => (m + -a c) * (m + -a c))) := by
  let U := omegaSiblingFinitePotential v cs a m
  have hz : ∀ e, ¬ InL e (omegaSiblingEdges v cs) →
      omegaEdgeCost TreeN.zero U e = 𝟘 := by
    intro e he
    unfold omegaEdgeCost
    rw [omegaSiblingFinitePotential_noExterior v cs a m e he]
    exact zero_mul _
  intro F hF
  have hs := omegaSupportedSum_le (omegaSiblingEdges v cs) F
    (omegaSiblingEdges_nodup v cs hcs) hF
    (omegaEdgeCost TreeN.zero U) (fun e => mul_self_nonneg _) hz
  change omegaEnergyOn TreeN.zero U F ≤
    omegaEnergyOn TreeN.zero U (omegaSiblingEdges v cs) at hs
  rw [omegaSiblingFinitePotential_energyOn v cs hcs a m] at hs
  exact hs

theorem omegaSiblingEnergy_lower_bound (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (V : OmegaNode TreeN.zero → QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero V M)
    (hTrace : ∀ c, InL c cs → V (omegaStep TreeN.zero v c) = a c) :
    sumL cs (fun c => (V v + -a c) * (V v + -a c)) ≤ M := by
  calc
    sumL cs (fun c => (V v + -a c) * (V v + -a c)) =
      sumL cs (fun c => omegaEdgeCost TreeN.zero V (v, c)) := by
        apply sumL_congr
        intro c hc
        unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
        simp only [hTrace c hc]
    _ = omegaEnergyOn TreeN.zero V (omegaSiblingEdges v cs) := by
      unfold omegaEnergyOn
      exact (omegaSiblingSumMap (fun c => (v, c)) cs (omegaEdgeCost TreeN.zero V)).symm
    _ ≤ M := hM (omegaSiblingEdges v cs) (omegaSiblingEdges_nodup v cs hcs)

end Rootless
end LocalStar
