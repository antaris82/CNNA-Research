import Rootless_Global.G38ConfluentExactSeparation
import Rootless_Global.G0yFiniteCutSuperposition
import Rootless_Global.G33ConfluentPathEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The sign of the cut coefficient is chosen according to the direction
    in which the primitive edge is traversed from `u` to `v`. -/
def omegaConfluentWeightedCuts (u v : OmegaNode TreeN.zero)
    (p : OmegaConfluentPath u v) (t : QStar) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  appL (mapL (fun e => (e, t)) (omegaUpEdges u p.leftLength))
    (mapL (fun e => (e, -t)) (omegaUpEdges v p.rightLength))

private theorem omegaConfluentWeightedFst
    (L : List (OmegaOrientedEdge TreeN.zero)) (t : QStar) :
    mapL Prod.fst (mapL (fun e => (e, t)) L) = L := by
  induction L with
  | nil => rfl
  | cons e es ih =>
      change e :: mapL Prod.fst (mapL (fun x => (x, t)) es) = e :: es
      rw [ih]

/-- The support of the finite cut superposition is precisely the confluent
    geodesic, not an auxiliary chart or a larger finite neighborhood. -/
theorem omegaConfluentWeightedCuts_edges
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v) (t : QStar) :
    mapL Prod.fst (omegaConfluentWeightedCuts u v p t) =
      appL (omegaUpEdges u p.leftLength)
        (omegaUpEdges v p.rightLength) := by
  unfold omegaConfluentWeightedCuts
  rw [mapL_appL, omegaConfluentWeightedFst,
    omegaConfluentWeightedFst]

/-- Fix the additive gauge at `u`. Unlike extending by zero off the path,
    this potential is constant across every primitive edge not on the path. -/
def omegaConfluentWeightedPotential (u v : OmegaNode TreeN.zero)
    (p : OmegaConfluentPath u v) (a t : QStar) :
    OmegaNode TreeN.zero → QStar :=
  let L := omegaConfluentWeightedCuts u v p t
  omegaFiniteCutSum (a + -omegaFiniteCutSum 𝟘 L u) L

/-- The global weighted cut potential takes the exact prescribed anchor. -/
theorem omegaConfluentWeightedPotential_anchor
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) : omegaConfluentWeightedPotential u v p a t u = a := by
  unfold omegaConfluentWeightedPotential omegaFiniteCutSum
  rw [zero_add, add_assoc, neg_add_cancel, add_zero]

/-- A left-arm edge has primitive parent-to-child drop `-t`. -/
theorem omegaConfluentWeightedPotential_leftDrop
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaUpEdges u p.leftLength)) :
    omegaEdgeDrop TreeN.zero (omegaConfluentWeightedPotential u v p a t) e =
      -t := by
  unfold omegaConfluentWeightedPotential
  apply omegaFiniteCutSum_drop_unique
  · rw [omegaConfluentWeightedCuts_edges]
    exact omegaConfluentPath_edges_nodup u v p
  · exact inL_appL_left _ (inL_mapL (fun f => (f, t)) he)

/-- A right-arm edge has primitive parent-to-child drop `t`. -/
theorem omegaConfluentWeightedPotential_rightDrop
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaUpEdges v p.rightLength)) :
    omegaEdgeDrop TreeN.zero (omegaConfluentWeightedPotential u v p a t) e =
      t := by
  unfold omegaConfluentWeightedPotential
  have hh := omegaFiniteCutSum_drop_unique
    (a + -omegaFiniteCutSum 𝟘 (omegaConfluentWeightedCuts u v p t) u)
    (omegaConfluentWeightedCuts u v p t) (by
      rw [omegaConfluentWeightedCuts_edges]
      exact omegaConfluentPath_edges_nodup u v p)
    e (-t) (inL_appL_right _ (inL_mapL (fun f => (f, -t)) he))
  rw [neg_neg] at hh
  exact hh

/-- Every other primitive edge has zero gradient; thus no infinite-degree
    zero-extension artefact enters the global energy domain. -/
theorem omegaConfluentWeightedPotential_exteriorDrop
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (appL (omegaUpEdges u p.leftLength)
        (omegaUpEdges v p.rightLength))) :
    omegaEdgeDrop TreeN.zero (omegaConfluentWeightedPotential u v p a t) e =
      𝟘 := by
  unfold omegaConfluentWeightedPotential
  apply omegaFiniteCutSum_noExterior
  rw [omegaConfluentWeightedCuts_edges]
  exact he

/-- The signed voltage drops on the path are constant and equal to `t`. -/
theorem omegaConfluentWeightedPotential_pathDrop
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) (x : QStar)
    (hx : InL x (omegaConfluentPathDrops u v p
      (omegaConfluentWeightedPotential u v p a t))) : x = t := by
  unfold omegaConfluentPathDrops at hx
  cases inL_appL_cases _ _ hx with
  | inl hl =>
      obtain ⟨e, he, heq⟩ := inL_mapL_inv hl
      rw [heq]
      rw [omegaConfluentWeightedPotential_leftDrop u v p a t e he, neg_neg]
  | inr hr =>
      obtain ⟨e, he, heq⟩ := inL_mapL_inv hr
      rw [heq]
      exact omegaConfluentWeightedPotential_rightDrop u v p a t e he

/-- The endpoint difference is exactly the number of primitive path edges
    multiplied by the chosen rational voltage drop. -/
theorem omegaConfluentWeightedPotential_endpointDifference
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) :
    omegaConfluentWeightedPotential u v p a t u +
        -omegaConfluentWeightedPotential u v p a t v =
      natCast (omegaConfluentDistance p) * t := by
  let U := omegaConfluentWeightedPotential u v p a t
  let L := omegaConfluentPathDrops u v p U
  have htel := omegaConfluentPathDrops_sum u v p U
  have heq : sumL L (fun x => x) = sumL L (fun _ => t) := by
    apply sumL_congr
    intro x hx
    exact omegaConfluentWeightedPotential_pathDrop u v p a t x hx
  rw [omegaFiniteSumConstant, omegaConfluentPathDrops_count] at heq
  exact htel.symm.trans heq

/-- The finite primitive energy is exactly `distance × t²`. -/
theorem omegaConfluentWeightedPotential_energyOn
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) :
    omegaEnergyOn TreeN.zero (omegaConfluentWeightedPotential u v p a t)
      (appL (omegaUpEdges u p.leftLength)
        (omegaUpEdges v p.rightLength)) =
      natCast (omegaConfluentDistance p) * (t * t) := by
  let U := omegaConfluentWeightedPotential u v p a t
  let L := omegaConfluentPathDrops u v p U
  have henergy := omegaConfluentPathDrops_energy u v p U
  have heq : sumL L (fun x => x * x) = sumL L (fun _ => t * t) := by
    apply sumL_congr
    intro x hx
    rw [omegaConfluentWeightedPotential_pathDrop u v p a t x hx]
  rw [omegaFiniteSumConstant, omegaConfluentPathDrops_count] at heq
  exact henergy.symm.trans heq

/-- The constructed potential satisfies the GLOBAL energy bound on all
    finite lists of distinct primitive Ω-edges, including arbitrary exteriors. -/
theorem omegaConfluentWeightedPotential_globalBound
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a t : QStar) :
    omegaEnergyBound TreeN.zero (omegaConfluentWeightedPotential u v p a t)
      (natCast (omegaConfluentDistance p) * (t * t)) := by
  let U := omegaConfluentWeightedPotential u v p a t
  let F := appL (omegaUpEdges u p.leftLength)
    (omegaUpEdges v p.rightLength)
  have hsupport : ∀ e, ¬ InL e F → omegaEdgeCost TreeN.zero U e = 𝟘 := by
    intro e he
    unfold omegaEdgeCost
    rw [omegaConfluentWeightedPotential_exteriorDrop u v p a t e he]
    exact zero_mul _
  intro G hG
  have hs := omegaSupportedSum_le F G
    (omegaConfluentPath_edges_nodup u v p) hG
    (omegaEdgeCost TreeN.zero U) (fun e => mul_self_nonneg _) hsupport
  change omegaEnergyOn TreeN.zero U G ≤ omegaEnergyOn TreeN.zero U F at hs
  rw [omegaConfluentWeightedPotential_energyOn] at hs
  exact hs

end Rootless
end LocalStar
