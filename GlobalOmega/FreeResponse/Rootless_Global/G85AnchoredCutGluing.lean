import Rootless_Global.G84ForeignBranchAvoidance
import Rootless_Global.G49FiniteCutQuadraticEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A primitive cut has the same value at endpoints not separated by it. -/
theorem omegaPrimitiveCutPotential_eq_of_unseparated
    (e : OmegaOrientedEdge TreeN.zero) (d : QStar)
    (w x : OmegaNode TreeN.zero)
    (h : ¬ omegaEdgeSeparatesTerminals e.1 e.2 w x) :
    omegaPrimitiveCutPotential e.1 e.2 𝟘 d w =
      omegaPrimitiveCutPotential e.1 e.2 𝟘 d x := by
  letI : Decidable (OmegaInCone TreeN.zero
      (omegaStep TreeN.zero e.1 e.2) w) :=
    omegaConeDecidable (omegaStep TreeN.zero e.1 e.2) w
  letI : Decidable (OmegaInCone TreeN.zero
      (omegaStep TreeN.zero e.1 e.2) x) :=
    omegaConeDecidable (omegaStep TreeN.zero e.1 e.2) x
  by_cases hw : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) w
  · have hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x := by
      by_cases hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x
      · exact hx
      · exact (h (Or.inr ⟨hw, hx⟩)).elim
    rw [omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 d w hw,
      omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 d x hx]
  · have hx : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x := by
      intro hx
      exact h (Or.inl ⟨hw, hx⟩)
    rw [omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 d w hw,
      omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 d x hx]

/-- The entire finite cut contribution is constant across an unseparated
    pair of vertices. -/
theorem omegaFiniteCutSum_eq_of_unseparated
    (w x : OmegaNode TreeN.zero)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (h : ∀ p, InL p C →
      ¬ omegaEdgeSeparatesTerminals p.1.1 p.1.2 w x) :
    omegaFiniteCutSum 𝟘 C w = omegaFiniteCutSum 𝟘 C x := by
  unfold omegaFiniteCutSum
  apply congrArg (fun z : QStar => 𝟘 + z)
  apply sumL_congr
  intro p hp
  exact omegaPrimitiveCutPotential_eq_of_unseparated
    p.1 p.2 w x (h p hp)

/-- Cut superposition preserves primitive coefficients; the baseline is
    counted only once. -/
theorem omegaFiniteCutSum_appL
    (a : QStar)
    (C D : List (OmegaOrientedEdge TreeN.zero × QStar))
    (x : OmegaNode TreeN.zero) :
    omegaFiniteCutSum a (appL C D) x =
      omegaFiniteCutSum a C x + omegaFiniteCutSum 𝟘 D x := by
  unfold omegaFiniteCutSum
  rw [sumL_appL, zero_add, add_assoc]

theorem omegaFiniteCutSum_shift
    (a : QStar) (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (x : OmegaNode TreeN.zero) :
    omegaFiniteCutSum a C x = a + omegaFiniteCutSum 𝟘 C x := by
  unfold omegaFiniteCutSum
  rw [zero_add]

/-- A global potential whose cut coefficients are explicitly listed and
    whose value at the chosen junction is exactly t. -/
def omegaFiniteCutGlue (w : OmegaNode TreeN.zero) (t : QStar)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (x : OmegaNode TreeN.zero) : QStar :=
  omegaFiniteCutSum (t + -omegaFiniteCutSum 𝟘 C w) C x

theorem omegaFiniteCutGlue_junction
    (w : OmegaNode TreeN.zero) (t : QStar)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar)) :
    omegaFiniteCutGlue w t C w = t := by
  unfold omegaFiniteCutGlue
  rw [omegaFiniteCutSum_shift]
  rw [add_assoc, neg_add_cancel, add_zero]

/-- Pure additive cancellation, required to eliminate foreign-branch
    contributions after the common junction value has been fixed. -/
private theorem omegaCutGlue_cancel (t a b c : QStar) :
    (t + -(a + b)) + c + b = (t + -a) + c := by
  calc
    (t + -(a + b)) + c + b =
        (t + -a) + ((-b + b) + c) := by
      rw [neg_add, ← add_assoc t (-a) (-b),
        add_assoc ((t + -a) + -b) c b,
        add_assoc (t + -a) (-b) (c + b),
        add_comm c b, ← add_assoc (-b) b c]
    _ = (t + -a) + c := by
      rw [neg_add_cancel, zero_add]

/-- A foreign list cannot change terminal values of an anchored component,
    provided none of its primitive cuts separates junction and terminal. -/
theorem omegaFiniteCutGlue_trace_of_unseparated
    (w x : OmegaNode TreeN.zero) (t : QStar)
    (C D : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hD : ∀ p, InL p D →
      ¬ omegaEdgeSeparatesTerminals p.1.1 p.1.2 w x) :
    omegaFiniteCutGlue w t (appL C D) x =
      omegaFiniteCutGlue w t C x := by
  have hEq : omegaFiniteCutSum 𝟘 D x = omegaFiniteCutSum 𝟘 D w :=
    (omegaFiniteCutSum_eq_of_unseparated w x D hD).symm
  unfold omegaFiniteCutGlue
  rw [omegaFiniteCutSum_appL 𝟘 C D w,
    omegaFiniteCutSum_appL
      (t + -(omegaFiniteCutSum 𝟘 C w + omegaFiniteCutSum 𝟘 D w)) C D x,
    omegaFiniteCutSum_shift
      (t + -(omegaFiniteCutSum 𝟘 C w + omegaFiniteCutSum 𝟘 D w)) C x,
    omegaFiniteCutSum_shift (t + -omegaFiniteCutSum 𝟘 C w) C x, hEq]
  exact omegaCutGlue_cancel t (omegaFiniteCutSum 𝟘 C w)
    (omegaFiniteCutSum 𝟘 D w) (omegaFiniteCutSum 𝟘 C x)

/-- The order of two finite coefficient lists has no influence on their
    anchored potential, even before imposing disjointness. -/
theorem omegaFiniteCutGlue_appL_comm
    (w x : OmegaNode TreeN.zero) (t : QStar)
    (C D : List (OmegaOrientedEdge TreeN.zero × QStar)) :
    omegaFiniteCutGlue w t (appL C D) x =
      omegaFiniteCutGlue w t (appL D C) x := by
  unfold omegaFiniteCutGlue
  rw [omegaFiniteCutSum_appL 𝟘 C D w,
    omegaFiniteCutSum_appL 𝟘 D C w,
    add_comm (omegaFiniteCutSum 𝟘 C w) (omegaFiniteCutSum 𝟘 D w)]
  rw [omegaFiniteCutSum_appL
      (t + -(omegaFiniteCutSum 𝟘 D w + omegaFiniteCutSum 𝟘 C w)) C D x,
    omegaFiniteCutSum_appL
      (t + -(omegaFiniteCutSum 𝟘 D w + omegaFiniteCutSum 𝟘 C w)) D C x,
    omegaFiniteCutSum_shift
      (t + -(omegaFiniteCutSum 𝟘 D w + omegaFiniteCutSum 𝟘 C w)) C x,
    omegaFiniteCutSum_shift
      (t + -(omegaFiniteCutSum 𝟘 D w + omegaFiniteCutSum 𝟘 C w)) D x,
    add_assoc _ (omegaFiniteCutSum 𝟘 C x), add_assoc _ (omegaFiniteCutSum 𝟘 D x),
    add_comm (omegaFiniteCutSum 𝟘 C x) (omegaFiniteCutSum 𝟘 D x)]

/-- A finite glued potential has the exact sum of the two component
    energies when the two edge supports are individually nodup and disjoint. -/
theorem omegaFiniteCutGlue_energy_appL
    (w : OmegaNode TreeN.zero) (t : QStar)
    (C D : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hC : NodupL (mapL Prod.fst C))
    (hD : NodupL (mapL Prod.fst D))
    (hdisj : ∀ e, InL e (mapL Prod.fst C) →
      InL e (mapL Prod.fst D) → False) :
    omegaEnergyOn TreeN.zero (omegaFiniteCutGlue w t (appL C D))
        (mapL Prod.fst (appL C D)) =
      sumL C (fun p => p.2 * p.2) +
        sumL D (fun p => p.2 * p.2) := by
  have hCD : NodupL (mapL Prod.fst (appL C D)) := by
    rw [mapL_appL]
    exact nodup_appL_of_disj (mapL Prod.fst C) (mapL Prod.fst D)
      hC hD hdisj
  change omegaEnergyOn TreeN.zero
      (omegaFiniteCutSum
        (t + -omegaFiniteCutSum 𝟘 (appL C D) w) (appL C D))
      (mapL Prod.fst (appL C D)) = _
  calc
    omegaEnergyOn TreeN.zero
        (omegaFiniteCutSum
          (t + -omegaFiniteCutSum 𝟘 (appL C D) w) (appL C D))
        (mapL Prod.fst (appL C D)) =
      sumL (appL C D) (fun p => p.2 * p.2) :=
        omegaFiniteCutSum_energyOn_exact _ (appL C D) hCD
    _ = sumL C (fun p => p.2 * p.2) +
          sumL D (fun p => p.2 * p.2) := sumL_appL C D _

/-- The glued finite-cut candidate has a global energy bound with the
    *exact* coefficient energy, not just an unspecified finite bound. -/
theorem omegaFiniteCutGlue_globalBound_exact
    (w : OmegaNode TreeN.zero) (t : QStar)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hC : NodupL (mapL Prod.fst C)) :
    omegaEnergyBound TreeN.zero (omegaFiniteCutGlue w t C)
      (sumL C (fun p => p.2 * p.2)) := by
  have hout : ∀ e, ¬ InL e (mapL Prod.fst C) →
      omegaEdgeDrop TreeN.zero (omegaFiniteCutGlue w t C) e = 𝟘 := by
    intro e he
    unfold omegaFiniteCutGlue
    exact omegaFiniteCutSum_noExterior _ C e he
  have hb := omegaFiniteGradient_energyBound TreeN.zero
    (omegaFiniteCutGlue w t C) (mapL Prod.fst C) hout
  have heq :
      sumL (FTree.dedupL (mapL Prod.fst C))
        (omegaEdgeCost TreeN.zero (omegaFiniteCutGlue w t C)) =
      sumL C (fun p => p.2 * p.2) := by
    change omegaEnergyOn TreeN.zero (omegaFiniteCutGlue w t C)
      (FTree.dedupL (mapL Prod.fst C)) = _
    calc
      omegaEnergyOn TreeN.zero (omegaFiniteCutGlue w t C)
          (FTree.dedupL (mapL Prod.fst C)) =
        omegaEnergyOn TreeN.zero (omegaFiniteCutGlue w t C)
          (mapL Prod.fst C) := by
            apply omegaEnergyOn_perm TreeN.zero (omegaFiniteCutGlue w t C)
              (FTree.dedupL (mapL Prod.fst C)) (mapL Prod.fst C)
              (FTree.nodup_dedupL _) hC
            intro e
            exact FTree.mem_dedupL (mapL Prod.fst C) e
      _ = sumL C (fun p => p.2 * p.2) := by
            unfold omegaFiniteCutGlue
            exact omegaFiniteCutSum_energyOn_exact _ C hC
  rw [heq] at hb
  exact hb

/-- Concrete geometric trace preservation for two distinct Omega branch
    keys, using G83 rather than a postulated disjointness assumption. -/
theorem omegaBranchGroup_twoCutGlue_trace
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w key vs))
    (U V : OmegaNode TreeN.zero → QStar) (t : QStar) :
    omegaFiniteCutGlue w t
      (appL
        (omegaGradientCutCoordinates U
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
        (omegaGradientCutCoordinates V
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))) x =
    omegaFiniteCutGlue w t
      (omegaGradientCutCoordinates U
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) x := by
  apply omegaFiniteCutGlue_trace_of_unseparated
  intro p hp
  have he : InL p.1 (omegaComputedTerminalHullEdges w
      (omegaBranchGroup w other vs)) := by
    rw [← omegaGradientCutCoordinates_edges V
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs))]
    exact inL_mapL Prod.fst hp
  exact omegaBranchGroup_foreign_edge_not_separating
    w vs key other hko x hx p.1 he

/-- The corresponding geometrically disjoint two-group cut sum has exactly
    additive energy, counted once per original primitive edge. -/
theorem omegaBranchGroup_twoCutGlue_energy
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (U V : OmegaNode TreeN.zero → QStar) (t : QStar) :
    let C := omegaGradientCutCoordinates U
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
    let D := omegaGradientCutCoordinates V
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs))
    omegaEnergyOn TreeN.zero (omegaFiniteCutGlue w t (appL C D))
      (mapL Prod.fst (appL C D)) =
        sumL C (fun p => p.2 * p.2) +
          sumL D (fun p => p.2 * p.2) := by
  dsimp only
  apply omegaFiniteCutGlue_energy_appL
  · rw [omegaGradientCutCoordinates_edges]
    exact omegaComputedTerminalHullEdges_nodup w (omegaBranchGroup w key vs)
  · rw [omegaGradientCutCoordinates_edges]
    exact omegaComputedTerminalHullEdges_nodup w (omegaBranchGroup w other vs)
  · intro e he hd
    rw [omegaGradientCutCoordinates_edges] at he hd
    exact hko (omegaBranchGroup_hull_edges_same_key
      w vs key other e he hd)


/-- The combined cut potential actually reproduces the prescribed terminal
    value of the first component, if that component has junction value t.
    It is not merely a comparison of two artificially defined cut sums. -/
theorem omegaBranchGroup_twoCutGlue_reproduces_trace
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w key vs))
    (U V : OmegaNode TreeN.zero → QStar) (t : QStar)
    (hUw : U w = t) :
    omegaFiniteCutGlue w t
      (appL
        (omegaGradientCutCoordinates U
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
        (omegaGradientCutCoordinates V
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))) x =
      U x := by
  calc
    omegaFiniteCutGlue w t
        (appL
          (omegaGradientCutCoordinates U
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
          (omegaGradientCutCoordinates V
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))) x =
        omegaFiniteCutGlue w t
          (omegaGradientCutCoordinates U
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) x :=
      omegaBranchGroup_twoCutGlue_trace w vs key other hko x hx U V t
    _ = omegaFiniteCutTruncation w
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) U x := by
      unfold omegaFiniteCutGlue omegaFiniteCutTruncation
      rw [hUw]
    _ = U x :=
      omegaComputedTerminalHull_trace_preserved w
        (omegaBranchGroup w key vs) U x hx

/-- Trace preservation of the second group follows by the proved
    coefficient-order symmetry, not by privileging the first branch. -/
theorem omegaBranchGroup_twoCutGlue_reproduces_second_trace
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (y : OmegaNode TreeN.zero)
    (hy : InL y (omegaBranchGroup w other vs))
    (U V : OmegaNode TreeN.zero → QStar) (t : QStar)
    (hVw : V w = t) :
    omegaFiniteCutGlue w t
      (appL
        (omegaGradientCutCoordinates U
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
        (omegaGradientCutCoordinates V
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))) y =
      V y := by
  calc
    omegaFiniteCutGlue w t
        (appL
          (omegaGradientCutCoordinates U
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
          (omegaGradientCutCoordinates V
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))) y =
      omegaFiniteCutGlue w t
        (appL
          (omegaGradientCutCoordinates V
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))
          (omegaGradientCutCoordinates U
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))) y :=
      omegaFiniteCutGlue_appL_comm w y t _ _
    _ = V y := omegaBranchGroup_twoCutGlue_reproduces_trace
      w vs other key (fun h => hko h.symm) y hy V U t hVw

/-- The concrete two-branch candidate simultaneously satisfies the common
    junction value and both separate sets of terminal constraints. -/
theorem omegaBranchGroup_twoCutGlue_all_traces
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (U V : OmegaNode TreeN.zero → QStar) (t : QStar)
    (hUw : U w = t) (hVw : V w = t) :
    let C := omegaGradientCutCoordinates U
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
    let D := omegaGradientCutCoordinates V
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs))
    omegaFiniteCutGlue w t (appL C D) w = t ∧
      (∀ x, InL x (omegaBranchGroup w key vs) →
        omegaFiniteCutGlue w t (appL C D) x = U x) ∧
      (∀ y, InL y (omegaBranchGroup w other vs) →
        omegaFiniteCutGlue w t (appL C D) y = V y) := by
  dsimp only
  refine ⟨omegaFiniteCutGlue_junction w t _, ?_, ?_⟩
  · intro x hx
    exact omegaBranchGroup_twoCutGlue_reproduces_trace
      w vs key other hko x hx U V t hUw
  · intro y hy
    exact omegaBranchGroup_twoCutGlue_reproduces_second_trace
      w vs key other hko y hy U V t hVw

/-- Exact energy of the glued potential in terms of the original branch
    potentials, rather than a merely syntactic coefficient-square sum. -/
theorem omegaBranchGroup_twoCutGlue_energy_hulls
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (U V : OmegaNode TreeN.zero → QStar) (t : QStar) :
    let F := omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)
    let G := omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)
    let C := omegaGradientCutCoordinates U F
    let D := omegaGradientCutCoordinates V G
    omegaEnergyOn TreeN.zero (omegaFiniteCutGlue w t (appL C D))
      (mapL Prod.fst (appL C D)) =
        omegaEnergyOn TreeN.zero U F + omegaEnergyOn TreeN.zero V G := by
  dsimp only
  calc
    omegaEnergyOn TreeN.zero
        (omegaFiniteCutGlue w t
          (appL
            (omegaGradientCutCoordinates U
              (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
            (omegaGradientCutCoordinates V
              (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))))
        (mapL Prod.fst
          (appL
            (omegaGradientCutCoordinates U
              (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
            (omegaGradientCutCoordinates V
              (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs))))) =
      sumL (omegaGradientCutCoordinates U
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
          (fun p => p.2 * p.2) +
      sumL (omegaGradientCutCoordinates V
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))
          (fun p => p.2 * p.2) :=
      omegaBranchGroup_twoCutGlue_energy w vs key other hko U V t
    _ = omegaEnergyOn TreeN.zero U
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) +
        omegaEnergyOn TreeN.zero V
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)) := by
      rw [omegaComputedHull_energySquares w (omegaBranchGroup w key vs) U,
        omegaComputedHull_energySquares w (omegaBranchGroup w other vs) V]
      rfl

end Rootless
end LocalStar
