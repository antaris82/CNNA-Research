import Rootless_Global.G344BalancedFiniteCoMovingVariations
import Rootless_Global.G26PrimitiveGradientUniqueness
import Rootless_Global.G35ConfluentPathNoRepeat
import Rootless_Global.G30ConfluentSearch

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Outside the entire descendant cone of the moved centre, both its
    incoming cut and every selected outgoing cut evaluate to zero. -/
theorem omegaCoMovingPotential_outsideCone_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (t : QStar)
    (x : OmegaNode TreeN.zero)
    (hx : ¬ OmegaInCone TreeN.zero v x) :
    omegaCoMovingPotential v cs t x = 𝟘 := by
  have hIncoming : ¬ OmegaInCone TreeN.zero
      (omegaStep TreeN.zero (omegaParent TreeN.zero v)
        (omegaIncoming TreeN.zero v)) x := by
    rw [omegaStep_parent]
    exact hx
  have hChild : ∀ c : TreeN,
      ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x := by
    intro c hc
    apply hx
    exact omegaConfluentCone_trans v (omegaStep TreeN.zero v c) x
      ⟨[c], rfl⟩ hc
  have hsum : sumL (mapL (fun c => ((v, c), -t)) cs)
      (fun p => omegaPrimitiveCutPotential p.1.1 p.1.2 𝟘 p.2 x) = 𝟘 := by
    apply sumL_eq_zero
    intro p hp
    obtain ⟨c, _, he⟩ := inL_mapL_inv hp
    rw [he]
    exact omegaPrimitiveCutPotential_outside v c 𝟘 (-t) x (hChild c)
  change (𝟘 : QStar) +
    (omegaPrimitiveCutPotential (omegaParent TreeN.zero v)
        (omegaIncoming TreeN.zero v) 𝟘 t x +
      sumL (mapL (fun c => ((v, c), -t)) cs)
        (fun p => omegaPrimitiveCutPotential p.1.1 p.1.2 𝟘 p.2 x)) = 𝟘
  rw [omegaPrimitiveCutPotential_outside
    (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) 𝟘 t x hIncoming,
    hsum, add_zero, zero_add]

/-- Each *finite* co-moving superposition has a genuinely zero common
    anchor. This rules out a hidden nonzero constant (gauge) variation.
    The anchor is the parent of a common ancestor of all moved centres. -/
theorem omegaFiniteCoMoving_zero_anchor
    (moves : List OmegaCoMovingMove) :
    ∃ a : OmegaNode TreeN.zero, omegaFiniteCoMovingPotential moves a = 𝟘 := by
  obtain ⟨z, hz⟩ :=
    omega_finite_common_ancestor (mapL (fun m : OmegaCoMovingMove => m.vertex) moves)
  let base : OmegaNode TreeN.zero := OmegaNode.spine z
  let a : OmegaNode TreeN.zero := omegaParent TreeN.zero base
  have hstep : omegaStep TreeN.zero a (omegaIncoming TreeN.zero base) = base :=
    omegaStep_parent TreeN.zero base
  have hback : ¬ OmegaInCone TreeN.zero base a := by
    have h := omega_not_inCone_child_parent TreeN.zero a
      (omegaIncoming TreeN.zero base)
    rw [hstep] at h
    exact h
  refine ⟨a, ?_⟩
  unfold omegaFiniteCoMovingPotential
  apply sumL_eq_zero
  intro m hm
  apply omegaCoMovingPotential_outsideCone_zero
  intro hCone
  apply hback
  exact omegaConfluentCone_trans base m.vertex a
    (hz m.vertex (inL_mapL (fun m : OmegaCoMovingMove => m.vertex) hm)) hCone

private theorem omegaCoMovingDrop_add
    (U V : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (fun x => U x + V x) e =
      omegaEdgeDrop TreeN.zero U e + omegaEdgeDrop TreeN.zero V e := by
  unfold omegaEdgeDrop omegaOutFlux
  rw [neg_add, add_add_add_comm]

/-- A covering finite probe contains every nonzero primitive gradient
    of the finite superposition. Overlapping stars are allowed. -/
theorem omegaFiniteCoMoving_drop_zero_outside_cover :
    ∀ (moves : List OmegaCoMovingMove)
      (F : List (OmegaOrientedEdge TreeN.zero)),
      (∀ m, InL m moves →
        ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) →
      ∀ e, ¬ InL e F →
        omegaEdgeDrop TreeN.zero (omegaFiniteCoMovingPotential moves) e = 𝟘 := by
  intro moves
  induction moves with
  | nil =>
      intro F hCover e he
      change omegaEdgeDrop TreeN.zero (fun _ => (𝟘 : QStar)) e = 𝟘
      exact omegaEdgeDrop_const TreeN.zero 𝟘 e
  | cons m ms ih =>
      intro F hCover e he
      have hMove : ¬ InL e (omegaCoMovingCenterEdges m.vertex m.children) := by
        intro hm
        exact he (hCover m (Or.inl rfl) e hm)
      have hTail : omegaEdgeDrop TreeN.zero
          (omegaFiniteCoMovingPotential ms) e = 𝟘 := by
        apply ih F
          (fun n hn d hd => hCover n (Or.inr hn) d hd) e he
      change omegaEdgeDrop TreeN.zero
        (fun x => omegaCoMovingPotential m.vertex m.children m.amount x +
          omegaFiniteCoMovingPotential ms x) e = 𝟘
      rw [omegaCoMovingDrop_add,
        omegaCoMovingPotential_outside_drop m.vertex m.children m.amount e hMove,
        hTail, add_zero]

/-- Zero sum of squared primitive drops implies each observed drop is zero.
    Unlike a norm argument this uses only the Foundation's rational order. -/
theorem omegaEnergyOn_zero_drop
    (V : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hEnergy : omegaEnergyOn TreeN.zero V F = 𝟘)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    omegaEdgeDrop TreeN.zero V e = 𝟘 := by
  have hs : sumL F (omegaEdgeCost TreeN.zero V) = 𝟘 := hEnergy
  have hz := sumL_eq_zero_nonneg
    (fun d _ => mul_self_nonneg (omegaEdgeDrop TreeN.zero V d)) hs e he
  change omegaEdgeDrop TreeN.zero V e * omegaEdgeDrop TreeN.zero V e = 𝟘 at hz
  exact eq_zero_of_mul_self_eq_zero hz

/-- A zero-energy finite co-moving superposition is the zero *potential*,
    not merely a constant. The gauge is fixed by its proved zero anchor. -/
theorem omegaFiniteCoMoving_zeroEnergy_rigidity
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F)
    (hEnergy : omegaEnergyOn TreeN.zero (omegaFiniteCoMovingPotential moves) F = 𝟘)
    (x : OmegaNode TreeN.zero) :
    omegaFiniteCoMovingPotential moves x = 𝟘 := by
  let V := omegaFiniteCoMovingPotential moves
  have hDrops : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaEdgeDrop TreeN.zero V e = 𝟘 := by
    intro e
    haveI : Decidable (InL e F) :=
      decidable_of_iff _ (memB_iff e F)
    by_cases he : InL e F
    · exact omegaEnergyOn_zero_drop V F hEnergy e he
    · exact omegaFiniteCoMoving_drop_zero_outside_cover moves F hCover e he
  obtain ⟨a, ha⟩ := omegaFiniteCoMoving_zero_anchor moves
  have hEq : V = (fun _ => (𝟘 : QStar)) := by
    apply omegaPotential_eq_of_anchor_and_drops V (fun _ => 𝟘) a
    · exact ha
    · intro e
      rw [hDrops e, omegaEdgeDrop_const]
  exact congrArg (fun f : OmegaNode TreeN.zero → QStar => f x) hEq

/-- A finite co-moving competitor has the same energy as a Kirchhoff
    reference if and only if its *total potential* is identically zero.
    Parameters of overlapping moves need not be individually unique. -/
theorem omegaFiniteCoMoving_energy_eq_iff_zero
    (U : OmegaNode TreeN.zero → QStar)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hK : ∀ m, InL m moves → omegaSelectedNodeKirchhoff U m.vertex m.children)
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) :
    (omegaEnergyOn TreeN.zero
      (fun x => U x + omegaFiniteCoMovingPotential moves x) F =
        omegaEnergyOn TreeN.zero U F) ↔
      (∀ x, omegaFiniteCoMovingPotential moves x = 𝟘) := by
  constructor
  · intro hEq
    have hGap := omegaFiniteCoMoving_energyGap U moves F hF hK hCover
    rw [hEq] at hGap
    have h0 : omegaEnergyOn TreeN.zero U F +
        omegaEnergyOn TreeN.zero (omegaFiniteCoMovingPotential moves) F =
          omegaEnergyOn TreeN.zero U F + 𝟘 := by
      rw [add_zero]
      exact hGap.symm
    have hEnergy : omegaEnergyOn TreeN.zero
        (omegaFiniteCoMovingPotential moves) F = 𝟘 := add_left_cancel h0
    exact omegaFiniteCoMoving_zeroEnergy_rigidity moves F hCover hEnergy
  · intro hZero
    have hFun : (fun x => U x + omegaFiniteCoMovingPotential moves x) = U := by
      funext x
      rw [hZero x, add_zero]
    rw [hFun]

/-- Strict energy increase follows from any witness that the resulting
    total variation is nonzero; no independence of move parameters is assumed. -/
theorem omegaFiniteCoMoving_strict_energy
    (U : OmegaNode TreeN.zero → QStar)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hK : ∀ m, InL m moves → omegaSelectedNodeKirchhoff U m.vertex m.children)
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F)
    (x : OmegaNode TreeN.zero)
    (hNonzero : omegaFiniteCoMovingPotential moves x ≠ 𝟘) :
    omegaEnergyOn TreeN.zero U F <
      omegaEnergyOn TreeN.zero
        (fun y => U y + omegaFiniteCoMovingPotential moves y) F := by
  have hLe := omegaFiniteCoMoving_le_energy U moves F hF hK hCover
  apply lt_of_le_of_ne hLe
  intro hEq
  apply hNonzero
  exact (omegaFiniteCoMoving_energy_eq_iff_zero U moves F hF hK hCover).mp
    hEq.symm x

/-- Strictness for the existing rational sector dipole, on every covering
    primitive observation and for any nonzero resulting co-moving potential. -/
theorem omegaSectorDipole_finiteCoMoving_strict_energy
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hChildren : ∀ m, InL m moves →
      m.children = omegaSelectedChildIndices (TreeN.succ b))
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F)
    (x : OmegaNode TreeN.zero)
    (hNonzero : omegaFiniteCoMovingPotential moves x ≠ 𝟘) :
    omegaEnergyOn TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) F <
      omegaEnergyOn TreeN.zero
        (fun y => omegaBalancedSidePotential (TreeN.succ b) z label
          omegaSectorDipole y + omegaFiniteCoMovingPotential moves y) F := by
  apply omegaFiniteCoMoving_strict_energy
    (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
    moves F hF
  · intro m hm
    rw [hChildren m hm]
    exact omegaBalancedSide_selectedNodeKirchhoff
      (TreeN.succ b) z label omegaSectorDipole
      (omegaSectorDipole_balanced b) m.vertex
  · exact hCover
  · exact hNonzero

end Rootless
end LocalStar
