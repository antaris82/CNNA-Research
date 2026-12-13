import Rootless_Global.G340BalancedSectorCoMovingDirichlet
import Rootless_Global.G113IndependentBoundaryFlux
import Rootless_Global.G0j28ExactPrimitiveEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- One finite-energy co-moving move with a verified duplicate-free
    list of selected primitive children. -/
structure OmegaCoMovingMove where
  vertex : OmegaNode TreeN.zero
  children : List TreeN
  distinct : NodupL children
  amount : QStar

/-- A genuine finite superposition of primitive-cut potentials. -/
def omegaFiniteCoMovingPotential (moves : List OmegaCoMovingMove) :
    OmegaNode TreeN.zero → QStar :=
  fun x => sumL moves (fun m => omegaCoMovingPotential m.vertex m.children m.amount x)

/-- Additivity of finite cross energy in the second potential. -/
theorem omegaFiniteCrossEnergy_add_right
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U V W : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCrossEnergy TreeN.zero F U (fun x => V x + W x) =
      omegaFiniteCrossEnergy TreeN.zero F U V +
        omegaFiniteCrossEnergy TreeN.zero F U W := by
  have hfun : (fun x => V x + W x) =
      (fun x => V x + (𝟙 : QStar) * W x) := by
    funext x
    rw [one_mul]
  rw [hfun, omegaFiniteCrossEnergy_add_scaled_right, one_mul]

/-- Finite cross energy commutes with a pointwise finite sum. -/
theorem omegaFiniteCrossEnergy_sumL_right {α : Type}
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (moves : List α)
    (W : α → OmegaNode TreeN.zero → QStar) :
    omegaFiniteCrossEnergy TreeN.zero F U
      (fun x => sumL moves (fun m => W m x)) =
    sumL moves (fun m => omegaFiniteCrossEnergy TreeN.zero F U (W m)) := by
  induction moves with
  | nil =>
      unfold omegaFiniteCrossEnergy
      apply sumL_eq_zero
      intro e _
      change omegaEdgeDrop TreeN.zero U e *
          omegaEdgeDrop TreeN.zero (fun _ => (𝟘 : QStar)) e = 𝟘
      rw [omegaEdgeDrop_const, mul_zero]
  | cons m ms ih =>
      change omegaFiniteCrossEnergy TreeN.zero F U
          (fun x => W m x + sumL ms (fun a => W a x)) =
        omegaFiniteCrossEnergy TreeN.zero F U (W m) +
          sumL ms (fun a => omegaFiniteCrossEnergy TreeN.zero F U (W a))
      rw [omegaFiniteCrossEnergy_add_right, ih]

/-- A finite sum of the actual Ω cut potentials has finite gradient
    support, even if several local stars overlap. -/
theorem omegaFiniteCoMoving_finiteGradient (moves : List OmegaCoMovingMove) :
    omegaFiniteGradient TreeN.zero (omegaFiniteCoMovingPotential moves) := by
  induction moves with
  | nil =>
      refine ⟨[], ?_⟩
      intro e _
      exact omegaEdgeDrop_const TreeN.zero 𝟘 e
  | cons m ms ih =>
      change omegaFiniteGradient TreeN.zero
        (fun x => omegaCoMovingPotential m.vertex m.children m.amount x +
          omegaFiniteCoMovingPotential ms x)
      exact omegaFiniteGradient_add TreeN.zero
        (omegaCoMovingPotential m.vertex m.children m.amount)
        (omegaFiniteCoMovingPotential ms)
        (omegaCoMovingPotential_finiteGradient m.vertex m.children m.amount) ih

/-- The finite family has an attained, rational exact global primitive
    energy. No pairwise disjointness of its moves is required. -/
theorem omegaFiniteCoMoving_exactEnergy_exists (moves : List OmegaCoMovingMove) :
    ∃ E : QStar,
      OmegaExactPrimitiveEnergy TreeN.zero (omegaFiniteCoMovingPotential moves) E :=
  omegaFiniteGradient_exactPrimitiveEnergy_exists TreeN.zero
    (omegaFiniteCoMovingPotential moves) (omegaFiniteCoMoving_finiteGradient moves)

/-- Extend a single Kirchhoff cross-energy cancellation from its marked
    star to every duplicate-free finite observation covering that star. -/
theorem omegaCoMoving_cross_zero_onCover
    (U : OmegaNode TreeN.zero → QStar) (m : OmegaCoMovingMove)
    (hK : omegaSelectedNodeKirchhoff U m.vertex m.children)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hCover : ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) →
      InL e F) :
    omegaFiniteCrossEnergy TreeN.zero F U
      (omegaCoMovingPotential m.vertex m.children m.amount) = 𝟘 := by
  have hS : NodupL (omegaCoMovingCenterEdges m.vertex m.children) :=
    omegaCoMovingCenterEdges_nodup m.vertex m.children m.distinct
  have hOutside : ∀ e,
      ¬ InL e (omegaCoMovingCenterEdges m.vertex m.children) →
      omegaEdgeDrop TreeN.zero
        (omegaCoMovingPotential m.vertex m.children m.amount) e = 𝟘 :=
    omegaCoMovingPotential_outside_drop m.vertex m.children m.amount
  have hh : omegaFiniteCrossEnergy TreeN.zero
      (omegaCoMovingCenterEdges m.vertex m.children) U
      (omegaCoMovingPotential m.vertex m.children m.amount) =
      omegaFiniteCrossEnergy TreeN.zero F U
        (omegaCoMovingPotential m.vertex m.children m.amount) := by
    unfold omegaFiniteCrossEnergy
    apply sumL_sub_carrier hS hF hCover
    intro e _ he
    rw [hOutside e he, mul_zero]
  rw [← hh]
  exact omegaCoMovingCrossEnergy_zero U m.vertex m.children
    m.distinct m.amount hK

/-- Every term is Kirchhoff-orthogonal to U, hence so is their finite sum.
    The component stars may share primitive edges. -/
theorem omegaFiniteCoMoving_cross_zero
    (U : OmegaNode TreeN.zero → QStar)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hK : ∀ m, InL m moves → omegaSelectedNodeKirchhoff U m.vertex m.children)
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) :
    omegaFiniteCrossEnergy TreeN.zero F U
      (omegaFiniteCoMovingPotential moves) = 𝟘 := by
  unfold omegaFiniteCoMovingPotential
  rw [omegaFiniteCrossEnergy_sumL_right]
  apply sumL_eq_zero
  intro m hm
  exact omegaCoMoving_cross_zero_onCover U m (hK m hm) F hF (hCover m hm)

/-- The full quadratic gap includes all interactions among overlapping
    moves: it is the energy of the sum, not the sum of the energies. -/
theorem omegaFiniteCoMoving_energyGap
    (U : OmegaNode TreeN.zero → QStar)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hK : ∀ m, InL m moves → omegaSelectedNodeKirchhoff U m.vertex m.children)
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) :
    omegaEnergyOn TreeN.zero
      (fun x => U x + omegaFiniteCoMovingPotential moves x) F =
    omegaEnergyOn TreeN.zero U F +
      omegaEnergyOn TreeN.zero (omegaFiniteCoMovingPotential moves) F := by
  have h := omegaEnergyOn_add_scaled TreeN.zero F U
    (omegaFiniteCoMovingPotential moves) 𝟙
  rw [omegaFiniteCoMoving_cross_zero U moves F hF hK hCover,
    mul_zero, add_zero] at h
  simp only [one_mul] at h ⊢
  exact h

/-- The harmonic reference is an energy minimizer within this concrete
    finite-dimensional family of side-preserving moves, not within all
    globally fixed-end variations. -/
theorem omegaFiniteCoMoving_le_energy
    (U : OmegaNode TreeN.zero → QStar)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hK : ∀ m, InL m moves → omegaSelectedNodeKirchhoff U m.vertex m.children)
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) :
    omegaEnergyOn TreeN.zero U F ≤
      omegaEnergyOn TreeN.zero
        (fun x => U x + omegaFiniteCoMovingPotential moves x) F := by
  rw [omegaFiniteCoMoving_energyGap U moves F hF hK hCover]
  have hn := omegaEnergyOn_nonneg TreeN.zero (omegaFiniteCoMovingPotential moves) F
  have hh := add_le_add_left (omegaEnergyOn TreeN.zero U F) hn
  rw [add_zero] at hh
  exact hh

/-- For two moves the interaction term remains visible. -/
theorem omegaCoMoving_two_energy_interaction
    (m n : OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero
      (fun x => omegaCoMovingPotential m.vertex m.children m.amount x +
        omegaCoMovingPotential n.vertex n.children n.amount x) F =
    omegaEnergyOn TreeN.zero
      (omegaCoMovingPotential m.vertex m.children m.amount) F +
      (𝟙 + 𝟙) * omegaFiniteCrossEnergy TreeN.zero F
        (omegaCoMovingPotential m.vertex m.children m.amount)
        (omegaCoMovingPotential n.vertex n.children n.amount) +
      omegaEnergyOn TreeN.zero
        (omegaCoMovingPotential n.vertex n.children n.amount) F := by
  have h := omegaEnergyOn_add_scaled TreeN.zero F
    (omegaCoMovingPotential m.vertex m.children m.amount)
    (omegaCoMovingPotential n.vertex n.children n.amount) 𝟙
  simp only [one_mul] at h ⊢
  exact h

end Rootless
end LocalStar
