import Rootless_Global.G0j37GeneralEnergyCauchyPotential
import Foundation.OrderEstimates

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaGeneralTwo : QStar := 𝟙 + 𝟙

theorem omegaGeneral_square_triangle (a b : QStar) :
    (a + b) * (a + b) ≤
      omegaGeneralTwo * (a * a) + omegaGeneralTwo * (b * b) := by
  have h := Energy.edge_upper (-b) a
  rw [neg_neg, neg_mul_neg] at h
  exact h

theorem omegaGeneral_energyOn_triangle
    (A B : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun v => A v + B v) F ≤
      omegaGeneralTwo * omegaEnergyOn TreeN.zero A F +
        omegaGeneralTwo * omegaEnergyOn TreeN.zero B F := by
  unfold omegaEnergyOn
  calc
    sumL F (omegaEdgeCost TreeN.zero (fun v => A v + B v)) ≤
        sumL F (fun e =>
          omegaGeneralTwo * omegaEdgeCost TreeN.zero A e +
            omegaGeneralTwo * omegaEdgeCost TreeN.zero B e) := by
      apply sumL_le
      intro e _
      change
        omegaEdgeDrop TreeN.zero (fun v => A v + B v) e *
          omegaEdgeDrop TreeN.zero (fun v => A v + B v) e ≤
        omegaGeneralTwo * (omegaEdgeDrop TreeN.zero A e * omegaEdgeDrop TreeN.zero A e) +
          omegaGeneralTwo * (omegaEdgeDrop TreeN.zero B e * omegaEdgeDrop TreeN.zero B e)
      rw [omegaEdgeDrop_add_potentials]
      exact omegaGeneral_square_triangle _ _
    _ = omegaGeneralTwo * sumL F (omegaEdgeCost TreeN.zero A) +
          omegaGeneralTwo * sumL F (omegaEdgeCost TreeN.zero B) := by
      rw [sumL_add, sumL_mul_left, sumL_mul_left]

theorem omegaGeneralTwo_nonneg : (𝟘 : QStar) ≤ omegaGeneralTwo := by
  unfold omegaGeneralTwo
  have h := TOField.add_le_add (zero_le_one (K := QStar)) (zero_le_one (K := QStar))
  rw [zero_add] at h
  exact h

theorem omegaGeneral_tail_stage_energyBound
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (N : TreeN) (hN : TreeN.PathLE (μ TreeN.zero) N)
    (B : QStar) (hB : omegaEnergyBound TreeN.zero (U N) B)
    (m : TreeN) (hm : TreeN.PathLE (μ TreeN.zero) m) :
    omegaEnergyBound TreeN.zero (U m)
      (omegaGeneralTwo * eps (K := QStar) TreeN.zero + omegaGeneralTwo * B) := by
  intro F hF
  have hSplit : (fun v => U m v) =
      (fun v => (U m v + -U N v) + U N v) := by
    funext v
    exact (sub_add_cancel' (U m v) (U N v)).symm
  have hDiff := hμ TreeN.zero m N hm hN F hF
  have hStage := hB F hF
  have hEq : omegaEnergyOn TreeN.zero (U m) F =
      omegaEnergyOn TreeN.zero (fun v => (U m v + -U N v) + U N v) F :=
    congrArg (fun P => omegaEnergyOn TreeN.zero P F) hSplit
  have hTriangle :
      omegaEnergyOn TreeN.zero (fun v => (U m v + -U N v) + U N v) F ≤
        omegaGeneralTwo * omegaEnergyOn TreeN.zero
          (fun v => U m v + -U N v) F +
        omegaGeneralTwo * omegaEnergyOn TreeN.zero (U N) F :=
    omegaGeneral_energyOn_triangle _ _ F
  have hUpper :
      omegaGeneralTwo * omegaEnergyOn TreeN.zero
          (fun v => U m v + -U N v) F +
        omegaGeneralTwo * omegaEnergyOn TreeN.zero (U N) F ≤
      omegaGeneralTwo * eps (K := QStar) TreeN.zero + omegaGeneralTwo * B :=
    TOField.add_le_add
      (TOField.mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hDiff)
      (TOField.mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hStage)
  rw [hEq]
  exact TOField.le_trans hTriangle hUpper

def omegaGeneralLimitDifferenceEdgeCost
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  (omegaGeneralLimitGradient U μ hμ e +
    -TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) e)) *
  (omegaGeneralLimitGradient U μ hμ e +
    -TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) e))

def omegaGeneralLimitDifferenceEnergyOn
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) : TreeR QStar :=
  SComplex.sumRL F (omegaGeneralLimitDifferenceEdgeCost U μ hμ n)

theorem omegaGeneral_limitEdgeCost_converges
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaEdgeCost TreeN.zero (U n) e))
      (omegaGeneralLimitGradient U μ hμ e * omegaGeneralLimitGradient U μ hμ e) := by
  have hDrop := omegaGeneralLimitGradient_converges U μ hμ e
  have hProd := TreeR.converges_mul hDrop hDrop
  have hFun :
      (fun n => TreeR.ofQ (omegaEdgeCost TreeN.zero (U n) e)) =
      (fun n => TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) e) *
        TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) e)) := by
    funext n
    change TreeR.ofQ
      (omegaEdgeDrop TreeN.zero (U n) e *
        omegaEdgeDrop TreeN.zero (U n) e) = _
    exact TreeR.ofQ_mul _ _
  rw [hFun]
  exact hProd

theorem omegaGeneral_limitEnergyOn_converges
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero (U n) F))
      (omegaGeneralLimitEnergyOn U μ hμ F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo
        (fun _ => TreeR.ofQ (𝟘 : QStar)) (𝟘 : TreeR QStar)
      exact TreeR.ofQ_seq_converges (TOField.constSeq 𝟘)
  | cons e es ih =>
      have hSum := TreeR.converges_add
        (omegaGeneral_limitEdgeCost_converges U μ hμ e) ih
      have hFun :
          (fun n => TreeR.ofQ
            (omegaEnergyOn TreeN.zero (U n) (e :: es))) =
          (fun n => TreeR.ofQ (omegaEdgeCost TreeN.zero (U n) e) +
            TreeR.ofQ (omegaEnergyOn TreeN.zero (U n) es)) := by
        funext n
        change TreeR.ofQ
          (omegaEdgeCost TreeN.zero (U n) e +
            omegaEnergyOn TreeN.zero (U n) es) = _
        exact TreeR.ofQ_add _ _
      rw [hFun]
      exact hSum

theorem omegaGeneral_limitDifferenceEdgeCost_converges
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
        (fun v => U m v + -U n v) e))
      (omegaGeneralLimitDifferenceEdgeCost U μ hμ n e) := by
  let q : QStar := omegaEdgeDrop TreeN.zero (U n) e
  have hConst : TreeR.ConvergesTo
      (fun _ => TreeR.ofQ q) (TreeR.ofQ q) :=
    TreeR.ofQ_seq_converges (TOField.constSeq q)
  have hDrop := omegaGeneralLimitGradient_converges U μ hμ e
  have hDiff := TreeR.converges_add hDrop (TreeR.converges_neg hConst)
  have hProd := TreeR.converges_mul hDiff hDiff
  have hFun :
      (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
        (fun v => U m v + -U n v) e)) =
      (fun m =>
        (TreeR.ofQ (omegaEdgeDrop TreeN.zero (U m) e) +
          -TreeR.ofQ q) *
        (TreeR.ofQ (omegaEdgeDrop TreeN.zero (U m) e) +
          -TreeR.ofQ q)) := by
    funext m
    change TreeR.ofQ
      (omegaEdgeDrop TreeN.zero
        (fun v => U m v + -U n v) e *
       omegaEdgeDrop TreeN.zero
        (fun v => U m v + -U n v) e) = _
    rw [TreeR.ofQ_mul, omegaEdgeDrop_sub_potentials,
      TreeR.ofQ_add, TreeR.ofQ_neg]
  change TreeR.ConvergesTo
    (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
      (fun v => U m v + -U n v) e))
    ((omegaGeneralLimitGradient U μ hμ e + -TreeR.ofQ q) *
      (omegaGeneralLimitGradient U μ hμ e + -TreeR.ofQ q))
  rw [hFun]
  exact hProd

theorem omegaGeneral_limitDifferenceEnergyOn_converges
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun m => TreeR.ofQ (omegaEnergyOn TreeN.zero
        (fun v => U m v + -U n v) F))
      (omegaGeneralLimitDifferenceEnergyOn U μ hμ n F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo
        (fun _ => TreeR.ofQ (𝟘 : QStar)) (𝟘 : TreeR QStar)
      exact TreeR.ofQ_seq_converges (TOField.constSeq 𝟘)
  | cons e es ih =>
      have hSum := TreeR.converges_add
        (omegaGeneral_limitDifferenceEdgeCost_converges U μ hμ n e) ih
      have hFun :
          (fun m => TreeR.ofQ (omegaEnergyOn TreeN.zero
            (fun v => U m v + -U n v) (e :: es))) =
          (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
            (fun v => U m v + -U n v) e) +
            TreeR.ofQ (omegaEnergyOn TreeN.zero
              (fun v => U m v + -U n v) es)) := by
        funext m
        change TreeR.ofQ
          (omegaEdgeCost TreeN.zero
            (fun v => U m v + -U n v) e +
            omegaEnergyOn TreeN.zero
              (fun v => U m v + -U n v) es) = _
        exact TreeR.ofQ_add _ _
      rw [hFun]
      exact hSum

theorem omegaGeneral_limitDifferenceEnergyOn_le_eps
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (k n : TreeN) (hn : TreeN.PathLE (μ k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaGeneralLimitDifferenceEnergyOn U μ hμ n F ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  apply omegaConverges_le_of_eventual_bound
    (fun m => TreeR.ofQ (omegaEnergyOn TreeN.zero
      (fun v => U m v + -U n v) F))
    (omegaGeneralLimitDifferenceEnergyOn U μ hμ n F)
    (TreeR.ofQ (eps (K := QStar) k))
    (omegaGeneral_limitDifferenceEnergyOn_converges U μ hμ n F) (μ k)
  intro m hm
  exact TreeR.ofQ_le_ofQ (hμ k m n hm hn F hF)

def OmegaGeneralStrongPrimitiveLimitMod
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ) : Prop :=
  ∀ k n, TreeN.PathLE (μ k) n →
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaGeneralLimitDifferenceEnergyOn U μ hμ n F ≤
        TreeR.ofQ (eps (K := QStar) k)

theorem omegaGeneral_strongPrimitiveLimitMod
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ) :
    OmegaGeneralStrongPrimitiveLimitMod U μ hμ := by
  intro k n hn F hF
  exact omegaGeneral_limitDifferenceEnergyOn_le_eps U μ hμ k n hn F hF

theorem omegaGeneral_limitEnergyOn_bounded
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (N : TreeN) (hN : TreeN.PathLE (μ TreeN.zero) N)
    (B : QStar) (hB : omegaEnergyBound TreeN.zero (U N) B)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaGeneralLimitEnergyOn U μ hμ F ≤
      TreeR.ofQ (omegaGeneralTwo * eps (K := QStar) TreeN.zero + omegaGeneralTwo * B) := by
  apply omegaConverges_le_of_eventual_bound
    (fun m => TreeR.ofQ (omegaEnergyOn TreeN.zero (U m) F))
    (omegaGeneralLimitEnergyOn U μ hμ F)
    (TreeR.ofQ (omegaGeneralTwo * eps (K := QStar) TreeN.zero + omegaGeneralTwo * B))
    (omegaGeneral_limitEnergyOn_converges U μ hμ F) (μ TreeN.zero)
  intro m hm
  exact TreeR.ofQ_le_ofQ
    (omegaGeneral_tail_stage_energyBound U μ hμ N hN B hB m hm F hF)

theorem omegaGeneralLimitPotential_boundedEnergy
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (N : TreeN) (hN : TreeN.PathLE (μ TreeN.zero) N)
    (hU : omegaBoundedEnergy TreeN.zero (U N))
    (anchor : OmegaNode TreeN.zero) :
    ∃ M : TreeR QStar,
      ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
        omegaRealEnergyOn (omegaGeneralLimitPotential U μ hμ anchor) F ≤ M := by
  obtain ⟨B, hB⟩ := hU
  refine ⟨TreeR.ofQ (omegaGeneralTwo * eps (K := QStar) TreeN.zero + omegaGeneralTwo * B), ?_⟩
  intro F hF
  rw [omegaGeneralLimitPotential_realEnergyOn]
  exact omegaGeneral_limitEnergyOn_bounded U μ hμ N hN B hB F hF

end Rootless
end LocalStar
