import Rootless_Global.G0j54EdgeCauchyApproximationScope

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealConverges_difference_reverse
    {a b : TreeN → TreeR QStar} {x : TreeR QStar}
    (h : TreeR.ConvergesTo (fun n => a n + -b n) x) :
    TreeR.ConvergesTo (fun n => b n + -a n) (-x) := by
  have hn := TreeR.converges_neg h
  have hf : (fun n => -(a n + -b n)) =
      (fun n => b n + -a n) := by
    funext n
    exact CRing.neg_sub' _ _
  rw [hf] at hn
  exact hn

theorem omegaRealConverges_difference_trans
    {a b c : TreeN → TreeR QStar} {x y : TreeR QStar}
    (h₁ : TreeR.ConvergesTo (fun n => a n + -b n) x)
    (h₂ : TreeR.ConvergesTo (fun n => b n + -c n) y) :
    TreeR.ConvergesTo (fun n => a n + -c n) (x + y) := by
  have hs := TreeR.converges_add h₁ h₂
  have hf : (fun n => (a n + -b n) + (b n + -c n)) =
      (fun n => a n + -c n) := by
    funext n
    exact CRing.sub_add_sub _ _ _
  rw [hf] at hs
  exact hs

def omegaPinnedRealCauchyWalkIntegral
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : TreeR QStar :=
  match p with
  | .refl _ => 𝟘
  | .forward w c => omegaPinnedRealCauchyLimitGradient V μ hCauchy A (w, c)
  | .reverse q => -(omegaPinnedRealCauchyWalkIntegral V μ hCauchy A q)
  | .trans q r =>
      omegaPinnedRealCauchyWalkIntegral V μ hCauchy A q +
        omegaPinnedRealCauchyWalkIntegral V μ hCauchy A r

theorem omegaPinnedRealCauchyWalkIntegral_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) :
    TreeR.ConvergesTo
      (fun n => (V n).potential u + -(V n).potential v)
      (omegaPinnedRealCauchyWalkIntegral V μ hCauchy A p) := by
  induction p with
  | refl w =>
      have hf : (fun n => (V n).potential w + -(V n).potential w) =
          (fun _ : TreeN => (𝟘 : TreeR QStar)) := by
        funext n
        exact CRing.add_neg_cancel _
      rw [hf]
      change TreeR.ConvergesTo (fun _ : TreeN => (𝟘 : TreeR QStar)) 𝟘
      exact omegaRealConverges_constant 𝟘
  | forward w c =>
      change TreeR.ConvergesTo
        (fun n => omegaRealEdgeDrop (V n).potential (w, c))
        (omegaPinnedRealCauchyLimitGradient V μ hCauchy A (w, c))
      exact omegaPinnedRealCauchyLimitGradient_converges V μ hCauchy A (w, c)
  | reverse q ih =>
      exact omegaRealConverges_difference_reverse ih
  | trans q r ih₁ ih₂ =>
      exact omegaRealConverges_difference_trans ih₁ ih₂

theorem omegaPinnedRealCauchyWalkIntegral_path_independent
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    {u v : OmegaNode TreeN.zero}
    (p q : OmegaDataWalk TreeN.zero u v) :
    omegaPinnedRealCauchyWalkIntegral V μ hCauchy A p =
      omegaPinnedRealCauchyWalkIntegral V μ hCauchy A q :=
  TreeR.limit_unique
    (omegaPinnedRealCauchyWalkIntegral_converges V μ hCauchy A p)
    (omegaPinnedRealCauchyWalkIntegral_converges V μ hCauchy A q)

def omegaPinnedRealCauchyLimitPotential
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (v : OmegaNode TreeN.zero) : TreeR QStar :=
  omegaPinnedRealCauchyWalkIntegral V μ hCauchy A
    (omegaCanonicalDataWalk v anchor)

theorem omegaPinnedRealCauchyLimitPotential_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (v : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => (V n).potential v)
      (omegaPinnedRealCauchyLimitPotential V μ hCauchy A v) := by
  have hw := omegaPinnedRealCauchyWalkIntegral_converges
    V μ hCauchy A (omegaCanonicalDataWalk v anchor)
  have hf : (fun n => (V n).potential v + -(V n).potential anchor) =
      (fun n => (V n).potential v) := by
    funext n
    rw [(V n).gauge, neg_zero, add_zero]
  rw [hf] at hw
  exact hw

theorem omegaPinnedRealCauchyLimitPotential_gauge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V) :
    omegaPinnedRealCauchyLimitPotential V μ hCauchy A anchor = 𝟘 := by
  have h := omegaPinnedRealCauchyLimitPotential_converges V μ hCauchy A anchor
  have hf : (fun n => (V n).potential anchor) =
      (fun _ : TreeN => (𝟘 : TreeR QStar)) := by
    funext n
    exact (V n).gauge
  rw [hf] at h
  exact (TreeR.limit_unique (omegaRealConverges_constant 𝟘) h).symm

theorem omegaPinnedRealCauchyLimitPotential_edge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) e =
      omegaPinnedRealCauchyLimitGradient V μ hCauchy A e := by
  have h₁ := omegaPinnedRealCauchyLimitPotential_converges
    V μ hCauchy A e.1
  have h₂ := omegaPinnedRealCauchyLimitPotential_converges
    V μ hCauchy A (omegaStep TreeN.zero e.1 e.2)
  have hs := TreeR.converges_add h₁ (TreeR.converges_neg h₂)
  change TreeR.ConvergesTo
    (fun n => omegaRealEdgeDrop (V n).potential e)
    (omegaRealEdgeDrop (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) e) at hs
  exact TreeR.limit_unique hs
    (omegaPinnedRealCauchyLimitGradient_converges V μ hCauchy A e)

theorem omegaPinnedRealCauchyLimitPotential_unique
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (hν : OmegaPinnedRealEnergyCauchy V ν)
    (A B : OmegaPinnedRealEdgeApproxData V)
    (v : OmegaNode TreeN.zero) :
    omegaPinnedRealCauchyLimitPotential V μ hμ A v =
      omegaPinnedRealCauchyLimitPotential V ν hν B v :=
  TreeR.limit_unique
    (omegaPinnedRealCauchyLimitPotential_converges V μ hμ A v)
    (omegaPinnedRealCauchyLimitPotential_converges V ν hν B v)

theorem omegaPinnedRealCauchyLimitPotential_energyOn_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun n => omegaRealEnergyOn (V n).potential F)
      (omegaRealEnergyOn (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo
        (fun _ : TreeN => (𝟘 : TreeR QStar)) 𝟘
      exact omegaRealConverges_constant 𝟘
  | cons e es ih =>
      have h₁ := omegaPinnedRealCauchyLimitGradient_converges V μ hCauchy A e
      have hp := TreeR.converges_mul h₁ h₁
      have hDrop := omegaPinnedRealCauchyLimitPotential_edge V μ hCauchy A e
      have hcost : TreeR.ConvergesTo
          (fun n => omegaRealEdgeCost (V n).potential e)
          (omegaRealEdgeCost (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) e) := by
        change TreeR.ConvergesTo
          (fun n => omegaRealEdgeDrop (V n).potential e *
            omegaRealEdgeDrop (V n).potential e)
          (omegaRealEdgeDrop (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) e *
            omegaRealEdgeDrop (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) e)
        rw [hDrop]
        exact hp
      have hs := TreeR.converges_add hcost ih
      change TreeR.ConvergesTo
        (fun n => omegaRealEdgeCost (V n).potential e +
          omegaRealEnergyOn (V n).potential es)
        (omegaRealEdgeCost (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) e +
          omegaRealEnergyOn (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) es)
      exact hs

theorem omegaPinnedRealEnergyCauchy_stage_uniform_bound
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (B : TreeR QStar)
    (hB : ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn (V (μ TreeN.zero)).potential F ≤ B)
    (m : TreeN) (hm : TreeN.PathLE (μ TreeN.zero) m)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (V m).potential F ≤
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) TreeN.zero) +
        omegaRealTwo * B := by
  have hSplit : (V m).potential =
      (fun v => ((V m).potential v + -(V (μ TreeN.zero)).potential v) +
        (V (μ TreeN.zero)).potential v) := by
    funext v
    exact (LocalStar.sub_add_cancel' ((V m).potential v)
      ((V (μ TreeN.zero)).potential v)).symm
  have hDiff := hCauchy TreeN.zero m (μ TreeN.zero)
    hm (TreeN.le_refl _) F hF
  have hTriangle := omegaRealEnergyOn_triangle
    (fun v => (V m).potential v + -(V (μ TreeN.zero)).potential v)
    (V (μ TreeN.zero)).potential F
  have hUpper := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hDiff)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hB F hF))
  have hEq : omegaRealEnergyOn (V m).potential F =
      omegaRealEnergyOn (fun v =>
        ((V m).potential v + -(V (μ TreeN.zero)).potential v) +
          (V (μ TreeN.zero)).potential v) F :=
    congrArg (fun P => omegaRealEnergyOn P F) hSplit
  rw [hEq]
  exact TreeR.le_trans hTriangle hUpper

theorem omegaPinnedRealCauchyLimitPotential_boundedEnergy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V) :
    OmegaRealBoundedEnergy
      (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) := by
  obtain ⟨B, hB⟩ := (V (μ TreeN.zero)).finiteEnergy
  refine ⟨omegaRealTwo * TreeR.ofQ (eps (K := QStar) TreeN.zero) +
    omegaRealTwo * B, ?_⟩
  intro F hF
  apply omegaConverges_le_of_eventual_bound
    (fun n => omegaRealEnergyOn (V n).potential F)
    (omegaRealEnergyOn (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) F)
    (omegaRealTwo * TreeR.ofQ (eps (K := QStar) TreeN.zero) +
      omegaRealTwo * B)
    (omegaPinnedRealCauchyLimitPotential_energyOn_converges V μ hCauchy A F)
    (μ TreeN.zero)
  intro m hm
  exact omegaPinnedRealEnergyCauchy_stage_uniform_bound
    V μ hCauchy B hB m hm F hF

def omegaPinnedRealCauchyLimitCarrier
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := omegaPinnedRealCauchyLimitPotential V μ hCauchy A
  gauge := omegaPinnedRealCauchyLimitPotential_gauge V μ hCauchy A
  finiteEnergy := omegaPinnedRealCauchyLimitPotential_boundedEnergy V μ hCauchy A

theorem omegaPinnedRealCauchyLimitCarrier_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V) :
    OmegaPinnedRealEdgewiseConverges V
      (omegaPinnedRealCauchyLimitCarrier V μ hCauchy A) := by
  intro e
  change TreeR.ConvergesTo
    (fun n => omegaRealEdgeDrop (V n).potential e)
    (omegaRealEdgeDrop (omegaPinnedRealCauchyLimitPotential V μ hCauchy A) e)
  rw [omegaPinnedRealCauchyLimitPotential_edge V μ hCauchy A e]
  exact omegaPinnedRealCauchyLimitGradient_converges V μ hCauchy A e

theorem omegaPinnedRealCauchyLimitCarrier_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V) :
    OmegaPinnedRealStrongConverges V
      (omegaPinnedRealCauchyLimitCarrier V μ hCauchy A) :=
  omegaPinnedRealEnergyCauchy_edgewise_strong V μ hCauchy
    (omegaPinnedRealCauchyLimitCarrier V μ hCauchy A)
    (omegaPinnedRealCauchyLimitCarrier_edgewise V μ hCauchy A)

theorem omegaPinnedRealCauchyLimitCarrier_unique
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (hν : OmegaPinnedRealEnergyCauchy V ν)
    (A B : OmegaPinnedRealEdgeApproxData V) :
    omegaPinnedRealCauchyLimitCarrier V μ hμ A =
      omegaPinnedRealCauchyLimitCarrier V ν hν B := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealCauchyLimitPotential_unique V μ ν hμ hν A B v

theorem omegaPinnedRealCauchyLimitCarrier_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (b : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaPinnedRealCauchyLimitCarrier V μ hCauchy A) b =
      omegaPinnedRealCauchyLimitCarrier
        (fun n => omegaPinnedRealRebase (V n) b) μ
        (omegaPinnedRealRebase_cauchy V μ hCauchy b)
        (omegaPinnedRealEdgeApproxData_rebase V A b) := by
  apply omegaPinnedRealEdgewiseLimit_unique
    (fun n => omegaPinnedRealRebase (V n) b)
  · exact omegaPinnedRealEdgewiseConverges_rebase V
      (omegaPinnedRealCauchyLimitCarrier V μ hCauchy A)
      (omegaPinnedRealCauchyLimitCarrier_edgewise V μ hCauchy A) b
  · exact omegaPinnedRealCauchyLimitCarrier_edgewise
      (fun n => omegaPinnedRealRebase (V n) b) μ
      (omegaPinnedRealRebase_cauchy V μ hCauchy b)
      (omegaPinnedRealEdgeApproxData_rebase V A b)

end Rootless
end LocalStar
