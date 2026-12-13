import Rootless_Global.G0j53EnergyCauchyEdgewiseClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.RCauchyMod
      (fun n => omegaRealEdgeDrop (V n).potential e)
      (fun k => μ (k + k)) := by
  intro k n m hn hm
  let a : TreeR QStar := omegaRealEdgeDrop (V n).potential e
  let b : TreeR QStar := omegaRealEdgeDrop (V m).potential e
  let r : TreeR QStar := TreeR.ofQ (eps (K := QStar) k)
  have hsingle : NodupL [e] := ⟨(fun he => he.elim), trivial⟩
  have hbound := hCauchy (k + k) n m hn hm [e] hsingle
  rw [omegaRealEnergyOn_singleton] at hbound
  unfold omegaRealEdgeCost at hbound
  rw [omegaRealEdgeDrop_sub] at hbound
  change (a + -b) * (a + -b) ≤
    TreeR.ofQ (eps (K := QStar) (k + k)) at hbound
  rw [eps_add k k, TreeR.ofQ_mul] at hbound
  have hr : (𝟘 : TreeR QStar) < r := by
    change TreeR.ofQ (𝟘 : QStar) < TreeR.ofQ (eps (K := QStar) k)
    exact TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) k)
  have hupper := (omegaReal_square_le_two_sided (a + -b) r hr hbound).1
  have ht := TreeR.add_le_add_right b hupper
  rw [add_assoc, neg_add_cancel, add_zero, add_comm r b] at ht
  exact ht

theorem omegaPinnedRealEnergyCauchy_edgeDrop_rcauchy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.RCauchy (fun n => omegaRealEdgeDrop (V n).potential e) :=
  TreeR.rcauchy_of_rcauchyMod
    (omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod V μ hCauchy e)

structure OmegaPinnedRealEdgeApproxData
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) where
  rational : OmegaOrientedEdge TreeN.zero → TreeN → QStar
  schedule : OmegaOrientedEdge TreeN.zero → TreeN → TreeN
  approximates : ∀ e : OmegaOrientedEdge TreeN.zero,
    TreeR.ApproxData
      (fun n => omegaRealEdgeDrop (V n).potential e)
      (rational e) (schedule e)

def omegaPinnedRealCauchyLimitGradient
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  TreeR.mkR (TreeR.approxSeq
    (omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod V μ hCauchy e)
    (A.approximates e))

theorem omegaPinnedRealCauchyLimitGradient_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e)
      (omegaPinnedRealCauchyLimitGradient V μ hCauchy A e) := by
  intro k
  refine ⟨TreeN.maxN
    (TreeR.approxMod (fun j => μ (j + j)) (A.schedule e) (TreeN.succ k))
    (A.schedule e (TreeN.succ k)), ?_⟩
  intro i hi
  exact TreeR.approxSeq_converges
    (omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod V μ hCauchy e)
    (A.approximates e) k i hi

theorem omegaPinnedRealCauchyLimitGradient_unique
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (hν : OmegaPinnedRealEnergyCauchy V ν)
    (A B : OmegaPinnedRealEdgeApproxData V)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaPinnedRealCauchyLimitGradient V μ hμ A e =
      omegaPinnedRealCauchyLimitGradient V ν hν B e :=
  TreeR.limit_unique
    (omegaPinnedRealCauchyLimitGradient_converges V μ hμ A e)
    (omegaPinnedRealCauchyLimitGradient_converges V ν hν B e)

def OmegaPinnedRealEdgewiseGradientLimitExists
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∃ g : OmegaOrientedEdge TreeN.zero → TreeR QStar,
    ∀ e : OmegaOrientedEdge TreeN.zero,
      TreeR.ConvergesTo
        (fun n => omegaRealEdgeDrop (V n).potential e) (g e)

theorem omegaPinnedRealEnergyCauchy_gradientLimit_of_approxData
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V) :
    OmegaPinnedRealEdgewiseGradientLimitExists V := by
  refine ⟨omegaPinnedRealCauchyLimitGradient V μ hCauchy A, ?_⟩
  intro e
  exact omegaPinnedRealCauchyLimitGradient_converges V μ hCauchy A e

theorem omegaPinnedRealEnergyCauchy_eachEdge_limit_of_cauchyApprox
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (hApprox : TreeR.CauchyApprox QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    ∃ L : TreeR QStar,
      TreeR.ConvergesTo
        (fun n => omegaRealEdgeDrop (V n).potential e) L := by
  have hmod := omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod V μ hCauchy e
  obtain ⟨q, M, hq⟩ := hApprox _ _ hmod
  exact TreeR.limit_of_approx hmod hq

def omegaPinnedRealEdgeApproxData_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (A : OmegaPinnedRealEdgeApproxData V)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealEdgeApproxData
      (fun n => omegaPinnedRealRebase (V n) b) := {
  rational := A.rational
  schedule := A.schedule
  approximates := by
    intro e k i hi
    change TreeR.RClose
      (omegaRealEdgeDrop (omegaPinnedRealRebase (V i) b).potential e)
      (TreeR.ofQ (A.rational e i)) (eps (K := QStar) k)
    rw [omegaPinnedRealRebase_edgeDrop]
    exact A.approximates e k i hi
}

theorem omegaPinnedRealCauchyLimitGradient_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (μ : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V)
    (b : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaPinnedRealCauchyLimitGradient
        (fun n => omegaPinnedRealRebase (V n) b) μ
        (omegaPinnedRealRebase_cauchy V μ hμ b)
        (omegaPinnedRealEdgeApproxData_rebase V A b) e =
      omegaPinnedRealCauchyLimitGradient V μ hμ A e := by
  have hRebased := omegaPinnedRealCauchyLimitGradient_converges
    (fun n => omegaPinnedRealRebase (V n) b) μ
    (omegaPinnedRealRebase_cauchy V μ hμ b)
    (omegaPinnedRealEdgeApproxData_rebase V A b) e
  have hSeq :
      (fun n => omegaRealEdgeDrop (omegaPinnedRealRebase (V n) b).potential e) =
      (fun n => omegaRealEdgeDrop (V n).potential e) := by
    funext n
    exact omegaPinnedRealRebase_edgeDrop (V n) b e
  rw [hSeq] at hRebased
  exact TreeR.limit_unique hRebased
    (omegaPinnedRealCauchyLimitGradient_converges V μ hμ A e)

end Rootless
end LocalStar
