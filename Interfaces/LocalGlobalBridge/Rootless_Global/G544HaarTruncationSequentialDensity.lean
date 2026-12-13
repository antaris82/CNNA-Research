import Rootless_Global.G543HaarFiniteRationalStageSearch

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarEnergyDifference_symm (A B : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => A v + -B v) F = omegaRealEnergyOn (fun v => B v + -A v) F := by
  have he : (fun v => A v + -B v) = fun v => -(B v + -A v) := by
    funext v
    exact (CRing.neg_sub' (A v) (B v)).symm
  rw [he,omegaRealEnergyOn_neg]

def omegaHaarTruncationNamedStage (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : OmegaPrimitiveTruncationData root U) (n : TreeN) : OmegaHaarNamedStage :=
  let j := TreeN.succ (TreeN.succ n)
  omegaHaarFiniteRationalSearch (D.cuts j) (D.nodup j) (omegaPrimitiveTruncationStage root U D j)
    (fun e he => omegaRationalPrimitiveTruncation_outside root (D.cuts j) _ _ e he) j

theorem omegaHaarTruncationNamedStage_error (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : OmegaPrimitiveTruncationData root U) (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => U v + -omegaHaarGlobalUnion_potential (omegaHaarNamedStage_union (omegaHaarTruncationNamedStage root U D n)) v) F ≤
      TreeR.ofQ (eps n) := by
  let j := TreeN.succ (TreeN.succ n)
  let A := fun v => TreeR.ofQ (omegaPrimitiveTruncationStage root U D j v)
  let W := omegaHaarGlobalUnion_potential (omegaHaarNamedStage_union (omegaHaarTruncationNamedStage root U D n))
  have hA := (omegaPrimitiveTruncationStage_error root U D j).2 F hF
  have hW := omegaHaarFiniteRationalSearch_error (D.cuts j) (D.nodup j) (omegaPrimitiveTruncationStage root U D j)
    (fun e he => omegaRationalPrimitiveTruncation_outside root (D.cuts j) _ _ e he) j F hF
  have hAU : omegaRealEnergyOn (fun v => U v + -A v) F ≤ TreeR.ofQ (eps j) := by
    rw [omegaHaarEnergyDifference_symm U A]
    exact TreeR.le_trans hA (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps j))
  have hWA : omegaRealEnergyOn (fun v => W v + -A v) F ≤ TreeR.ofQ (eps j) := by
    rw [omegaHaarEnergyDifference_symm W A]
    exact hW
  have ht := omegaRealEnergyOn_difference_triangle U W A F
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hAU)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hWA)
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ n))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ n))) at hb
  rw [omegaRealFourEps_shift n] at hb
  exact TreeR.le_trans ht hb

theorem omegaHaarTruncationNamedStage_pinned_error (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p)
    (D : OmegaPrimitiveTruncationData p U.potential) (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => U.potential v + -(omegaHaarNamedStage_pinned p (omegaHaarTruncationNamedStage p U.potential D n)).potential v) F ≤
      TreeR.ofQ (eps n) := by
  unfold omegaHaarNamedStage_pinned
  rw [omegaHaarGlobalPinned_differenceEnergy]
  exact omegaHaarTruncationNamedStage_error p U.potential D n F hF

def omegaHaarTruncationNamedSequence (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p)
    (D : OmegaPrimitiveTruncationData p U.potential) : OmegaHaarNamedEnergyCauchy p where
  stage := omegaHaarTruncationNamedStage p U.potential D
  modulus := fun k => TreeN.succ (TreeN.succ k)
  cauchy := by
    intro k n m hn hm F hF
    let j := TreeN.succ (TreeN.succ k)
    let A := (omegaHaarNamedStage_pinned p (omegaHaarTruncationNamedStage p U.potential D n)).potential
    let B := (omegaHaarNamedStage_pinned p (omegaHaarTruncationNamedStage p U.potential D m)).potential
    have ha : omegaRealEnergyOn (fun v => A v + -U.potential v) F ≤ TreeR.ofQ (eps j) := by
      rw [omegaHaarEnergyDifference_symm A U.potential]
      exact TreeR.le_trans (omegaHaarTruncationNamedStage_pinned_error p U D n F hF) (TreeR.ofQ_le_ofQ (eps_le_eps hn))
    have hb : omegaRealEnergyOn (fun v => B v + -U.potential v) F ≤ TreeR.ofQ (eps j) := by
      rw [omegaHaarEnergyDifference_symm B U.potential]
      exact TreeR.le_trans (omegaHaarTruncationNamedStage_pinned_error p U D m F hF) (TreeR.ofQ_le_ofQ (eps_le_eps hm))
    have ht := omegaRealEnergyOn_difference_triangle A B U.potential F
    have hh := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
    change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hh
    rw [omegaRealFourEps_shift k] at hh
    exact TreeR.le_trans ht hh

theorem omegaHaarTruncationNamedSequence_strong (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p)
    (D : OmegaPrimitiveTruncationData p U.potential) :
    OmegaPinnedRealStrongConverges (omegaHaarNamedEnergyStages p (omegaHaarTruncationNamedSequence p U D)) U := by
  intro k
  refine ⟨k,fun n hn F hF => ?_⟩
  exact TreeR.le_trans (omegaHaarTruncationNamedStage_pinned_error p U D n F hF) (TreeR.ofQ_le_ofQ (eps_le_eps hn))

theorem omegaHaarTruncationNamedSequence_limit (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p)
    (D : OmegaPrimitiveTruncationData p U.potential) :
    omegaHaarNamedEnergyLimit p (omegaHaarTruncationNamedSequence p U D) = U :=
  omegaHaarNamedEnergyLimit_unique p _ U (omegaHaarTruncationNamedSequence_strong p U D)

end Rootless
end LocalStar
