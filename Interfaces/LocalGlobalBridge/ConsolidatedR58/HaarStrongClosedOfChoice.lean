import ConsolidatedR54.PinnedCompletionOfChoice
import Rootless_Global.G745HaarTailStrength
import Rootless_Global.G548HaarCompletionDiagonal

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

theorem r56_gaugeApprox_strongClosed
    (p : OmegaNode TreeN.zero)
    (V : TreeN → OmegaPinnedRealEnergyCarrier p)
    (L : OmegaPinnedRealEnergyCarrier p)
    (hL : OmegaPinnedRealStrongConverges V L)
    (hV : ∀ n, OmegaHaarGlobalGaugeApprox p (V n)) :
    OmegaHaarGlobalGaugeApprox p L := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨n, hn⟩ := hL j
  obtain ⟨a, ha⟩ := hV n j
  refine ⟨a, ?_⟩
  intro F hF
  have hLnear := hn n (TreeN.le_refl n) F hF
  have hAnear := ha F hF
  have hReverse :
      omegaRealEnergyOn
        (fun v => (omegaHaarGlobalGauge_pinned p a).potential v + -(V n).potential v) F ≤
      TreeR.ofQ (eps (K := QStar) j) := by
    rw [omegaHaarEnergyDifference_symm
      (omegaHaarGlobalGauge_pinned p a).potential (V n).potential]
    exact hAnear
  have hTriangle := omegaRealEnergyOn_difference_triangle
    L.potential (omegaHaarGlobalGauge_pinned p a).potential (V n).potential F
  have hBound := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hLnear)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hReverse)
  have hSmall :
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) j) +
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) j) =
      TreeR.ofQ (eps (K := QStar) k) := omegaRealFourEps_shift k
  rw [hSmall] at hBound
  exact TreeR.le_trans hTriangle hBound

theorem r56_tailTight_strongClosed
    (p : OmegaNode TreeN.zero)
    (V : TreeN → OmegaPinnedRealEnergyCarrier p)
    (L : OmegaPinnedRealEnergyCarrier p)
    (hL : OmegaPinnedRealStrongConverges V L)
    (hV : ∀ n, OmegaRealTailTight (V n).potential) :
    OmegaRealTailTight L.potential := by
  apply (omegaHaarGlobalGaugeApprox_iff_tailTight p L).mp
  apply r56_gaugeApprox_strongClosed p V L hL
  intro n
  exact (omegaHaarGlobalGaugeApprox_iff_tailTight p (V n)).mpr (hV n)

theorem r56_haarClass_tailTight (p : OmegaNode TreeN.zero)
    (a : OmegaHaarNamedEnergyCompletion p) :
    OmegaRealTailTight (omegaHaarNamedEnergyCompletion_pinned p a).potential := by
  induction a using Quotient.ind with
  | _ A =>
      exact omegaHaarNamedEnergyLimit_tailTight p A

theorem r56_haarImage_strongClosed_of_choice
    (p : OmegaNode TreeN.zero) (hc : TreeR.ChoiceNN)
    (V : TreeN → OmegaPinnedRealEnergyCarrier p)
    (L : OmegaPinnedRealEnergyCarrier p)
    (hL : OmegaPinnedRealStrongConverges V L)
    (hV : ∀ n, r26HaarRepresentable p (V n)) :
    r26HaarRepresentable p L := by
  apply (r27HaarRepresentable_iff_tail_of_choice hc p L).mpr
  apply r56_tailTight_strongClosed p V L hL
  intro n
  exact (r27HaarRepresentable_iff_tail_of_choice hc p (V n)).mp (hV n)

theorem r56_haarNamed_complete_of_choice
    (p : OmegaNode TreeN.zero) (hc : TreeR.ChoiceNN)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (μ : TreeN → TreeN)
    (hC : OmegaPinnedRealEnergyCauchy
       (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ) :
    ∃ L : OmegaHaarNamedEnergyCompletion p,
       OmegaHaarCompletionConverges p A L := by
  let V : TreeN → OmegaPinnedRealEnergyCarrier p :=
    fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)
  obtain ⟨U, hU⟩ := r54_global_pinned_complete_of_choice p hc V μ hC
  have hRepresentable : r26HaarRepresentable p U := by
    apply r56_haarImage_strongClosed_of_choice p hc V U hU
    intro n
    exact ⟨A n, rfl⟩
  obtain ⟨L, hEq⟩ := hRepresentable
  refine ⟨L, ?_⟩
  unfold OmegaHaarCompletionConverges
  change OmegaPinnedRealStrongConverges V
    (omegaHaarNamedEnergyCompletion_pinned p L)
  rw [hEq]
  exact hU

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r56_gaugeApprox_strongClosed
#print axioms LocalStar.Rootless.r56_tailTight_strongClosed
#print axioms LocalStar.Rootless.r56_haarClass_tailTight
#print axioms LocalStar.Rootless.r56_haarImage_strongClosed_of_choice
#print axioms LocalStar.Rootless.r56_haarNamed_complete_of_choice
