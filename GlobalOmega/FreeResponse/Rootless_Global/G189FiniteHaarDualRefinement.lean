import Rootless_Global.G145OmegaFiniteHaarCoordinates
import Rootless_Global.G20SiblingKirchhoff
import Rootless_Global.G101IndependentMultiTerminalUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaHaar_detail_cross_pairing {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (a b : α → QStar) :
    sumL cs (fun c => a c * omegaHaarTransverse cs b c) =
      sumL cs (fun c => omegaHaarTransverse cs a c * omegaHaarTransverse cs b c) := by
  have hb : sumL cs (omegaHaarTransverse cs b) = 𝟘 :=
    omegaHaar_transverse_balance cs hne b
  calc
    sumL cs (fun c => a c * omegaHaarTransverse cs b c) =
        sumL cs (fun c =>
          (omegaHaarTransverse cs a c + omegaFiniteMean cs a) *
            omegaHaarTransverse cs b c) := by
      apply sumL_congr
      intro c _
      unfold omegaHaarTransverse omegaFiniteLeafProjection
      rw [LocalStar.sub_add_cancel']
    _ = sumL cs (fun c =>
          omegaHaarTransverse cs a c * omegaHaarTransverse cs b c +
            omegaFiniteMean cs a * omegaHaarTransverse cs b c) := by
      apply sumL_congr
      intro c _
      exact right_distrib _ _ _
    _ = sumL cs (fun c =>
          omegaHaarTransverse cs a c * omegaHaarTransverse cs b c) +
            omegaFiniteMean cs a * sumL cs (omegaHaarTransverse cs b) := by
      rw [sumL_add, sumL_mul_left]
    _ = sumL cs (fun c =>
          omegaHaarTransverse cs a c * omegaHaarTransverse cs b c) := by
      rw [hb, mul_zero, add_zero]

theorem omegaHaar_transverse_self_adjoint {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (a b : α → QStar) :
    sumL cs (fun c => a c * omegaHaarTransverse cs b c) =
      sumL cs (fun c => omegaHaarTransverse cs a c * b c) := by
  calc
    sumL cs (fun c => a c * omegaHaarTransverse cs b c) =
        sumL cs (fun c => omegaHaarTransverse cs a c * omegaHaarTransverse cs b c) :=
      omegaHaar_detail_cross_pairing cs hne a b
    _ = sumL cs (fun c => omegaHaarTransverse cs b c * omegaHaarTransverse cs a c) := by
      apply sumL_congr
      intro c _
      exact mul_comm _ _
    _ = sumL cs (fun c => b c * omegaHaarTransverse cs a c) :=
      (omegaHaar_detail_cross_pairing cs hne b a).symm
    _ = sumL cs (fun c => omegaHaarTransverse cs a c * b c) := by
      apply sumL_congr
      intro c _
      exact mul_comm _ _

theorem omegaHaar_refine_left_detail {α : Type}
    (cs ds : List α) (a : α → QStar) (c : α) :
    omegaHaarTransverse (appL cs ds) a c =
      omegaHaarTransverse cs a c +
        (omegaFiniteMean cs a + -omegaFiniteMean (appL cs ds) a) := by
  unfold omegaHaarTransverse omegaFiniteLeafProjection
  exact (CRing.sub_add_sub (a c) (omegaFiniteMean cs a)
    (omegaFiniteMean (appL cs ds) a)).symm

theorem omegaHaar_refine_right_detail {α : Type}
    (cs ds : List α) (a : α → QStar) (c : α) :
    omegaHaarTransverse (appL cs ds) a c =
      omegaHaarTransverse ds a c +
        (omegaFiniteMean ds a + -omegaFiniteMean (appL cs ds) a) := by
  unfold omegaHaarTransverse omegaFiniteLeafProjection
  exact (CRing.sub_add_sub (a c) (omegaFiniteMean ds a)
    (omegaFiniteMean (appL cs ds) a)).symm

theorem omegaSiblingFree_flux_is_negative_haar_detail
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (g : OmegaNode TreeN.zero → QStar) (c : TreeN) (hc : InL c cs) :
    omegaOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs g) c =
      -omegaHaarTransverse cs (fun d => g (omegaStep TreeN.zero v d)) c := by
  rw [omegaSiblingMeanPotential_flux_in v cs hcs g c hc]
  unfold omegaHaarTransverse omegaFiniteLeafProjection omegaSiblingMean
  exact (CRing.neg_sub' (omegaFiniteMean cs (fun d =>
    g (omegaStep TreeN.zero v d))) (g (omegaStep TreeN.zero v c))).symm

theorem omegaSiblingFree_dual_pairing_is_haar_cross
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs)
    (g h : OmegaNode TreeN.zero → QStar) :
    sumL cs (fun c => g (omegaStep TreeN.zero v c) *
      -omegaOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs h) c) =
    sumL cs (fun c =>
      omegaHaarTransverse cs (fun d => g (omegaStep TreeN.zero v d)) c *
      omegaHaarTransverse cs (fun d => h (omegaStep TreeN.zero v d)) c) := by
  calc
    sumL cs (fun c => g (omegaStep TreeN.zero v c) *
        -omegaOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs h) c) =
      sumL cs (fun c => g (omegaStep TreeN.zero v c) *
        omegaHaarTransverse cs (fun d => h (omegaStep TreeN.zero v d)) c) := by
      apply sumL_congr
      intro c hc
      rw [omegaSiblingFree_flux_is_negative_haar_detail v cs hcs h c hc, neg_neg]
    _ = sumL cs (fun c =>
        omegaHaarTransverse cs (fun d => g (omegaStep TreeN.zero v d)) c *
        omegaHaarTransverse cs (fun d => h (omegaStep TreeN.zero v d)) c) :=
      omegaHaar_detail_cross_pairing cs hne
        (fun d => g (omegaStep TreeN.zero v d))
        (fun d => h (omegaStep TreeN.zero v d))

theorem omegaSiblingResponse_flux_is_negative_haar_detail
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E)
    (c : TreeN) (hc : InL c cs) :
    omegaOutFlux TreeN.zero v U c =
      -omegaHaarTransverse cs (fun d => g (omegaStep TreeN.zero v d)) c := by
  obtain ⟨anchorChild, ha⟩ := hne
  have hAnchor : InL (omegaStep TreeN.zero v anchorChild) (omegaSiblingTerminals v cs) :=
    inL_mapL (fun d => omegaStep TreeN.zero v d) ha
  have heq := omegaFiniteFreeResponse_unique_potential_independent
    (omegaStep TreeN.zero v anchorChild) (omegaSiblingTerminals v cs) hAnchor
    g U (omegaSiblingMeanPotential v cs g) E (omegaSiblingMeanEnergy v cs g)
    hU (omegaFiniteFreeResponse_finiteSiblings v cs hcs ⟨anchorChild, ha⟩ g)
  rw [heq]
  exact omegaSiblingFree_flux_is_negative_haar_detail v cs hcs g c hc

theorem omegaSiblingResponse_dual_pairing_is_haar_cross
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (g h U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) h U E) :
    sumL cs (fun c => g (omegaStep TreeN.zero v c) *
      -omegaOutFlux TreeN.zero v U c) =
    sumL cs (fun c =>
      omegaHaarTransverse cs (fun d => g (omegaStep TreeN.zero v d)) c *
      omegaHaarTransverse cs (fun d => h (omegaStep TreeN.zero v d)) c) := by
  calc
    sumL cs (fun c => g (omegaStep TreeN.zero v c) *
        -omegaOutFlux TreeN.zero v U c) =
      sumL cs (fun c => g (omegaStep TreeN.zero v c) *
        omegaHaarTransverse cs (fun d => h (omegaStep TreeN.zero v d)) c) := by
      apply sumL_congr
      intro c hc
      rw [omegaSiblingResponse_flux_is_negative_haar_detail v cs hcs hne h U E hU c hc, neg_neg]
    _ = sumL cs (fun c =>
        omegaHaarTransverse cs (fun d => g (omegaStep TreeN.zero v d)) c *
        omegaHaarTransverse cs (fun d => h (omegaStep TreeN.zero v d)) c) :=
      omegaHaar_detail_cross_pairing cs hne
        (fun d => g (omegaStep TreeN.zero v d))
        (fun d => h (omegaStep TreeN.zero v d))

end Rootless
end LocalStar
