import Rootless_Global.G497RealFixedLeafDirichlet
import Rootless_Global.G496HaarLiftParameterIndependence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
local notation "q" => TreeN.succ (TreeN.succ b)
local notation "H" => omegaHaarRealLift b root hq hp z label hl
local notation "P" => omegaHaarFormBalanceProjection hq hp
local notation "J" => omegaHaarFormEmbed hq hp
local notation "C" => omegaSectorEdgeCut TreeN.zero root q

theorem omegaHaarRealLift_incomingRoot_zero (x : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaRealIncomingDrop (H x) root = 𝟘 :=
  omegaRealSectorIncomingRoot_zero q root (H x) _
    (fun F hF => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨F,hF,rfl⟩)
    (omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x)

theorem omegaHaarRealLift_cut_fixedLeaves_exact (x : Comp (omegaHaarFormNorm _ hq hp))
    (W : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN)
    (hW : ∀ w, InL w (omegaSectorWords q n) → W (omegaSelectedWordNode TreeN.zero root w) = H x (omegaSelectedWordNode TreeN.zero root w)) :
    omegaRealEnergyOn W (C n) = omegaRealEnergyOn (H x) (C n) +
      omegaRealEnergyOn (fun v => W v + -(H x v)) (C n) :=
  omegaRealSector_cut_fixedLeaves_exact (TreeN.succ b) root (H x) W
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x)
    (omegaHaarRealLift_incomingRoot_zero b root hq hp z label hl x) n hW

theorem omegaHaarRealLift_cut_fixedLeaves_minimum (x : Comp (omegaHaarFormNorm _ hq hp))
    (W : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN)
    (hW : ∀ w, InL w (omegaSectorWords q n) → W (omegaSelectedWordNode TreeN.zero root w) = H x (omegaSelectedWordNode TreeN.zero root w)) :
    omegaRealEnergyOn (H x) (C n) ≤ omegaRealEnergyOn W (C n) :=
  omegaRealSector_cut_fixedLeaves_minimum (TreeN.succ b) root (H x) W
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x)
    (omegaHaarRealLift_incomingRoot_zero b root hq hp z label hl x) n hW

theorem omegaHaarRealLift_cut_cross_eq_flux (x : Comp (omegaHaarFormNorm _ hq hp))
    (V : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN) :
    omegaRealPrimitiveCross (C n) (H x) V = -omegaRealSectorBoundary q root (H x) V n :=
  omegaRealSector_cut_cross_eq_boundaryFlux (TreeN.succ b) root (H x) V
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x)
    (omegaHaarRealLift_incomingRoot_zero b root hq hp z label hl x) n

theorem omegaHaarRealLift_boundaryFlux_form_converges (x y : Comp (omegaHaarFormNorm _ hq hp)) :
    TreeR.ConvergesTo (fun n => -omegaRealSectorBoundary q root (H x) (H y) n)
      (omegaHaarFormEnergyPairValue hq hp (P x) (P y)) := by
  have h := omegaHaarRealLift_cutCross_converges b root hq hp z label hl x y
  have he : (fun n => omegaRealPrimitiveCross (C n) (H x) (H y)) =
      fun n => -omegaRealSectorBoundary q root (H x) (H y) n :=
    funext (fun n => omegaHaarRealLift_cut_cross_eq_flux b root hq hp z label hl x (H y) n)
  rw [he] at h
  exact h

theorem omegaHaarRealLift_boundaryFlux_operator_converges (x y : Comp (omegaHaarFormNorm _ hq hp))
    (g : OmegaHaarCompletion _ hq) (hx : OmegaHaarTrackedBoundary _ hq (J x))
    (hy : OmegaHaarTrackedBoundary _ hq (J y)) (hg : OmegaHaarTrackedOperatorGraph hq (J x) g) :
    TreeR.ConvergesTo (fun n => -omegaRealSectorBoundary q root (H x) (H y) n) (cpair g (J y)) := by
  have h := omegaHaarRealLift_cutCross_operator b root hq hp z label hl x y g hx hy hg
  have he : (fun n => omegaRealPrimitiveCross (C n) (H x) (H y)) =
      fun n => -omegaRealSectorBoundary q root (H x) (H y) n :=
    funext (fun n => omegaHaarRealLift_cut_cross_eq_flux b root hq hp z label hl x (H y) n)
  rw [he] at h
  exact h

variable (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
include hpos

theorem omegaHaarRealLift_cutCross_sameTrace_converges (x y : Comp (omegaHaarFormNorm _ hq hp))
    (W : OmegaNode TreeN.zero → TreeR QStar) (hW : OmegaRealCylinderTraceOf hq root W (J (P y)))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) :
    TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (C n) (H x) W)
      (omegaHaarFormEnergyPairValue hq hp (P x) (P y)) := by
  let V := fun v => W v + -(H y v)
  let E := omegaHaarFormEnergyValue hq hp (P y)
  have he : (fun v => H y v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (H y v) (W v),add_assoc,add_neg_cancel,add_zero]
  have hn := omegaRealCylinderTrace_same_null hq root W (H y) _ hW
    (omegaHaarRealLift_trace_projected b root hq hp hpos z label hl y)
  have hb : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ omegaRealTwo * M + omegaRealTwo * E := by
    intro F hF
    apply omegaRealVariation_bound_of_competitor (H y) V E M
    · intro G hG
      exact (omegaHaarRealLift_energy_exact b root hq hp z label hl y).1 _ ⟨G,hG,rfl⟩
    · rw [he]
      exact hM
    · exact hF
  have hz := omegaHaarRealLift_globalNull_cross b root hq hp hpos z label hl x V _ hb hn
  have hs := TreeR.converges_add (omegaHaarRealLift_cutCross_converges b root hq hp z label hl x y) hz
  have hf : (fun n => omegaRealPrimitiveCross (C n) (H x) (H y) + omegaRealPrimitiveCross (C n) (H x) V) =
      fun n => omegaRealPrimitiveCross (C n) (H x) W := by
    funext n
    rw [← omegaRealPrimitiveCross_add_right,he]
  rw [hf,add_zero] at hs
  exact hs

theorem omegaHaarRealLift_boundaryFlux_sameTrace_converges (x y : Comp (omegaHaarFormNorm _ hq hp))
    (W : OmegaNode TreeN.zero → TreeR QStar) (hW : OmegaRealCylinderTraceOf hq root W (J (P y)))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) :
    TreeR.ConvergesTo (fun n => -omegaRealSectorBoundary q root (H x) W n)
      (omegaHaarFormEnergyPairValue hq hp (P x) (P y)) := by
  have h := omegaHaarRealLift_cutCross_sameTrace_converges b root hq hp z label hl hpos x y W hW M hM
  have he : (fun n => omegaRealPrimitiveCross (C n) (H x) W) =
      fun n => -omegaRealSectorBoundary q root (H x) W n :=
    funext (fun n => omegaHaarRealLift_cut_cross_eq_flux b root hq hp z label hl x W n)
  rw [he] at h
  exact h

theorem omegaHaarRealLift_boundaryFlux_sameTrace_operator (x y : Comp (omegaHaarFormNorm _ hq hp))
    (g : OmegaHaarCompletion _ hq) (hx : OmegaHaarTrackedBoundary _ hq (J x))
    (hy : OmegaHaarTrackedBoundary _ hq (J y)) (hg : OmegaHaarTrackedOperatorGraph hq (J x) g)
    (W : OmegaNode TreeN.zero → TreeR QStar) (hW : OmegaRealCylinderTraceOf hq root W (J y))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) :
    TreeR.ConvergesTo (fun n => -omegaRealSectorBoundary q root (H x) W n) (cpair g (J y)) := by
  have hfix : ∀ a : Comp (omegaHaarFormNorm _ hq hp), OmegaHaarTrackedBoundary _ hq (J a) → P a = a := by
    intro a ha
    apply omegaHaarFormEmbed_injective hq hp
    rw [omegaHaarFormBalanceProjection_embed,omegaHaarBalanceProjection_fixed hq _ ha]
  have ht : OmegaRealCylinderTraceOf hq root W (J (P y)) := by
    rw [hfix y hy]
    exact hW
  have hs := omegaHaarRealLift_boundaryFlux_sameTrace_converges b root hq hp z label hl hpos x y W ht M hM
  rw [hfix x hx,hfix y hy,omegaHaarFormEnergyPair_operator hq hp _ g hg x y rfl] at hs
  exact hs

end

end Rootless
end LocalStar
