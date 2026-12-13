import Rootless_Global.G494RealSectorGlobalDirichlet

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
variable (x : Comp (omegaHaarFormNorm _ hq hp))
local notation "U" => omegaHaarRealLift b root hq hp z label hl x
local notation "E" => omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)

include hpos

theorem omegaHaarRealLift_globalNull_cross (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M)
    (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V) :
    TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n) U V) 𝟘 :=
  omegaRealSectorCutCross_null (TreeN.succ b) root hq hpos U V E M
    (fun F hF => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨F,hF,rfl⟩)
    (omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x)
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x) hM hn

theorem omegaHaarRealLift_globalNull_lower (V : OmegaNode TreeN.zero → TreeR QStar)
    (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) : E + omegaRealEnergyOn V F ≤ M :=
  omegaRealSectorDirichlet_lower (TreeN.succ b) root hq hpos U V E
    (fun G hG => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨G,hG,rfl⟩)
    (omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x)
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x) hn M hM F hF

theorem omegaHaarRealLift_globalNull_upper (V : OmegaNode TreeN.zero → TreeR QStar)
    (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) : omegaRealEnergyOn (fun v => U v + V v) F ≤ E + M :=
  omegaRealSectorDirichlet_upper (TreeN.succ b) root hq hpos U V E
    (fun G hG => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨G,hG,rfl⟩)
    (omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x)
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x) hn M hM F hF

theorem omegaHaarRealLift_globalNull_exact (V : OmegaNode TreeN.zero → TreeR QStar)
    (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V)
    (M : TreeR QStar) (hM : TreeR.IsLUB (OmegaRealSampleEnergySet V) M) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => U v + V v)) (E+M) :=
  omegaRealSectorDirichlet_exact (TreeN.succ b) root hq hpos U V E
    (fun G hG => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨G,hG,rfl⟩)
    (omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x)
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x) hn M hM

theorem omegaHaarRealLift_globalNull_unique (V : OmegaNode TreeN.zero → TreeR QStar)
    (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ E) : ∀ v, V v = 𝟘 :=
  omegaRealSectorDirichlet_unique (TreeN.succ b) root hq hpos U V E
    (fun G hG => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨G,hG,rfl⟩)
    (omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x)
    (fun v => omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x) hn hM

theorem omegaHaarRealLift_globalNull_recover_energy (V : OmegaNode TreeN.zero → TreeR QStar)
    (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V)
    (M : TreeR QStar) (hM : TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => U v + V v)) M) :
    TreeR.IsLUB (OmegaRealSampleEnergySet V) (M + -E) := by
  constructor
  · intro a ha
    obtain ⟨F,hF,rfl⟩ := ha
    apply omegaReal_le_sub_of_add_le
    rw [add_comm]
    exact omegaHaarRealLift_globalNull_lower b root hq hp hpos z label hl x V hn M
      (fun G hG => hM.1 _ ⟨G,hG,rfl⟩) F hF
  · intro N hN
    have hm := hM.2 (E+N) (fun a ha => by
      obtain ⟨F,hF,rfl⟩ := ha
      exact omegaHaarRealLift_globalNull_upper b root hq hp hpos z label hl x V hn N
        (fun G hG => hN _ ⟨G,hG,rfl⟩) F hF)
    have h := TreeR.add_le_add_right (-E) hm
    rw [add_right_comm E N (-E),add_neg_cancel,zero_add] at h
    exact h

theorem omegaHaarRealLift_globalSameTrace_lower (W : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    E + omegaRealEnergyOn (fun v => W v + -U v) F ≤ M := by
  let V := fun v => W v + -U v
  have hn := omegaRealCylinderTrace_same_null hq root W U _ hW (omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x)
  have he : (fun v => U v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (U v) (W v),add_assoc,add_neg_cancel,add_zero]
  exact omegaHaarRealLift_globalNull_lower b root hq hp hpos z label hl x V hn M (by rw [he]; exact hM) F hF

include z label hl in
theorem omegaHaarRealLift_globalSameTrace_minimum (W : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) : E ≤ M := by
  have h := omegaHaarRealLift_globalSameTrace_lower b root hq hp hpos z label hl x W hW M hM [] (by trivial)
  change E + 𝟘 ≤ M at h
  rw [add_zero] at h
  exact h

theorem omegaHaarRealLift_globalSameTrace_unique (W : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)))
    (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ E) : W = U := by
  let V := fun v => W v + -U v
  have hn := omegaRealCylinderTrace_same_null hq root W U _ hW (omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x)
  have hzero : OmegaRealZeroEnergy V := by
    intro F hF
    have h := omegaHaarRealLift_globalSameTrace_lower b root hq hp hpos z label hl x W hW E hM F hF
    have hh := TreeR.add_le_add_left (-E) h
    rw [← add_assoc,neg_add_cancel,zero_add] at hh
    exact hh
  have hz := omegaRealZeroEnergy_meanSquareNull_zero _ hq root V hzero hn
  funext v
  have h := congrArg (fun a : TreeR QStar => a + U v) (hz v)
  change (W v + -U v) + U v = 𝟘 + U v at h
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h
  exact h

end

end Rootless
end LocalStar
