import Rootless_Global.G447FiniteHarmonicBoundaryExtension
import Rootless_Global.G390EnergySupremumAddition

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaFiniteSelectedVariation_cofinal_cross_zero (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (U V : OmegaNode TreeN.zero → QStar)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaFiniteSelectedVariation root cs V) : OmegaCofinalCrossZero U V := by
  obtain ⟨moves,hmoves,he⟩ := hV
  intro F
  let S := omegaIntrinsicMoveEdges moves
  let G := FTree.dedupL (appL F S)
  have hG : NodupL G := FTree.nodup_dedupL _
  have hC : ∀ m, InL m moves → ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e G := by
    intro m hm e he
    exact (FTree.mem_dedupL _ e).mpr (inL_appL_right F (omegaIntrinsicMoveEdges_cover moves m hm e he))
  refine ⟨G,hG,fun e he => (FTree.mem_dedupL _ e).mpr (inL_appL_left S he),?_⟩
  rw [he]
  apply omegaFiniteCoMoving_cross_zero U moves G hG _ hC
  intro m hm
  rw [(hmoves m hm).2]
  exact hK m.vertex (hmoves m hm).1

theorem omegaFiniteSelectedVariation_energy_exists (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (V : OmegaNode TreeN.zero → QStar) (hV : OmegaFiniteSelectedVariation root cs V) :
    ∃ E : QStar, OmegaExactPrimitiveEnergy TreeN.zero V E := by
  obtain ⟨moves,_,he⟩ := hV
  rw [he]
  exact omegaFiniteCoMoving_exactEnergy_exists moves

theorem omegaFiniteSelectedVariation_energy_zero_iff (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (V : OmegaNode TreeN.zero → QStar) (hV : OmegaFiniteSelectedVariation root cs V)
    (E : QStar) (hE : OmegaExactPrimitiveEnergy TreeN.zero V E) : E = 𝟘 ↔ ∀ x, V x = 𝟘 := by
  constructor
  · intro hz x
    obtain ⟨moves,_,he⟩ := hV
    obtain ⟨a,ha⟩ := omegaFiniteCoMoving_zero_anchor moves
    have h0 : V a = 𝟘 := (congrFun he a).trans ha
    have hb : omegaEnergyBound TreeN.zero V 𝟘 := by
      rw [← hz]
      exact hE.1
    exact omegaZeroEnergy_unique_at_terminal V hb a 𝟘 h0 x
  · intro hz
    apply omegaExactPrimitiveEnergy_unique TreeN.zero V E 𝟘 hE
    constructor
    · intro F _
      have he : V = fun _ => (𝟘 : QStar) := funext hz
      rw [he,omegaEnergyOn_const]
      exact le_refl _
    · intro M hM
      exact omegaEnergyBound_nonneg _ _ _ hM

theorem omegaHaarFiniteLift_variation_exact (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (V : OmegaNode TreeN.zero → QStar)
    (hV : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (E : QStar) (hE : OmegaExactPrimitiveEnergy TreeN.zero V E) :
    OmegaExactPrimitiveEnergy TreeN.zero (fun x => omegaHaarFiniteLift b root p x + V x)
      (omegaHaarCoefficientEnergy b p + E) :=
  omegaCofinalCrossZero_energy_exact _ _ _ _ (omegaHaarFiniteLift_energy b root p hp z label hl) hE
    (omegaFiniteSelectedVariation_cofinal_cross_zero root _ _ V
      (fun v _ => omegaHaarFiniteLift_selectedKirchhoff b root v p hp z label hl) hV)

theorem omegaHaarFiniteLift_variation_minimum (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (V : OmegaNode TreeN.zero → QStar)
    (hV : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (fun x => omegaHaarFiniteLift b root p x + V x) M) :
    omegaHaarCoefficientEnergy b p ≤ M := by
  obtain ⟨E,hE⟩ := omegaFiniteSelectedVariation_energy_exists root _ V hV
  have hz : 𝟘 ≤ E := omegaEnergyBound_nonneg _ _ _ hE.1
  exact le_trans (le_add_of_nonneg_right hz) ((omegaHaarFiniteLift_variation_exact b root p hp z label hl V hV E hE).2 M hM)

theorem omegaHaarFiniteLift_variation_unique (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (V : OmegaNode TreeN.zero → QStar)
    (hV : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (hM : omegaEnergyBound TreeN.zero (fun x => omegaHaarFiniteLift b root p x + V x) (omegaHaarCoefficientEnergy b p)) :
    ∀ x, V x = 𝟘 := by
  obtain ⟨E,hE⟩ := omegaFiniteSelectedVariation_energy_exists root _ V hV
  have hh := (omegaHaarFiniteLift_variation_exact b root p hp z label hl V hV E hE).2 _ hM
  have hj := add_le_add_left (-omegaHaarCoefficientEnergy b p) hh
  have hleft : -omegaHaarCoefficientEnergy b p + (omegaHaarCoefficientEnergy b p + E) = E := by
    rw [← add_assoc,neg_add_cancel,zero_add]
  rw [hleft,neg_add_cancel] at hj
  have hz := TOField.le_antisymm hj (omegaEnergyBound_nonneg _ _ _ hE.1)
  exact (omegaFiniteSelectedVariation_energy_zero_iff root _ V hV E hE).mp hz

theorem omegaHaarFiniteLift_realDense_energy_add (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (eU eV : TreeR QStar)
    (hU : TreeR.IsLUB (OmegaRealSampleEnergySet (fun x => TreeR.ofQ (omegaHaarFiniteLift b root p x))) eU)
    (hE : TreeR.IsLUB (OmegaRealSampleEnergySet V) eV) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun x => TreeR.ofQ (omegaHaarFiniteLift b root p x) + V x)) (eU+eV) :=
  omegaRealDenseVariation_energy_isLUB_add root _ _ V _ (omegaHaarFiniteLift_energy b root p hp z label hl).1
    (fun v _ => omegaHaarFiniteLift_selectedKirchhoff b root v p hp z label hl) hV eU eV hU hE

end Rootless
end LocalStar
