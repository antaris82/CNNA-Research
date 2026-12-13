import Rootless_Global.G356ConstructiveBinaryChildSelection
open CSR CRing TField TOField ListOps
namespace LocalStar
namespace Rootless
theorem omegaBinaryEnergy_enum (f : Child omegaBinaryAlphabet → QStar) :
 sumL (Child.enum omegaBinaryAlphabet) f = f omegaBinaryChildFirst + f omegaBinaryChildSecond := by
 change f _ + (f _ + 𝟘) = _
 rw [add_zero]
 rfl
theorem omegaBinaryEnergy_level_sum (n : TreeN) (f : Word (Child omegaBinaryAlphabet) → QStar) :
 sumL (omegaSectorWords omegaBinaryAlphabet (TreeN.succ n)) f =
 sumL (omegaSectorWords omegaBinaryAlphabet n)
   (fun w => sumL (Child.enum omegaBinaryAlphabet) (fun c => f (c :: w))) := by
 change sumL (bindL (fun c => mapL (fun w => c :: w) (omegaSectorWords omegaBinaryAlphabet n)) (Child.enum omegaBinaryAlphabet)) f = _
 rw [sumL_bindL]
 have h : (fun c : Child omegaBinaryAlphabet => sumL (mapL (fun w => c :: w) (omegaSectorWords omegaBinaryAlphabet n)) f) =
     (fun c => sumL (omegaSectorWords omegaBinaryAlphabet n) (fun w => f (c :: w))) := by
   funext c
   exact sectorSumMap _ _ _
 rw [h, sumL_swap]

def omegaBinaryEnergy_difference (root : OmegaNode TreeN.zero) (ι : Child omegaBinaryAlphabet → TreeN)
    (U : OmegaNode TreeN.zero → QStar) (b : QStar)
    (w : Word (Child omegaBinaryAlphabet)) : QStar :=
  U (omegaBinaryChartNode root ι w) + -b

def omegaBinaryEnergy_levelSquare (root : OmegaNode TreeN.zero) (ι : Child omegaBinaryAlphabet → TreeN)
    (U : OmegaNode TreeN.zero → QStar) (b : QStar) (n : TreeN) : QStar :=
  sumL (omegaSectorWords omegaBinaryAlphabet n) (fun w => omegaBinaryEnergy_difference root ι U b w * omegaBinaryEnergy_difference root ι U b w)

theorem omegaBinaryEnergy_level_step (root : OmegaNode TreeN.zero) (ι : Child omegaBinaryAlphabet → TreeN)
    (U : OmegaNode TreeN.zero → QStar) (b : QStar) (n : TreeN) :
    omegaBinaryEnergy_levelSquare root ι U b n ≤ omegaEnergyOn TreeN.zero U (omegaBinaryEmbeddedLevel root ι n) +
      omegaBinaryEnergy_levelSquare root ι U b (TreeN.succ n) := by
  unfold omegaBinaryEnergy_levelSquare
  rw [omegaBinaryEnergy_level_sum]
  unfold omegaEnergyOn omegaBinaryEmbeddedLevel
  rw [sumL_bindL]
  have hcost : (fun w => sumL (mapL (omegaBinaryChartEdge root ι w) (Child.enum omegaBinaryAlphabet)) (omegaEdgeCost TreeN.zero U)) =
      (fun w => sumL (Child.enum omegaBinaryAlphabet) (fun c => omegaEdgeCost TreeN.zero U (omegaBinaryChartEdge root ι w c))) := by
    funext w
    exact sectorSumMap _ _ _
  rw [hcost, ← sumL_add]
  apply sumL_le
  intro w hw
  rw [omegaBinaryEnergy_enum, omegaBinaryEnergy_enum]
  let x := omegaBinaryChartNode root ι w
  let y := omegaBinaryChartNode root ι (omegaBinaryChildFirst :: w)
  let z := omegaBinaryChartNode root ι (omegaBinaryChildSecond :: w)
  have h := omegaBinary_capacity_step (U x + -b) (U y + -b) (U z + -b)
  rw [CRing.sub_sub_sub_cancel, CRing.sub_sub_sub_cancel] at h
  change (U x + -b) * (U x + -b) ≤
    (U x + -U y) * (U x + -U y) + (U x + -U z) * (U x + -U z) +
    ((U y + -b) * (U y + -b) + (U z + -b) * (U z + -b))
  simpa only [add_assoc, add_comm, add_left_comm] using h
theorem omegaBinaryEnergy_cut_bound (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (U : OmegaNode TreeN.zero → QStar)
    (b : QStar) (n : TreeN) :
    omegaBinaryEnergy_levelSquare root ι U b TreeN.zero ≤
      omegaEnergyOn TreeN.zero U (omegaBinaryEmbeddedCut root ι n) +
        omegaBinaryEnergy_levelSquare root ι U b n := by
  induction n with
  | nil =>
    change omegaBinaryEnergy_levelSquare root ι U b TreeN.zero ≤
      𝟘 + omegaBinaryEnergy_levelSquare root ι U b TreeN.zero
    rw [zero_add]
    exact le_refl _
  | cons a n ih =>
    cases a
    have hs := omegaBinaryEnergy_level_step root ι U b n
    have h := le_trans ih (add_le_add_left _ hs)
    change omegaBinaryEnergy_levelSquare root ι U b TreeN.zero ≤
      omegaEnergyOn TreeN.zero U (omegaBinaryEmbeddedCut root ι n) +
        (omegaEnergyOn TreeN.zero U (omegaBinaryEmbeddedLevel root ι n) +
          omegaBinaryEnergy_levelSquare root ι U b (TreeN.succ n)) at h
    change omegaBinaryEnergy_levelSquare root ι U b TreeN.zero ≤
      omegaEnergyOn TreeN.zero U (appL (omegaBinaryEmbeddedLevel root ι n)
        (omegaBinaryEmbeddedCut root ι n)) + _
    change omegaBinaryEnergy_levelSquare root ι U b TreeN.zero ≤
      omegaEnergyOn TreeN.zero U (appL (omegaBinaryEmbeddedLevel root ι n)
        (omegaBinaryEmbeddedCut root ι n)) +
          omegaBinaryEnergy_levelSquare root ι U b (TreeN.succ n)
    simpa only [omegaEnergyOn, sumL_appL, add_assoc, add_comm, add_left_comm] using h

theorem omegaBinaryEnergy_level_zero (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (U : OmegaNode TreeN.zero → QStar)
    (b : QStar) (n : TreeN)
    (h : ∀ w, InL w (omegaSectorWords omegaBinaryAlphabet n) →
      U (omegaBinaryChartNode root ι w) = b) :
    omegaBinaryEnergy_levelSquare root ι U b n = 𝟘 := by
  unfold omegaBinaryEnergy_levelSquare
  apply sumL_eq_zero
  intro w hw
  unfold omegaBinaryEnergy_difference
  rw [h w hw, add_neg_cancel, mul_zero]

theorem omegaBinaryEnergy_root_square (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (U : OmegaNode TreeN.zero → QStar)
    (b : QStar) :
    omegaBinaryEnergy_levelSquare root ι U b TreeN.zero = (U root + -b) * (U root + -b) := by
  change (U root + -b) * (U root + -b) + 𝟘 = _
  rw [add_zero]

theorem omegaBinaryEmbeddedCut_capacity (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (U : OmegaNode TreeN.zero → QStar)
    (b : QStar) (n : TreeN)
    (h : ∀ w, InL w (omegaSectorWords omegaBinaryAlphabet n) →
      U (omegaBinaryChartNode root ι w) = b) :
    (U root + -b) * (U root + -b) ≤
      omegaEnergyOn TreeN.zero U (omegaBinaryEmbeddedCut root ι n) := by
  have hc := omegaBinaryEnergy_cut_bound root ι U b n
  rw [omegaBinaryEnergy_root_square, omegaBinaryEnergy_level_zero root ι U b n h, add_zero] at hc
  exact hc

theorem omegaBinaryEmbeddedCut_capacity_global (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (hι : Function.Injective ι)
    (U : OmegaNode TreeN.zero → QStar) (b M : QStar) (n : TreeN)
    (h : ∀ w, InL w (omegaSectorWords omegaBinaryAlphabet n) →
      U (omegaBinaryChartNode root ι w) = b)
    (hM : omegaEnergyBound TreeN.zero U M) :
    (U root + -b) * (U root + -b) ≤ M :=
  le_trans (omegaBinaryEmbeddedCut_capacity root ι U b n h)
    (omegaBinaryEmbeddedCut_energy_le_global root ι hι U M hM n)

theorem omegaBinaryChosenCut_capacity (root : OmegaNode TreeN.zero)
    (c₀ c₁ : TreeN) (U : OmegaNode TreeN.zero → QStar) (b : QStar) (n : TreeN)
    (h : ∀ w, InL w (omegaSectorWords omegaBinaryAlphabet n) →
      U (omegaBinaryChartNode root (omegaBinaryPairEmbedding c₀ c₁) w) = b) :
    (U root + -b) * (U root + -b) ≤
      omegaEnergyOn TreeN.zero U (omegaBinaryChosenCut root c₀ c₁ n) :=
  omegaBinaryEmbeddedCut_capacity root (omegaBinaryPairEmbedding c₀ c₁) U b n h

theorem omegaBinaryChosenCut_capacity_global (root : OmegaNode TreeN.zero)
    (c₀ c₁ : TreeN) (hne : c₀ ≠ c₁) (U : OmegaNode TreeN.zero → QStar)
    (b M : QStar) (n : TreeN)
    (h : ∀ w, InL w (omegaSectorWords omegaBinaryAlphabet n) →
      U (omegaBinaryChartNode root (omegaBinaryPairEmbedding c₀ c₁) w) = b)
    (hM : omegaEnergyBound TreeN.zero U M) :
    (U root + -b) * (U root + -b) ≤ M :=
  omegaBinaryEmbeddedCut_capacity_global root (omegaBinaryPairEmbedding c₀ c₁)
    (omegaBinaryPairEmbedding_injective c₀ c₁ hne) U b M n h hM

end Rootless
end LocalStar
