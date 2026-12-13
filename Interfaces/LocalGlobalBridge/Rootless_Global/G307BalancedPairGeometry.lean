import Rootless_Global.G303BalancedEnergyFormula

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaBalancedSidePotential_add
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (A B : TreeN → QStar) :
    omegaBalancedSidePotential b z label (fun c => A c + B c) =
      (fun v => omegaBalancedSidePotential b z label A v +
        omegaBalancedSidePotential b z label B v) := by
  funext v
  cases v with
  | spine y => exact (zero_add (𝟘 : QStar)).symm
  | side y d hd w =>
    change (if y = z ∧ d = label then
      omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
        (A (omegaSectorFirst w) + B (omegaSectorFirst w)) else 𝟘) =
      (if y = z ∧ d = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
          (A (omegaSectorFirst w)) else 𝟘) +
      (if y = z ∧ d = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
          (B (omegaSectorFirst w)) else 𝟘)
    by_cases h : y = z ∧ d = label
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      unfold omegaNoteSectorProfile
      rw [right_distrib]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_add]

theorem omegaBalancedSidePotential_neg
    (b : TreeN) (z : TreeZ) (label : TreeN) (A : TreeN → QStar) :
    omegaBalancedSidePotential b z label (fun c => -A c) =
      (fun v => -omegaBalancedSidePotential b z label A v) := by
  funext v
  cases v with
  | spine y => exact neg_zero.symm
  | side y d hd w =>
    change (if y = z ∧ d = label then
      omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
        (-A (omegaSectorFirst w)) else 𝟘) =
      -(if y = z ∧ d = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
          (A (omegaSectorFirst w)) else 𝟘)
    by_cases h : y = z ∧ d = label
    · rw [ite_eq_left h, ite_eq_left h]
      unfold omegaNoteSectorProfile
      rw [neg_mul]
    · rw [ite_eq_right h, ite_eq_right h, neg_zero]

theorem omegaBalancedSidePotential_sub
    (b : TreeN) (z : TreeZ) (label : TreeN) (A B : TreeN → QStar) :
    omegaBalancedSidePotential b z label (fun c => A c + -B c) =
      (fun v => omegaBalancedSidePotential b z label A v +
        -omegaBalancedSidePotential b z label B v) := by
  rw [omegaBalancedSidePotential_add, omegaBalancedSidePotential_neg]

def omegaBalancedPairCross (b : TreeN) (A B : TreeN → QStar) : QStar :=
  FinSum.sumC (TreeN.succ b) (fun c => A c.idx * B c.idx)

theorem omegaBalancedPairCross_comm (b : TreeN) (A B : TreeN → QStar) :
    omegaBalancedPairCross b A B = omegaBalancedPairCross b B A := by
  unfold omegaBalancedPairCross
  apply FinSum.sumC_congr
  intro c
  exact mul_comm _ _

theorem omegaBalancedPairCross_add_left (b : TreeN) (A B C : TreeN → QStar) :
    omegaBalancedPairCross b (fun c => A c + B c) C =
      omegaBalancedPairCross b A C + omegaBalancedPairCross b B C := by
  unfold omegaBalancedPairCross
  have h : (fun c : Child (TreeN.succ b) => (A c.idx + B c.idx) * C c.idx) =
      (fun c => A c.idx * C c.idx + B c.idx * C c.idx) := by
    funext c
    exact right_distrib _ _ _
  rw [h, FinSum.sumC_add]

theorem omegaBalancedPairCross_scale_left (b : TreeN) (q : QStar)
    (A B : TreeN → QStar) :
    omegaBalancedPairCross b (fun c => q * A c) B = q * omegaBalancedPairCross b A B := by
  unfold omegaBalancedPairCross
  have h : (fun c : Child (TreeN.succ b) => (q * A c.idx) * B c.idx) =
      (fun c => q * (A c.idx * B c.idx)) := by
    funext c
    exact mul_assoc _ _ _
  rw [h, FinSum.sumC_mul_left]

theorem omegaBalancedAmplitudeNorm_polarization (b : TreeN) (A B : TreeN → QStar) :
    omegaBalancedAmplitudeNorm b (fun c => A c + B c) =
      omegaBalancedAmplitudeNorm b A + omegaBalancedAmplitudeNorm b B +
        (omegaBalancedPairCross b A B + omegaBalancedPairCross b A B) := by
  unfold omegaBalancedAmplitudeNorm omegaBalancedPairCross
  have h : (fun c : Child (TreeN.succ b) =>
        (A c.idx + B c.idx) * (A c.idx + B c.idx)) =
      (fun c => (A c.idx * A c.idx + B c.idx * B c.idx) +
        (A c.idx * B c.idx + A c.idx * B c.idx)) := by
    funext c
    rw [right_distrib, left_distrib, left_distrib, mul_comm (B c.idx) (A c.idx),
      add_comm (A c.idx * B c.idx) (B c.idx * B c.idx), add_add_add_comm]
  rw [h, FinSum.sumC_add, FinSum.sumC_add, FinSum.sumC_add]

def omegaBalancedSectorPairEnergy (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (A B : TreeN → QStar) : TreeR QStar :=
  (omegaBalancedSideEnergySupData b z label hl (fun c => A c + -B c)).sup

theorem omegaBalancedSectorPairEnergy_formula (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (A B : TreeN → QStar) :
    omegaBalancedSectorPairEnergy b z label hl A B =
      TreeR.ofQ ((omegaBalancedAmplitudeNorm (TreeN.succ b) (fun c => A c + -B c) *
        inv (omegaNoteArity (TreeN.succ b))) *
        omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) :=
  omegaBalancedSide_global_energy_formula b z label hl (fun c => A c + -B c)

theorem omegaBalancedSectorPairEnergy_isLUB (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (A B : TreeN → QStar) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v =>
      TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label A v) +
        -TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label B v)))
      (omegaBalancedSectorPairEnergy b z label hl A B) := by
  have h := (omegaBalancedSideEnergySupData b z label hl (fun c => A c + -B c)).isLUB
  have hf : (fun v => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label A v) +
      -TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label B v)) =
      (fun v => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label
        (fun c => A c + -B c) v)) := by
    funext v
    rw [← TreeR.ofQ_neg, ← TreeR.ofQ_add, omegaBalancedSidePotential_sub]
  rw [hf]
  exact h

def omegaBalancedCrossEnergy (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (A B : TreeN → QStar) : TreeR QStar :=
  TreeR.ofQ ((omegaBalancedPairCross (TreeN.succ b) A B *
    inv (omegaNoteArity (TreeN.succ b))) *
    omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙)

theorem omegaBalancedGlobalEnergy_polarization (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (A B : TreeN → QStar) :
    (omegaBalancedSideEnergySupData b z label hl (fun c => A c + B c)).sup =
      (omegaBalancedSideEnergySupData b z label hl A).sup +
      (omegaBalancedSideEnergySupData b z label hl B).sup +
      (omegaBalancedCrossEnergy b z label hl A B + omegaBalancedCrossEnergy b z label hl A B) := by
  rw [omegaBalancedSide_global_energy_formula, omegaBalancedSide_global_energy_formula,
    omegaBalancedSide_global_energy_formula, omegaBalancedAmplitudeNorm_polarization]
  unfold omegaBalancedCrossEnergy
  rw [right_distrib, right_distrib, right_distrib, right_distrib,
    ← TreeR.ofQ_add, ← TreeR.ofQ_add, ← TreeR.ofQ_add, right_distrib, right_distrib]

theorem omegaBalancedSectorPairEnergy_pinned_isLUB (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (A B : TreeN → QStar) (a : OmegaNode TreeN.zero)
    (hA : omegaBoundedEnergy TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label A))
    (hB : omegaBoundedEnergy TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label B)) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v =>
      (omegaPinnedRationalPotential a (omegaBalancedSidePotential (TreeN.succ b) z label A) hA).potential v +
        -(omegaPinnedRationalPotential a (omegaBalancedSidePotential (TreeN.succ b) z label B) hB).potential v))
      (omegaBalancedSectorPairEnergy b z label hl A B) := by
  have h := omegaBalancedSectorPairEnergy_isLUB b z label hl A B
  constructor
  · intro x hx
    obtain ⟨F, hF, he⟩ := hx
    apply h.1 x
    refine ⟨F, hF, ?_⟩
    rw [omegaPinnedRational_difference_energyOn,
      ← omegaRealEnergyOn_ofQ (fun v => omegaBalancedSidePotential (TreeN.succ b) z label A v +
        -omegaBalancedSidePotential (TreeN.succ b) z label B v) F] at he
    have hf : (fun v => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label A v) +
        -TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label B v)) =
        (fun v => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label A v +
          -omegaBalancedSidePotential (TreeN.succ b) z label B v)) := by
      funext v
      rw [TreeR.ofQ_add, TreeR.ofQ_neg]
    rw [hf]
    exact he
  · intro y hy
    apply h.2 y
    intro x hx
    obtain ⟨F, hF, he⟩ := hx
    apply hy x
    refine ⟨F, hF, ?_⟩
    rw [omegaPinnedRational_difference_energyOn,
      ← omegaRealEnergyOn_ofQ (fun v => omegaBalancedSidePotential (TreeN.succ b) z label A v +
        -omegaBalancedSidePotential (TreeN.succ b) z label B v) F]
    have hf : (fun v => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label A v) +
        -TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label B v)) =
        (fun v => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label A v +
          -omegaBalancedSidePotential (TreeN.succ b) z label B v)) := by
      funext v
      rw [TreeR.ofQ_add, TreeR.ofQ_neg]
    rw [← hf]
    exact he

end Rootless
end LocalStar
