import Rootless_Global.G59TwoBranchTheveninAlgebra

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaBalancedPairEnergy (c a b d : QStar)
    (hbal : a + c * b = 𝟘) (hdelta : b + -a = d) :
    a * a + c * (b * b) = (c * b) * d := by
  have ha : -(c * b) = a :=
    CRing.neg_eq_of_add_eq_zero (by rw [add_comm]; exact hbal)
  calc
    a * a + c * (b * b) = -(c * b) * a + (c * b) * b := by
      rw [ha, mul_assoc]
    _ = (c * b) * (-a + b) := by
      rw [left_distrib, mul_neg, neg_mul]
    _ = (c * b) * d := by
      apply congrArg (fun t : QStar => (c * b) * t)
      rw [add_comm (-a) b]
      exact hdelta

theorem omegaSeriesOptimalNode_balance (P : OmegaTheveninProfile) (x : QStar)
    (hc : 𝟘 ≤ P.conductance) :
    (omegaSeriesOptimalNode P x + -x) +
      P.conductance * (omegaSeriesOptimalNode P x + -P.source) = 𝟘 := by
  have h := omegaWeightedCenter_balance (omegaSeriesWeights P x)
    Prod.fst Prod.snd
    (ne_of_lt (omegaSeriesWeights_total_pos P x hc)).symm
  change 𝟙 * (omegaSeriesOptimalNode P x + -x) +
      (P.conductance * (omegaSeriesOptimalNode P x + -P.source) + 𝟘) = 𝟘 at h
  rw [one_mul, add_zero] at h
  exact h

theorem omegaSeriesOptimalNode_scaledDrop (P : OmegaTheveninProfile)
    (x : QStar) (hc : 𝟘 ≤ P.conductance) :
    omegaSeriesOptimalNode P x + -P.source =
      inv (𝟙 + P.conductance) * (x + -P.source) := by
  let z := omegaSeriesOptimalNode P x
  let c := P.conductance
  let a := z + -x
  let b := z + -P.source
  let d := x + -P.source
  have hbal : a + c * b = 𝟘 := omegaSeriesOptimalNode_balance P x hc
  have hstep : a + d = b := CRing.sub_add_sub z x P.source
  have hkpos : 𝟘 < (𝟙 : QStar) + c := by
    have h := omegaSeriesWeights_total_pos P x hc
    change 𝟘 < (𝟙 : QStar) + (c + 𝟘) at h
    rw [add_zero] at h
    exact h
  have hsum : (𝟙 + c) * b = d := by
    calc
      (𝟙 + c) * b = b + c * b := by rw [right_distrib, one_mul]
      _ = (a + d) + c * b :=
        congrArg (fun t : QStar => t + c * b) hstep.symm
      _ = (a + c * b) + d := by
        rw [add_assoc, add_comm d (c * b), ← add_assoc]
      _ = d := by rw [hbal, zero_add]
  change b = inv (𝟙 + c) * d
  exact LocalStar.eq_inv_mul_of_mul_eq (ne_of_lt hkpos).symm hsum

theorem omegaSeriesEnergy_optimal_value (P : OmegaTheveninProfile)
    (x : QStar) (hc : 𝟘 ≤ P.conductance) :
    omegaSeriesEnergy P x (omegaSeriesOptimalNode P x) =
      P.residual + omegaSeriesEffectiveConductance P.conductance *
        ((x + -P.source) * (x + -P.source)) := by
  let z := omegaSeriesOptimalNode P x
  let c := P.conductance
  let a := z + -x
  let b := z + -P.source
  let d := x + -P.source
  have hbal : a + c * b = 𝟘 := omegaSeriesOptimalNode_balance P x hc
  have hstep : a + d = b := CRing.sub_add_sub z x P.source
  have hdelta : b + -a = d := by
    calc
      b + -a = (a + d) + -a := by rw [hstep]
      _ = d := by
        rw [add_assoc, add_comm d (-a), ← add_assoc,
          add_neg_cancel, zero_add]
  have hscaled : b = inv (𝟙 + c) * d :=
    omegaSeriesOptimalNode_scaledDrop P x hc
  have hpair : a * a + c * (b * b) =
      omegaSeriesEffectiveConductance c * (d * d) := by
    calc
      a * a + c * (b * b) = (c * b) * d :=
        omegaBalancedPairEnergy c a b d hbal hdelta
      _ = (c * (inv (𝟙 + c) * d)) * d := by rw [hscaled]
      _ = ((c * inv (𝟙 + c)) * d) * d := by rw [← mul_assoc]
      _ = (c * inv (𝟙 + c)) * (d * d) := mul_assoc _ _ _
      _ = omegaSeriesEffectiveConductance c * (d * d) := rfl
  change P.residual + a * a + c * (b * b) =
    P.residual + omegaSeriesEffectiveConductance c * (d * d)
  rw [add_assoc, hpair]

def omegaSeriesReducedProfile (P : OmegaTheveninProfile) :
    OmegaTheveninProfile :=
  { conductance := omegaSeriesEffectiveConductance P.conductance
    source := P.source
    residual := P.residual }

theorem omegaSeriesReducedProfile_energy (P : OmegaTheveninProfile)
    (x : QStar) (hc : 𝟘 ≤ P.conductance) :
    omegaTheveninEnergy (omegaSeriesReducedProfile P) x =
      omegaSeriesEnergy P x (omegaSeriesOptimalNode P x) := by
  change P.residual + omegaSeriesEffectiveConductance P.conductance *
      ((x + -P.source) * (x + -P.source)) =
        omegaSeriesEnergy P x (omegaSeriesOptimalNode P x)
  exact (omegaSeriesEnergy_optimal_value P x hc).symm

theorem omegaSeriesReducedProfile_min (P : OmegaTheveninProfile)
    (x z : QStar) (hc : 𝟘 ≤ P.conductance) :
    omegaTheveninEnergy (omegaSeriesReducedProfile P) x ≤
      omegaSeriesEnergy P x z := by
  calc
    omegaTheveninEnergy (omegaSeriesReducedProfile P) x =
        omegaSeriesEnergy P x (omegaSeriesOptimalNode P x) :=
      omegaSeriesReducedProfile_energy P x hc
    _ ≤ omegaSeriesEnergy P x z := omegaSeriesOptimalNode_min P x z hc

theorem omegaSeriesReducedProfile_unique (P : OmegaTheveninProfile)
    (x z : QStar) (hc : 𝟘 ≤ P.conductance)
    (hopt : omegaSeriesEnergy P x z ≤
      omegaTheveninEnergy (omegaSeriesReducedProfile P) x) :
    z = omegaSeriesOptimalNode P x := by
  rw [omegaSeriesReducedProfile_energy P x hc] at hopt
  exact omegaSeriesOptimalNode_unique P x z hc hopt

theorem omegaSeriesReducedProfile_conductance_pos
    (P : OmegaTheveninProfile) (hc : 𝟘 < P.conductance) :
    𝟘 < (omegaSeriesReducedProfile P).conductance := by
  change 𝟘 < omegaSeriesEffectiveConductance P.conductance
  exact omegaSeriesEffectiveConductance_pos P.conductance hc

theorem omegaSeriesReducedProfile_exact_min
    (P : OmegaTheveninProfile) (x : QStar)
    (hc : 𝟘 ≤ P.conductance) :
    ∃ z : QStar,
      omegaSeriesEnergy P x z = omegaTheveninEnergy (omegaSeriesReducedProfile P) x ∧
      (∀ y : QStar, omegaSeriesEnergy P x z ≤ omegaSeriesEnergy P x y) ∧
      (∀ y : QStar, omegaSeriesEnergy P x y ≤ omegaSeriesEnergy P x z → y = z) := by
  refine ⟨omegaSeriesOptimalNode P x, ?_, ?_, ?_⟩
  · exact (omegaSeriesReducedProfile_energy P x hc).symm
  · intro y
    exact omegaSeriesOptimalNode_min P x y hc
  · intro y hy
    exact omegaSeriesOptimalNode_unique P x y hc hy

end Rootless
end LocalStar
