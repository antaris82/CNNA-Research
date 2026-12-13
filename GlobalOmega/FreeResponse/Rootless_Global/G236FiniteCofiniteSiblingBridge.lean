import Rootless_Global.G17SiblingFreeResponse
import Rootless_Global.G233CofiniteSiblingEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless


theorem omegaFiniteCofiniteSibling_variance
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    sumL cs (fun c =>
      (m + -g (omegaStep TreeN.zero v c)) *
      (m + -g (omegaStep TreeN.zero v c))) =
      omegaSiblingMeanEnergy v cs g +
        natCast (countL cs) *
          ((m + -omegaSiblingMean v cs g) *
           (m + -omegaSiblingMean v cs g)) := by
  have hb : sumL cs (fun c =>
      omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c)) = 𝟘 :=
    omegaFiniteMean_balance cs hne
      (fun c => g (omegaStep TreeN.zero v c))
  have hd : sumL cs (fun c =>
      (m + -g (omegaStep TreeN.zero v c)) *
      (m + -g (omegaStep TreeN.zero v c))) =
      omegaSiblingMeanEnergy v cs g +
        sumL cs (fun _ => (m + -omegaSiblingMean v cs g) *
          (m + -omegaSiblingMean v cs g)) +
        (𝟙 + 𝟙) * ((m + -omegaSiblingMean v cs g) *
          sumL cs (fun c =>
            omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c))) :=
    omegaFiniteVarianceDecomposition cs
      (fun c => g (omegaStep TreeN.zero v c))
      (omegaSiblingMean v cs g) m
  rw [hb, mul_zero, mul_zero, add_zero, omegaFiniteSumConstant] at hd
  exact hd

theorem omegaFiniteCofiniteSibling_free_le_pinned
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    omegaSiblingMeanEnergy v cs g ≤
      sumL cs (fun c =>
        (m + -g (omegaStep TreeN.zero v c)) *
        (m + -g (omegaStep TreeN.zero v c))) := by
  exact omegaFiniteMean_min cs hne
    (fun c => g (omegaStep TreeN.zero v c)) m

theorem omegaFiniteCofiniteSibling_at_mean
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    sumL cs (fun c =>
      (omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c)) *
      (omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c))) =
      omegaSiblingMeanEnergy v cs g := by
  exact rfl

theorem omegaFiniteCofiniteSibling_unique_mean
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar)
    (hopt :
      sumL cs (fun c =>
        (m + -g (omegaStep TreeN.zero v c)) *
        (m + -g (omegaStep TreeN.zero v c))) ≤
      omegaSiblingMeanEnergy v cs g) :
    m = omegaSiblingMean v cs g := by
  exact omegaFiniteMean_unique cs hne
    (fun c => g (omegaStep TreeN.zero v c)) m hopt

theorem omegaFiniteCofiniteSibling_globalBridge
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      U v = m ∧
      (∀ c, U (omegaStep TreeN.zero v c) =
        if memB c cs then g (omegaStep TreeN.zero v c) else m) ∧
      omegaEnergyBound TreeN.zero U
        (omegaSiblingMeanEnergy v cs g +
          natCast (countL cs) *
            ((m + -omegaSiblingMean v cs g) *
             (m + -omegaSiblingMean v cs g))) ∧
      (∀ V M,
        (∀ c, InL c cs → V (omegaStep TreeN.zero v c) =
          g (omegaStep TreeN.zero v c)) →
        (∀ c, ¬ InL c cs → V (omegaStep TreeN.zero v c) = m) →
        omegaEnergyBound TreeN.zero V M →
        omegaSiblingMeanEnergy v cs g +
          natCast (countL cs) *
            ((m + -omegaSiblingMean v cs g) *
             (m + -omegaSiblingMean v cs g)) ≤ M) := by
  obtain ⟨U, hv, hchild, hE, hmin⟩ :=
    omegaCofiniteSibling_global_minimum v cs hcs
      (fun c => g (omegaStep TreeN.zero v c)) m
  have hvar := omegaFiniteCofiniteSibling_variance v cs hne g m
  refine ⟨U, hv, hchild, ?_, ?_⟩
  · rw [← hvar]
    exact hE
  · intro V M htrace hrest hM
    rw [← hvar]
    exact hmin V M htrace hrest hM

end Rootless
end LocalStar
