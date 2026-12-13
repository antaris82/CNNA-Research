import Rootless_Global.G103InfiniteBranchMean
import Rootless_Global.G20SiblingKirchhoff
import Rootless_Global.G18SiblingUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaFiniteChildSwap (i j c : TreeN) : TreeN :=
  if c = i then j else if c = j then i else c

theorem omegaFiniteChildSwap_left (i j : TreeN) :
    omegaFiniteChildSwap i j i = j := by
  unfold omegaFiniteChildSwap
  exact ite_eq_left rfl

theorem omegaBalancedConstantOnList_zero {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (f : α → QStar)
    (hbalanced : sumL cs f = 𝟘)
    (hconstant : ∀ c, InL c cs → ∀ d, InL d cs → f c = f d) :
    ∀ c, InL c cs → f c = 𝟘 := by
  obtain ⟨a, ha⟩ := hne
  have hsum : sumL cs f = sumL cs (fun _ => f a) := by
    apply sumL_congr
    intro c hc
    exact hconstant c hc a ha
  have hmean : omegaFiniteMean cs f = f a := by
    unfold omegaFiniteMean
    rw [hsum]
    exact omegaFiniteMean_constant_of_nonempty cs ⟨a, ha⟩ (f a)
  have hzero : omegaFiniteMean cs f = 𝟘 := by
    unfold omegaFiniteMean
    rw [hbalanced, mul_zero]
  have ha0 : f a = 𝟘 := hmean.symm.trans hzero
  intro c hc
  exact (hconstant c hc a ha).trans ha0

theorem omegaBalancedSwapInvariantOnList_zero
    (cs : List TreeN) (hne : ∃ c, InL c cs) (f : TreeN → QStar)
    (hbalanced : sumL cs f = 𝟘)
    (hinvariant : ∀ i j c, InL i cs → InL j cs → InL c cs →
      f (omegaFiniteChildSwap i j c) = f c) :
    ∀ c, InL c cs → f c = 𝟘 := by
  apply omegaBalancedConstantOnList_zero cs hne f hbalanced
  intro c hc d hd
  have h := hinvariant c d c hc hd hc
  rw [omegaFiniteChildSwap_left] at h
  exact h.symm

theorem omegaSymmetricLongitudinalToTransverse_zero
    (cs : List TreeN) (hne : ∃ c, InL c cs)
    (K : QStar → TreeN → QStar)
    (hbalanced : ∀ a, sumL cs (K a) = 𝟘)
    (hinvariant : ∀ a i j c, InL i cs → InL j cs → InL c cs →
      K a (omegaFiniteChildSwap i j c) = K a c) :
    ∀ a c, InL c cs → K a c = 𝟘 := by
  intro a c hc
  exact omegaBalancedSwapInvariantOnList_zero cs hne (K a)
    (hbalanced a) (hinvariant a) c hc

theorem omegaSiblingMeanPotential_uniform_flux_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (g : OmegaNode TreeN.zero → QStar)
    (huniform : ∀ c, InL c cs → ∀ d, InL d cs →
      g (omegaStep TreeN.zero v c) = g (omegaStep TreeN.zero v d)) :
    ∀ c, InL c cs → omegaOutFlux TreeN.zero v
      (omegaSiblingMeanPotential v cs g) c = 𝟘 := by
  apply omegaBalancedConstantOnList_zero cs hne
    (fun c => omegaOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs g) c)
    (omegaSiblingMeanPotential_Kirchhoff v cs hcs hne g)
  intro c hc d hd
  rw [omegaSiblingMeanPotential_flux_in v cs hcs g c hc,
      omegaSiblingMeanPotential_flux_in v cs hcs g d hd,
      huniform c hc d hd]


theorem omegaSiblingFreeResponse_uniform_flux_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E)
    (huniform : ∀ c, InL c cs → ∀ d, InL d cs →
      g (omegaStep TreeN.zero v c) = g (omegaStep TreeN.zero v d)) :
    ∀ c, InL c cs → omegaOutFlux TreeN.zero v U c = 𝟘 := by
  have heq := (omegaFiniteFreeResponse_finiteSiblings_unique
    v cs hcs hne g U E hU).1
  rw [heq]
  exact omegaSiblingMeanPotential_uniform_flux_zero v cs hcs hne g huniform

end Rootless
end LocalStar
