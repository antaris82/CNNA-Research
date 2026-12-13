import Rootless_Global.G749PinnedGradientGaugeEquivalence
import Rootless_Global.G745HaarTailStrength
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

def p3coNamedGradient (p : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion p) : r29SquareGradient :=
  r29GradientOf p (omegaHaarNamedEnergyCompletion_pinned p X)

theorem p3co_named_gradient_injective (p : OmegaNode TreeN.zero) : Function.Injective (p3coNamedGradient p) := by
  intro X Y h
  exact omegaHaarNamedEnergyCompletion_pinned_injective p ((r29GradientOf_bijective p).1 h)

theorem p3co_named_gradient_surjective_of_lpo_choice (hl : TreeR.LPO) (hc : TreeR.ChoiceNN)
    (p : OmegaNode TreeN.zero) : Function.Surjective (p3coNamedGradient p) := by
  intro g
  obtain ⟨X,hX⟩ := r27AllHaarRepresentable_of_lpo_choice hl hc p (r29IntegralOf p g)
  exact ⟨X,(congrArg (r29GradientOf p) hX).trans (r29GradientOf_integral p g)⟩

theorem p3co_named_gradient_finite_energy (p : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion p)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p X).potential F =
      SComplex.sumRL F (fun e => (p3coNamedGradient p X).1 e * (p3coNamedGradient p X).1 e) := by
  have h := r29IntegralOf_energyOn p (p3coNamedGradient p X) F
  change omegaRealEnergyOn (r29IntegralOf p (r29GradientOf p (omegaHaarNamedEnergyCompletion_pinned p X))).potential F = _ at h
  rw [r29IntegralOf_gradient] at h
  exact h

theorem p3co_named_gradient_coordinate (p : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion p)
    (e : OmegaOrientedEdge TreeN.zero) : (p3coNamedGradient p X).1 e = r164EdgeCoord p X e :=
  (r164EdgeCoord_drop p X e).symm

theorem p3co_named_gradient_energy_lub (p : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion p) :
    TreeR.IsLUB (OmegaRealEdgeSquareSampleSet (p3coNamedGradient p X).1) (omegaHaarCompletion_energy p X) := by
  have h := omegaHaarCompletion_energy_exact p X
  have he : OmegaRealSampleEnergySet (omegaHaarNamedEnergyCompletion_pinned p X).potential =
      OmegaRealEdgeSquareSampleSet (p3coNamedGradient p X).1 := by
    funext t
    apply propext
    constructor
    · rintro ⟨F,hF,ht⟩
      exact ⟨F,hF,ht.trans (p3co_named_gradient_finite_energy p X F)⟩
    · rintro ⟨F,hF,ht⟩
      exact ⟨F,hF,ht.trans (p3co_named_gradient_finite_energy p X F).symm⟩
  rw [he] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3coNamedGradient
#print axioms LocalStar.Rootless.p3co_named_gradient_injective
#print axioms LocalStar.Rootless.p3co_named_gradient_surjective_of_lpo_choice
#print axioms LocalStar.Rootless.p3co_named_gradient_finite_energy
#print axioms LocalStar.Rootless.p3co_named_gradient_coordinate
#print axioms LocalStar.Rootless.p3co_named_gradient_energy_lub
