import Phase3_0091.GradientComparison
import Rootless_Global.G746BoundedEnergyTailTightLPO

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

theorem p3cp_gradient_surjective_representable (p : OmegaNode TreeN.zero)
    (hs : Function.Surjective (p3coNamedGradient p)) (U : OmegaPinnedRealEnergyCarrier p) :
    r26HaarRepresentable p U := by
  obtain ⟨X,hX⟩ := hs (r29GradientOf p U)
  exact ⟨X,(r29GradientOf_bijective p).1 hX⟩

theorem p3cp_gradient_surjective_lpo (p : OmegaNode TreeN.zero)
    (hs : Function.Surjective (p3coNamedGradient p)) : TreeR.LPO := by
  apply r27LPO_of_pinnedTailTight p
  intro U
  exact ((r26HaarRepresentable_iff_names_locatedTail p U).mp
    (p3cp_gradient_surjective_representable p hs U)).2.2

theorem p3cp_gradient_surjective_iff_lpo_of_choice (hc : TreeR.ChoiceNN)
    (p : OmegaNode TreeN.zero) : Function.Surjective (p3coNamedGradient p) ↔ TreeR.LPO :=
  ⟨p3cp_gradient_surjective_lpo p,fun hl => p3co_named_gradient_surjective_of_lpo_choice hl hc p⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cp_gradient_surjective_representable
#print axioms LocalStar.Rootless.p3cp_gradient_surjective_lpo
#print axioms LocalStar.Rootless.p3cp_gradient_surjective_iff_lpo_of_choice
