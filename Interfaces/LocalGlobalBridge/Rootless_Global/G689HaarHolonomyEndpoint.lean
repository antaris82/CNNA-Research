import Rootless_Global.G636HaarBasedMarkingHolonomy
import Rootless_Global.G557HaarCompletionModuleLaws

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r181Holonomy_inverse_adjoint (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hH : r173Holonomy p v c M H) :
    ∃ K : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p,
      r173Holonomy p v c M K ∧
      ∀ U V, r173MarkingMember p v c M U → r173MarkingMember p v c M V →
        omegaHaarCompletion_pair p (H U) V = omegaHaarCompletion_pair p U (K V) := by
  obtain ⟨K,hK,hi⟩ := r173Holonomy_inverse p v c M H hH
  refine ⟨K,hK,?_⟩
  intro U V hU hV
  calc
    _ = omegaHaarCompletion_pair p (H U) (H (K V)) := congrArg (omegaHaarCompletion_pair p (H U)) (hi V hV).2.symm
    _ = _ := r173Holonomy_pair p v c M H hH U (K V) hU (r173Holonomy_member p v c M K hK V hV)

theorem r181Holonomy_not_unique_endpoint (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hH : r173Holonomy p v c M H) (U : OmegaHaarNamedEnergyCompletion p)
    (hne : H U ≠ U) :
    ¬ ∃ endpoint : OmegaHaarNamedEnergyCompletion p,
      ∀ K : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p,
        r173Holonomy p v c M K → K U = endpoint := by
  rintro ⟨E,hE⟩
  apply hne
  exact (hE H hH).trans (hE id (r173Holonomy_id p v c M)).symm

theorem r181MarkedRectangle_endpointObstruction (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs)
    (hv : InL c cs) (hl : ∀ j, InL j cs → InL j es) (hr : ∀ j, InL j ds → InL j fs)
    (hleft : countL cs ≠ countL es) (hright : countL ds ≠ countL fs)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hb : TreeN.PathLT TreeN.zero (countL es))
    (hm : TreeN.PathLT TreeN.zero (countL ds)) (hn : TreeN.PathLT TreeN.zero (countL fs)) :
    let M : r173Marking c := ⟨cs,ds,hc,hd,hv,ha,hm⟩
    ¬ ∃ endpoint : OmegaHaarNamedEnergyCompletion p,
      ∀ K : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p,
        r173Holonomy p v c M K → K (r173MarkingA p v c M) = endpoint := by
  dsimp only
  obtain ⟨H,hH,hne⟩ := r173MarkedRectangle_holonomy_exists p v c cs es ds fs hc he hd hf hv hl hr hleft hright ha hb hm hn
  exact r181Holonomy_not_unique_endpoint p v c _ H hH _ hne

end Rootless
end LocalStar
