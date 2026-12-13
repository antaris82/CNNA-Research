import Rootless_Global.G717HaarRegionalDynamics
import Rootless_Global.G707HaarDirectedResponseConvergence
import Rootless_Global.G378RealSelectedIntrinsicClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r186Reflection_eq_projector_eq (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_reflection p a U = omegaHaarCompletion_reflection p d U) :
    omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_reminimize p d U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have he := congrArg (omegaHaarCompletion_pair p C) h
  rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_pair_reflection_right] at he
  have hh := congrArg (fun t : TreeR QStar => TreeR.ofQ omegaHalfQ * t) (CRing.add_right_cancel he)
  rw [omegaRealHalf_two_mul,omegaRealHalf_two_mul] at hh
  exact hh

theorem r186AllStepFixed_projectors_equal (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ a d, omegaHaarCompletion_responseStep p a d U = U) (a d : OmegaHaarAnchorIndex) :
    omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_reminimize p d U := by
  apply r186Reflection_eq_projector_eq p a d U
  have he := congrArg (omegaHaarCompletion_reflection p a) (h a d)
  change omegaHaarCompletion_reflection p a (omegaHaarCompletion_reflection p a (omegaHaarCompletion_reflection p d U)) = omegaHaarCompletion_reflection p a U at he
  rw [omegaHaarCompletion_reflection_involution] at he
  exact he.symm

theorem r186EqualProjectors_zero (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ a d, omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_reminimize p d U) (a : OmegaHaarAnchorIndex) :
    omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p := by
  apply r164EdgeCoord_ext p
  intro e
  let d' : OmegaHaarAnchorIndex := ⟨omegaStep TreeN.zero e.1 e.2,TreeN.zero⟩
  have hm : r185OmitRegion e d' := r185ChildAnchor_omits_parentEdge e.1 TreeN.zero e.2 e.2
  rw [h a d']
  unfold r164EdgeCoord
  rw [r163EdgeUnit_pair p (omegaHaarCompletion_reminimize p d' U) e,omegaHaarCompletion_pair_zero_left]
  exact omegaHaarCompletion_reminimize_omittedEdge_zero p d' U e hm

theorem r186AllProjectors_zero (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ a, omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p) : U = omegaHaarCompletion_zero p := by
  have hr (a : OmegaHaarAnchorIndex) : omegaHaarCompletion_residual p a U = U := by
    unfold omegaHaarCompletion_residual
    rw [h a]
    apply omegaHaarCompletion_pair_ext p
    intro C
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  have he : omegaHaarCompletion_energy p U = 𝟘 := by
    apply omegaRealClose_all_eps_eq
    intro k
    obtain ⟨a,ha⟩ := r185Directed_response_energy p U k
    have hh := ha a (omegaHaarAnchorLE_refl a)
    rw [hr a] at hh
    constructor
    · rw [zero_add]
      exact hh
    · have hh := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p U) (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))
      rw [zero_add] at hh
      exact hh
  apply (omegaHaarCompletion_pair_definite p U).mp
  rw [omegaHaarCompletion_pair_self p U]
  exact he

theorem r186AllStepFixed_zero (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ a d, omegaHaarCompletion_responseStep p a d U = U) : U = omegaHaarCompletion_zero p :=
  r186AllProjectors_zero p U (r186EqualProjectors_zero p U (r186AllStepFixed_projectors_equal p U h))

end Rootless
end LocalStar
