import Phase3_0072.OmegaWiredComparison
import Phase3_0065.AdjacentDefect

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

theorem p3bw_empty_move_cut (v : OmegaNode TreeN.zero) (c : TreeN) (t : QStar) :
    omegaCoMovingPotential (omegaStep TreeN.zero v c) [] t = omegaPrimitiveCutPotential v c 𝟘 t := by
  funext x
  unfold omegaCoMovingPotential omegaCoMovingCoefficients omegaFiniteCutSum
  rw [omegaParent_step,omegaIncoming_step]
  change 𝟘 + (omegaPrimitiveCutPotential v c 𝟘 t x + 𝟘) = _
  rw [add_zero,zero_add]

theorem p3bw_empty_move_cone (root : OmegaNode TreeN.zero) :
    omegaCoMovingPotential root [] 𝟙 = omegaRootConeIndicator root := by
  funext x
  unfold omegaCoMovingPotential omegaCoMovingCoefficients omegaFiniteCutSum omegaRootConeIndicator
  change 𝟘 + (omegaPrimitiveCutPotential (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟘 𝟙 x + 𝟘) = _
  rw [add_zero,zero_add]

theorem p3bw_empty_move_normal (p v : OmegaNode TreeN.zero) :
    p3boMarkedNormal p v [] = omegaHaarCompletion_scale p (-𝟙)
      (r163EdgeUnit p (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)) := by
  unfold p3boMarkedNormal r164ShellNormal
  change omegaHaarCompletion_add p (omegaHaarCompletion_scale p (r164MarkedShellSign v (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v))
    (r163EdgeUnit p (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v))) (omegaHaarCompletion_zero p) = _
  rw [omegaHaarCompletion_add_zero]
  unfold r164MarkedShellSign
  rw [ite_eq_left rfl]

theorem p3bw_empty_normal_pair (p v : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p X (p3boMarkedNormal p v []) =
      -r164EdgeCoord p X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) := by
  rw [p3bw_empty_move_normal,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul] <;> rfl

theorem p3bw_unrestricted_normal_annihilator (p : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ v, omegaHaarCompletion_pair p X (p3boMarkedNormal p v []) = 𝟘) :
    X = omegaHaarCompletion_zero p := by
  apply r164EdgeCoord_ext p
  intro e
  rcases e with ⟨v,c⟩
  have he := h (omegaStep TreeN.zero v c)
  rw [p3bw_empty_normal_pair,omegaParent_step,omegaIncoming_step] at he
  have hz := congrArg (fun z : TreeR QStar => -z) he
  rw [neg_neg,neg_zero] at hz
  unfold r164EdgeCoord at hz ⊢
  rw [omegaHaarCompletion_pair_zero_left]
  exact hz

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bw_empty_move_cut
#print axioms LocalStar.Rootless.p3bw_empty_move_cone
#print axioms LocalStar.Rootless.p3bw_empty_move_normal
#print axioms LocalStar.Rootless.p3bw_empty_normal_pair
#print axioms LocalStar.Rootless.p3bw_unrestricted_normal_annihilator
