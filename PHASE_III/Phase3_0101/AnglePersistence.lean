import Phase3_0101.MonitoredResponse
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "S" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "T" => omegaHaarCompletion_responseStep p

theorem p3cy_angle_step_projected (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) (U : H)
    (h : OmegaHaarAngleMode p a d l U) : P a (T a d U) = S (omegaRealTwo*l + -𝟙) U := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reminimize_reflection]
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    omegaHaarAngleMode_product p a d l U h,h.1,omegaHaarCompletion_scale_mul]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul,one_mul]

theorem p3cy_angle_step_energy_split (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) (U : H)
    (h : OmegaHaarAngleMode p a d l U) :
    ((omegaRealTwo*l + -𝟙)*(omegaRealTwo*l + -𝟙))*E U + E (omegaHaarCompletion_residual p a (T a d U)) = E U := by
  have he := omegaHaarCompletion_reminimize_pythagoras p a (T a d U)
  rw [omegaHaarCompletion_responseStep_energy,p3cy_angle_step_projected p a d l U h,omegaHaarCompletion_energy_scale] at he
  exact he.symm

theorem p3cy_angle_mode_scale (a d : OmegaHaarAnchorIndex) (l r : TreeR QStar) (U : H)
    (h : OmegaHaarAngleMode p a d l U) : OmegaHaarAngleMode p a d l (S r U) := by
  constructor
  · rw [omegaHaarCompletion_reminimize_scale,h.1]
  · rw [r227_angle_scale,h.2,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm r l]

theorem p3cy_monitored_single_angle (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) (U : H)
    (h : OmegaHaarAngleMode p a d l U) : p3cyMonitoredState p a U [(a,d)] = S (omegaRealTwo*l + -𝟙) U := by
  change P a (r181ResponseEval p (r186ReflectionExpr a) (r181ResponseEval p (r186ReflectionExpr d) U)) = _
  rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval]
  exact p3cy_angle_step_projected p a d l U h

end

theorem p3cy_adjacent_angle_mode (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b)) :
    OmegaHaarAngleMode o (r249Base o b) (r249Deep o b (TreeN.succ b) [c])
      (TreeR.ofQ (r249Lambda b (TreeN.succ b) (Word.depth [c]))) (r249Eta o b [c]) :=
  r249_eta_angleMode o b (TreeN.succ b) (TreeN.le_of_lt (TreeN.lt_succ_self b)) [c]

theorem p3cy_adjacent_angle_strict (b : TreeN) (c : Child (r248Arity b)) :
    (𝟘 : QStar) < r249Lambda b (TreeN.succ b) (Word.depth [c]) ∧ r249Lambda b (TreeN.succ b) (Word.depth [c]) < 𝟙 :=
  ⟨r249C_lambda_pos b (TreeN.succ b) (TreeN.lt_succ_self b) c [],
    r249C_lambda_lt_one b (TreeN.succ b) (TreeN.le_of_lt (TreeN.lt_succ_self b)) (Word.depth [c])⟩

theorem p3cy_adjacent_angle_unit (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b)) :
    omegaHaarCompletion_energy o (r249Eta o b [c]) = 𝟙 := by
  rw [← omegaHaarCompletion_pair_self,r249_eta_norm]
  change TreeR.ofQ ((inv (r249P b)*inv (r249P b))*𝟘+𝟙) = 𝟙
  rw [mul_zero,zero_add,TreeR.ofQ_one]

theorem p3cy_adjacent_lambda_exact (b : TreeN) :
    r249Lambda b (TreeN.succ b) TreeN.one =
      (inv (r249P b)*inv (r249P b))*(natCast (TreeN.succ b)*inv (r249P b)) := by
  change ((inv (r249P b)*inv (r249P b))*𝟘+𝟙)*r248CEnergy b (TreeN.succ b) = _
  rw [mul_zero,zero_add,one_mul]
  unfold r248CEnergy
  have h : (natCast (r248Arity (TreeN.succ b)) : QStar) + -natCast (r248Arity b) = 𝟙 := by
    change (𝟙+natCast (r248Arity b)) + -natCast (r248Arity b) = 𝟙
    rw [add_assoc,add_neg_cancel,add_zero]
  rw [h,one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cy_angle_step_projected
#print axioms LocalStar.Rootless.p3cy_angle_step_energy_split
#print axioms LocalStar.Rootless.p3cy_angle_mode_scale
#print axioms LocalStar.Rootless.p3cy_monitored_single_angle
#print axioms LocalStar.Rootless.p3cy_adjacent_angle_mode
#print axioms LocalStar.Rootless.p3cy_adjacent_angle_strict

#print axioms LocalStar.Rootless.p3cy_adjacent_angle_unit
#print axioms LocalStar.Rootless.p3cy_adjacent_lambda_exact
