import Phase3_0120.ParallelLayers
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "B" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "N" => omegaHaarCompletion_neg o
local notation "A" => omegaHaarCompletion_add o
local notation "c" => p3daBinaryChild
local notation "j" => cnnaBinaryOne
local notation "e" => r249Eta o TreeN.zero [c]
local notation "f" => r249Eta o TreeN.zero [j]
local notation "p" => r249Base o TreeN.zero
local notation "d" => TreeN.succ TreeN.one
local notation "q₀" => r249Deep o TreeN.zero d [c]
local notation "q₁" => r249Deep o TreeN.zero d [j]
local notation "sixth" => (inv (((𝟙+𝟙)+𝟙)*(𝟙+𝟙)) : QStar)

theorem p3dr_binary_eta_opposite : e = N f := by
  have hu : B e e = 𝟙 := by rw [p3cw_eta_root,r249_eval_unit]
  have hv : B f f = 𝟙 := by rw [p3cw_eta_root,r249_eval_unit]
  have hne : cnnaBinaryOne ≠ p3daBinaryChild := by
    intro h
    cases congrArg Child.idx h
  have hpair : B e f = -(𝟙 : TreeR QStar) := by
    rw [p3cw_eta_root_pair,r249_amp_other TreeN.zero c j hne]
    have he : inv (r249M TreeN.zero) = (𝟙 : QStar) := by exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [he,TreeR.ofQ_neg,TreeR.ofQ_one]
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply (omegaHaarCompletion_pair_definite o _).mp
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right]
  have h₀ : B e (N f) = 𝟙 := by
    rw [omegaHaarCompletion_pair_neg_right,hpair,neg_neg]
  have h₁ : B (N f) e = 𝟙 := by
    rw [omegaHaarCompletion_pair_comm o (N f) e,h₀]
  have h₂ : B (N f) (N f) = 𝟙 := by
    rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,hv,neg_neg]
  rw [hu,h₀,h₁,h₂]
  simp only [add_neg_cancel,neg_zero,add_zero]

theorem p3dr_binary_quaternary_one_step : r249Lambda TreeN.zero d TreeN.one = sixth := by exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem p3dr_binary_quaternary_disjoint : R251EdgeDisjoint q₀ q₁ := by
  have hne : p3daBinaryChild ≠ cnnaBinaryOne := by
    intro h
    cases congrArg Child.idx h
  intro edge
  cases r251_reach_or_not (q₀).root edge.1 (r248Arity (q₀).b) with
  | inr h => exact Or.inl (fun n hn => h (r251_edge_source_reach q₀ edge n hn))
  | inl h =>
    right
    intro n hn
    obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
    obtain ⟨v,hv⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp (r251_edge_source_reach q₁ edge n hn)
    exact r249C_sibling_disjoint o TreeN.zero c j [] hne edge.1
      ⟨ArityEmbedding.wordOmega u,hu⟩ ⟨ArityEmbedding.wordOmega v,hv⟩

theorem p3dr_binary_quaternary_aggregate :
    P p (A (P q₀ e) (P q₁ e)) = S (TreeR.ofQ (inv ((𝟙+𝟙)+𝟙) : QStar)) e := by
  have ha := omegaHaarAngleMode_product o p q₀ _ e (r249_eta_angleMode o TreeN.zero d (TreeN.zero_le _) [c])
  have hb := omegaHaarAngleMode_product o p q₁ _ f (r249_eta_angleMode o TreeN.zero d (TreeN.zero_le _) [j])
  change P p (P q₀ e) = S (TreeR.ofQ (r249Lambda TreeN.zero d TreeN.one)) e at ha
  change P p (P q₁ f) = S (TreeR.ofQ (r249Lambda TreeN.zero d TreeN.one)) f at hb
  rw [p3dr_binary_quaternary_one_step] at ha hb
  have he : e = S (-(𝟙 : TreeR QStar)) f :=
    (p3dr_binary_eta_opposite o).trans (r184Scale_minusOne o f).symm
  have hc : P p (P q₁ e) = S (TreeR.ofQ sixth) e := by
    rw [he,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,hb,
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm (-(𝟙 : TreeR QStar)) (TreeR.ofQ sixth)]
  have hh := p3dr_aggregate_compression o p q₀ q₁ e _ _ ha hc
  rw [← TreeR.ofQ_add] at hh
  have hs : sixth+sixth = (inv ((𝟙+𝟙)+𝟙) : QStar) := by exact of_decide_eq_true (inst := decEqK _ _) rfl
  rw [hs] at hh
  exact hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dr_binary_eta_opposite
#print axioms LocalStar.Rootless.p3dr_binary_quaternary_one_step
#print axioms LocalStar.Rootless.p3dr_binary_quaternary_disjoint
#print axioms LocalStar.Rootless.p3dr_binary_quaternary_aggregate
