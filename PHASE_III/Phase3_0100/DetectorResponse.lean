import Phase3_0099.RegionalScalar
import Rootless_Global.G663HaarSignedFrameReflection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "R" => omegaHaarCompletion_residual p
local notation "E" => omegaHaarCompletion_energy p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => R181ResponseAlgebra p
local notation "eval" => r181AlgebraRep p
local notation "ω" => r185VectorState p

def p3cxComplement (a : OmegaHaarAnchorIndex) : A :=
  r181AlgebraClass p (.sum .unit (.scale (-𝟙) (.sector a)))

theorem p3cx_complement_eval (a : OmegaHaarAnchorIndex) (U : H) :
    eval (p3cxComplement p a) U = R a U := by
  change omegaHaarCompletion_add p U (omegaHaarCompletion_scale p (-𝟙) (P a U)) = _
  rw [r177Scale_negOne]
  rfl

def p3cxResponseFirst (d : OmegaHaarAnchorIndex) : A :=
  r181AlgebraMul p (r181AlgebraStar p (p3cxComplement p d)) (p3cxComplement p d)

def p3cxResponseMiddle (a d : OmegaHaarAnchorIndex) : A :=
  let C := r181AlgebraMul p (p3cxComplement p a) (r181AlgebraClass p (.sector d))
  r181AlgebraMul p (r181AlgebraStar p C) C

def p3cxResponseLast (a d : OmegaHaarAnchorIndex) : A :=
  let C := r181AlgebraMul p (r181AlgebraClass p (.sector a)) (r181AlgebraClass p (.sector d))
  r181AlgebraMul p (r181AlgebraStar p C) C

theorem p3cx_response_first (d : OmegaHaarAnchorIndex) (U : H) :
    ω U (p3cxResponseFirst p d) = E (R d U) := by
  unfold p3cxResponseFirst
  rw [r185VectorState_pair,p3cx_complement_eval,omegaHaarCompletion_pair_self]

theorem p3cx_response_middle (a d : OmegaHaarAnchorIndex) (U : H) :
    ω U (p3cxResponseMiddle p a d) = E (R a (P d U)) := by
  unfold p3cxResponseMiddle
  dsimp only
  rw [r185VectorState_pair,r181AlgebraMul_rep,p3cx_complement_eval,omegaHaarCompletion_pair_self]; rfl

theorem p3cx_response_last (a d : OmegaHaarAnchorIndex) (U : H) :
    ω U (p3cxResponseLast p a d) = E (P a (P d U)) := by
  unfold p3cxResponseLast
  dsimp only
  rw [r185VectorState_pair,r181AlgebraMul_rep,omegaHaarCompletion_pair_self]; rfl

theorem p3cx_response_nonneg (a d : OmegaHaarAnchorIndex) (U : H) :
    𝟘 ≤ ω U (p3cxResponseFirst p d) ∧
    𝟘 ≤ ω U (p3cxResponseMiddle p a d) ∧
    𝟘 ≤ ω U (p3cxResponseLast p a d) := by
  rw [p3cx_response_first,p3cx_response_middle,p3cx_response_last]
  exact ⟨omegaHaarCompletion_energy_nonneg p _,omegaHaarCompletion_energy_nonneg p _,omegaHaarCompletion_energy_nonneg p _⟩

theorem p3cx_response_budget (a d : OmegaHaarAnchorIndex) (U : H) :
    ω U (p3cxResponseFirst p d) + (ω U (p3cxResponseMiddle p a d) + ω U (p3cxResponseLast p a d)) = E U := by
  rw [p3cx_response_first,p3cx_response_middle,p3cx_response_last,
    add_comm (E (R a (P d U))) (E (P a (P d U))),
    ← omegaHaarCompletion_reminimize_pythagoras p a (P d U),
    add_comm (E (R d U)) (E (P d U))]
  exact (omegaHaarCompletion_reminimize_pythagoras p d U).symm

theorem p3cx_response_normalized (a d : OmegaHaarAnchorIndex) (U : H) (hU : B U U = 𝟙) :
    ω U (p3cxResponseFirst p d) + (ω U (p3cxResponseMiddle p a d) + ω U (p3cxResponseLast p a d)) = 𝟙 := by
  rw [p3cx_response_budget,← omegaHaarCompletion_pair_self]
  exact hU

theorem p3cx_residual_zero_projected (a : OmegaHaarAnchorIndex) (U : H) : P a (R a U) = omegaHaarCompletion_zero p := by
  change P a (omegaHaarCompletion_difference p U (P a U)) = _
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem p3cx_residual_idem (a : OmegaHaarAnchorIndex) (U : H) : R a (R a U) = R a U := by
  unfold omegaHaarCompletion_residual
  change omegaHaarCompletion_add p (R a U) (omegaHaarCompletion_neg p (P a (R a U))) = R a U
  rw [p3cx_residual_zero_projected]
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3cx_response_complete (a d : OmegaHaarAnchorIndex) :
    r181AlgebraAdd p (p3cxResponseFirst p d) (r181AlgebraAdd p (p3cxResponseMiddle p a d) (p3cxResponseLast p a d)) = r181AlgebraOne p := by
  apply r181AlgebraRep_injective p
  funext U
  rw [r181AlgebraAdd_rep,r181AlgebraAdd_rep,r181AlgebraOne_rep]
  have h1 : eval (p3cxResponseFirst p d) U = R d U := by
    change eval (p3cxComplement p d) (eval (p3cxComplement p d) U) = _
    rw [p3cx_complement_eval,p3cx_complement_eval,p3cx_residual_idem]
  have h2 : eval (p3cxResponseMiddle p a d) U = P d (R a (P d U)) := by
    change P d (eval (p3cxComplement p a) (eval (p3cxComplement p a) (P d U))) = _
    rw [p3cx_complement_eval,p3cx_complement_eval,p3cx_residual_idem]
  have h3 : eval (p3cxResponseLast p a d) U = P d (P a (P d U)) := by
    change P d (P a (P a (P d U))) = _
    rw [omegaHaarCompletion_reminimize_idem]
  rw [h1,h2,h3,← omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_add_comm p (R a (P d U)) (P a (P d U)),omegaHaarCompletion_residual_decompose,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_add_comm p (R d U) (P d U)]
  exact omegaHaarCompletion_residual_decompose p d U

theorem p3cx_response_middle_nested_zero (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE d a) (U : H) :
    ω U (p3cxResponseMiddle p a d) = 𝟘 := by
  rw [p3cx_response_middle]
  have he : R a (P d U) = omegaHaarCompletion_zero p := by
    change omegaHaarCompletion_difference p (P d U) (P a (P d U)) = _
    rw [omegaHaarCompletion_reminimize_nested_up p d a h U]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  rw [he,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cxComplement
#print axioms LocalStar.Rootless.p3cx_complement_eval
#print axioms LocalStar.Rootless.p3cxResponseFirst
#print axioms LocalStar.Rootless.p3cxResponseMiddle
#print axioms LocalStar.Rootless.p3cxResponseLast
#print axioms LocalStar.Rootless.p3cx_response_first
#print axioms LocalStar.Rootless.p3cx_response_middle
#print axioms LocalStar.Rootless.p3cx_response_last
#print axioms LocalStar.Rootless.p3cx_response_nonneg
#print axioms LocalStar.Rootless.p3cx_response_budget
#print axioms LocalStar.Rootless.p3cx_response_normalized

#print axioms LocalStar.Rootless.p3cx_residual_zero_projected
#print axioms LocalStar.Rootless.p3cx_residual_idem
#print axioms LocalStar.Rootless.p3cx_response_complete

#print axioms LocalStar.Rootless.p3cx_response_middle_nested_zero
