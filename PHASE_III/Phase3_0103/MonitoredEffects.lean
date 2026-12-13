import Phase3_0101.MonitoredResponse
import Rootless_Global.G670HaarCompressionDefect

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "A" => R181ResponseAlgebra p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "R" => omegaHaarCompletion_residual p
local notation "ev" => r181AlgebraRep p
local notation "mulA" => r181AlgebraMul p
local notation "addA" => r181AlgebraAdd p
local notation "oneA" => r181AlgebraOne p
local notation "zeroA" => r181AlgebraZero p
local notation "ω" => r185VectorState p

def p3daGram (C : A) : A := mulA (r181AlgebraStar p C) C

def p3daKeep (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) : A :=
  mulA (r181AlgebraClass p (.sector a)) (r181AlgebraClass p (r186HistoryExpr L))

def p3daExit (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) : A :=
  mulA (p3cxComplement p a) (r181AlgebraClass p (r186HistoryExpr L))

theorem p3da_keep_eval (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U : H) :
    ev (p3daKeep p a L) U = P a (r181ResponseEval p (r186HistoryExpr L) U) := by
  unfold p3daKeep
  rw [r181AlgebraMul_rep] <;> rfl

theorem p3da_exit_eval (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U : H) :
    ev (p3daExit p a L) U = R a (r181ResponseEval p (r186HistoryExpr L) U) := by
  unfold p3daExit
  rw [r181AlgebraMul_rep,p3cx_complement_eval] <;> rfl

theorem p3da_gram_pair (C : A) (U V : H) : B U (ev (p3daGram p C) V) = B (ev C U) (ev C V) := by
  unfold p3daGram
  rw [r181AlgebraMul_rep,← r181AlgebraStar_adjoint]

theorem p3da_gram_read (C : A) (U : H) : ω U (p3daGram p C) = E (ev C U) := by
  unfold p3daGram
  rw [r185VectorState_pair,omegaHaarCompletion_pair_self]

theorem p3da_gram_one : p3daGram p oneA = oneA := by
  apply r181AlgebraRep_injective p
  funext U
  rfl

theorem p3da_gram_partition (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (C : A) :
    addA (p3daGram p (mulA (p3daKeep p a L) C)) (p3daGram p (mulA (p3daExit p a L) C)) = p3daGram p C := by
  apply r181AlgebraRep_injective p
  funext U
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [r181AlgebraAdd_rep,omegaHaarCompletion_pair_add_right,p3da_gram_pair,p3da_gram_pair,p3da_gram_pair]
  simp only [r181AlgebraMul_rep,p3da_keep_eval,p3da_exit_eval]
  let X := r181ResponseEval p (r186HistoryExpr L) (ev C V)
  let Y := r181ResponseEval p (r186HistoryExpr L) (ev C U)
  change B (P a X) (P a Y) + B (R a X) (R a Y) = B (ev C V) (ev C U)
  exact (r179Projection_split_pair p (P a) (omegaHaarCompletion_reminimize_selfAdjoint p a)
    (omegaHaarCompletion_reminimize_idem p a) X Y).symm.trans (r186History_pair p L (ev C V) (ev C U))

theorem p3da_effect_complete (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    addA (p3daGram p (p3daKeep p a L)) (p3daGram p (p3daExit p a L)) = oneA := by
  have h := p3da_gram_partition p a L oneA
  rw [r181AlgebraMul_one,r181AlgebraMul_one,p3da_gram_one] at h
  exact h

def p3daMonitoredOp (a : OmegaHaarAnchorIndex) : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex) → A
  | [] => oneA
  | x::L => mulA (p3daKeep p a [x]) (p3daMonitoredOp a L)

def p3daLossEffect (a : OmegaHaarAnchorIndex) : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex) → A
  | [] => zeroA
  | x::L => addA (p3daGram p (mulA (p3daExit p a [x]) (p3daMonitoredOp p a L))) (p3daLossEffect a L)

theorem p3da_monitor_complete (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    addA (p3daGram p (p3daMonitoredOp p a L)) (p3daLossEffect p a L) = oneA := by
  induction L with
  | nil =>
    change addA (p3daGram p oneA) zeroA = oneA
    rw [p3da_gram_one,r181AlgebraAdd_zero]
  | cons x L ih =>
    change addA (p3daGram p (mulA (p3daKeep p a [x]) (p3daMonitoredOp p a L)))
      (addA (p3daGram p (mulA (p3daExit p a [x]) (p3daMonitoredOp p a L))) (p3daLossEffect p a L)) = oneA
    rw [← r181AlgebraAdd_assoc,p3da_gram_partition]
    exact ih

theorem p3da_monitor_state_read (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    ev (p3daMonitoredOp p a L) U = p3cyMonitoredState p a U L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change ev (mulA (p3daKeep p a [x]) (p3daMonitoredOp p a L)) U = _
    rw [r181AlgebraMul_rep,p3da_keep_eval,ih] <;> rfl

theorem p3da_monitor_loss_read (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    ω U (p3daLossEffect p a L) = p3cyMonitoredLoss p a U L := by
  induction L with
  | nil =>
    change B U (ev zeroA U) = 𝟘
    rw [r181AlgebraZero_rep]; exact omegaHaarCompletion_pair_zero_right p U
  | cons x L ih =>
    change ω U (addA (p3daGram p (mulA (p3daExit p a [x]) (p3daMonitoredOp p a L))) (p3daLossEffect p a L)) = _
    rw [r185VectorState_add,p3da_gram_read,r181AlgebraMul_rep,p3da_exit_eval,p3da_monitor_state_read,ih] <;> rfl

theorem p3da_monitor_loss_nonneg (a : OmegaHaarAnchorIndex) (U : H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) :
    𝟘 ≤ ω U (p3daLossEffect p a L) := by
  rw [p3da_monitor_loss_read]
  exact p3cy_monitored_loss_nonneg p a U L

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3daGram
#print axioms LocalStar.Rootless.p3daKeep
#print axioms LocalStar.Rootless.p3daExit
#print axioms LocalStar.Rootless.p3da_keep_eval
#print axioms LocalStar.Rootless.p3da_exit_eval
#print axioms LocalStar.Rootless.p3da_gram_pair
#print axioms LocalStar.Rootless.p3da_gram_read
#print axioms LocalStar.Rootless.p3da_gram_one
#print axioms LocalStar.Rootless.p3da_gram_partition
#print axioms LocalStar.Rootless.p3da_effect_complete
#print axioms LocalStar.Rootless.p3daMonitoredOp
#print axioms LocalStar.Rootless.p3daLossEffect
#print axioms LocalStar.Rootless.p3da_monitor_complete
#print axioms LocalStar.Rootless.p3da_monitor_state_read
#print axioms LocalStar.Rootless.p3da_monitor_loss_read
#print axioms LocalStar.Rootless.p3da_monitor_loss_nonneg
