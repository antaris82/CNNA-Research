import Phase3_0104.MixedWitness
import Phase3_0103.MonitoredEffects

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => omegaHaarCompletion_reflection p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "R" => omegaHaarCompletion_residual p
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "T" => (fun L U => r181ResponseEval p (r186HistoryExpr L) U)

def p3dbFive (a d : OmegaHaarAnchorIndex) (U : H) : H :=
  F d (F a (F d (F a (F d U))))

theorem p3db_five_involution (a d : OmegaHaarAnchorIndex) (U : H) :
    p3dbFive p a d (p3dbFive p a d U) = U := by
  unfold p3dbFive
  rw [omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution,
    omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution,
    omegaHaarCompletion_reflection_involution]

theorem p3db_five_pair (a d : OmegaHaarAnchorIndex) (U V : H) :
    B (p3dbFive p a d U) (p3dbFive p a d V) = B U V := by
  unfold p3dbFive
  rw [omegaHaarCompletion_reflection_pair,omegaHaarCompletion_reflection_pair,
    omegaHaarCompletion_reflection_pair,omegaHaarCompletion_reflection_pair,
    omegaHaarCompletion_reflection_pair]

theorem p3db_two_history_return (a : OmegaHaarAnchorIndex)
    (L M : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) (U : H) :
    P a (T M (T L U)) = A (P a (T M (P a (T L U)))) (P a (T M (R a (T L U)))) := by
  dsimp only
  rw [← omegaHaarCompletion_reminimize_add, ← r181ResponseEval_add,
    omegaHaarCompletion_residual_decompose]

theorem p3db_five_binary_return (U : H)
    (h : P (r249Base p TreeN.zero) U = U) :
    P (r249Base p TreeN.zero)
      (p3dbFive p (r249Base p TreeN.zero)
        (r249Deep p TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
          [p3daBinaryChild,p3daBinaryChild]) U) =
      p3dbFive p (r249Base p TreeN.zero)
        (r249Deep p TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
          [p3daBinaryChild,p3daBinaryChild]) U := by
  have he := cnnaMixedBinarySixFiveNoPadding p U h
  dsimp only at he
  change p3dbFive p _ _ U = _ at he
  rw [he]
  have hc := cnnaMixedBinarySixCommutesBase p U

  rw [h] at hc
  exact hc

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dbFive
#print axioms LocalStar.Rootless.p3db_five_involution
#print axioms LocalStar.Rootless.p3db_five_pair
#print axioms LocalStar.Rootless.p3db_two_history_return
#print axioms LocalStar.Rootless.p3db_five_binary_return
