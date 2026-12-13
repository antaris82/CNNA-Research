import Phase3_0014.ResidualNorm
import Phase3_0004.ChainGeometry
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Phase3_0014.ResidualCouplings
import Phase3_0012.ResidualRank
import Phase3_0003.LimitGeometry
import Rootless_Global.G550HaarCompletionBilinearEnergy

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "A₊" => omegaHaarCompletion_add o
local notation "O" => r184Outer o

theorem p3o_rank_error_exact (Z A X : H) (h : E A Z = 𝟘) :
    E (Δ (O (A₊ Z A) (A₊ Z A) X) (O Z Z X)) (Δ (O (A₊ Z A) (A₊ Z A) X) (O Z Z X)) =
      (E (A₊ Z A) X * E (A₊ Z A) X) * E A A + (E A X * E A X) * E Z Z := by
  rw [p3n_rank_split,p3n_orthogonal_outer_sum_energy o A Z _ _ X h,p3n_outer_energy,p3n_outer_energy]

end
section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "U" => r249Eta o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "Z" => Δ U L
local notation "A" => (fun n => Δ L (Y n))
local notation "β" => (fun n => TreeR.ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+n)))

theorem p3o_actual_rank_error_exact (n : TreeN) (X : H) :
    r73HaarSqDist o (r181ResponseEval o (p3lResidualRankExpr o b x ρ n) X) (r184Outer o Z Z X) =
      (E (Δ U (Y n)) X * E (Δ U (Y n)) X) * β n + (E (A n) X * E (A n) X) * E Z Z := by
  have ho : E (A n) Z = 𝟘 := (omegaHaarCompletion_pair_comm o _ _).trans (p3l_residual_tail_orthogonal o b x ρ n)
  have he : E (A n) (A n) = β n := by
    rw [omegaHaarCompletion_pair_self]
    exact p3c_arity_limit_exact_tail o b (x::ρ) n
  have h := p3o_rank_error_exact o Z (A n) X ho
  rw [p3n_residual_sum o b x ρ n,he] at h
  unfold r73HaarSqDist
  rw [p3l_eval_residual_rank,← omegaHaarCompletion_pair_self]
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3o_rank_error_exact
#print axioms LocalStar.Rootless.p3o_actual_rank_error_exact
