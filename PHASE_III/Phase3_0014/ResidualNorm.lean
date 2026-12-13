import Phase3_0014.ResidualCouplings
import Phase3_0012.ResidualRank
import Phase3_0003.LimitGeometry
import ConsolidatedR73.HilbertBridges
import TreeAnalysis.OrderedField
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G554HaarCompletionScalarPairing
import ConsolidatedR61.HaarCauchySchwarz
import TreeAnalysis.RealOrderApartness

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "A₊" => omegaHaarCompletion_add o
local notation "O" => r184Outer o

private theorem p3n_rank_split_alg_cert : polyCheck
    (((PE.var TreeN.zero + PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) +
      -(PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ TreeN.zero))))
    (((PE.var TreeN.zero + PE.var (TreeN.succ TreeN.zero)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) +
      PE.var (TreeN.succ TreeN.zero) * PE.var (TreeN.succ (TreeN.succ TreeN.zero))) = true := by decide +kernel

private theorem p3n_rank_split_alg (a b c d : TreeR QStar) : (a+b)*(c+d) + -(a*c) = (a+b)*d+b*c :=
  polyCheck_sound (ρ := lookup [a,b,c,d]) p3n_rank_split_alg_cert

theorem p3n_rank_split (Z A X : H) :
    Δ (O (A₊ Z A) (A₊ Z A) X) (O Z Z X) = A₊ (O A (A₊ Z A) X) (O Z A X) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r184Outer
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_right]
  exact p3n_rank_split_alg _ _ _ _

theorem p3n_orthogonal_outer_sum_energy (A Z V W X : H) (h : E A Z = 𝟘) :
    E (A₊ (O A V X) (O Z W X)) (A₊ (O A V X) (O Z W X)) =
      E (O A V X) (O A V X) + E (O Z W X) (O Z W X) := by
  have h1 : E (O A V X) (O Z W X) = 𝟘 := by
    unfold r184Outer
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,h,mul_zero,mul_zero]
  have h2 : E (O Z W X) (O A V X) = 𝟘 := (omegaHaarCompletion_pair_comm o _ _).trans h1
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h1,h2,add_zero,zero_add]

theorem p3n_rank_orthogonal_error (Z A X : H) (h : E A Z = 𝟘) :
    E (Δ (O (A₊ Z A) (A₊ Z A) X) (O Z Z X)) (Δ (O (A₊ Z A) (A₊ Z A) X) (O Z Z X)) ≤
      (E A A * E (A₊ Z A) (A₊ Z A)) * E X X + (E Z Z * E A A) * E X X := by
  rw [p3n_rank_split,p3n_orthogonal_outer_sum_energy o A Z _ _ X h]
  exact TreeR.add_le_add (p3n_outer_bound o A (A₊ Z A) X) (p3n_outer_bound o Z A X)

theorem p3n_orthogonal_sum_energy (Z A : H) (h : E A Z = 𝟘) : E (A₊ Z A) (A₊ Z A) = E Z Z + E A A := by
  have hz : E Z A = 𝟘 := (omegaHaarCompletion_pair_comm o Z A).trans h
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h,hz,zero_add,add_zero]

theorem p3n_rank_improved_bound (Z A X : H) (h : E A Z = 𝟘) :
    E (Δ (O (A₊ Z A) (A₊ Z A) X) (O Z Z X)) (Δ (O (A₊ Z A) (A₊ Z A) X) (O Z Z X)) ≤
      (E A A * (E Z Z + E A A + E Z Z)) * E X X := by
  have hb := p3n_rank_orthogonal_error o Z A X h
  rw [p3n_orthogonal_sum_energy o Z A h,mul_comm (E Z Z) (E A A),← right_distrib,← left_distrib] at hb
  exact hb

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

theorem p3n_residual_sum (n : TreeN) : omegaHaarCompletion_add o Z (A n) = Δ U (Y n) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
  exact CRing.sub_add_sub _ _ _

theorem p3n_actual_residual_rank_error (n : TreeN) (X : H) :
    r73HaarSqDist o (r181ResponseEval o (p3lResidualRankExpr o b x ρ n) X) (r184Outer o Z Z X) ≤
      (β n * (E Z Z + β n + E Z Z)) * E X X := by
  have ho : E (A n) Z = 𝟘 := (omegaHaarCompletion_pair_comm o _ _).trans (p3l_residual_tail_orthogonal o b x ρ n)
  have he : E (A n) (A n) = β n := by
    rw [omegaHaarCompletion_pair_self]
    exact p3c_arity_limit_exact_tail o b (x::ρ) n
  have h := p3n_rank_improved_bound o Z (A n) X ho
  rw [p3n_residual_sum o b x ρ n,he] at h
  unfold r73HaarSqDist
  rw [p3l_eval_residual_rank,← omegaHaarCompletion_pair_self]
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3n_rank_split
#print axioms LocalStar.Rootless.p3n_orthogonal_outer_sum_energy
#print axioms LocalStar.Rootless.p3n_rank_orthogonal_error
#print axioms LocalStar.Rootless.p3n_orthogonal_sum_energy
#print axioms LocalStar.Rootless.p3n_rank_improved_bound
#print axioms LocalStar.Rootless.p3n_residual_sum
#print axioms LocalStar.Rootless.p3n_actual_residual_rank_error
