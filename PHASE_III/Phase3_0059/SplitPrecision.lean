import Phase3_0054.GlobalProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "D" => omegaHaarCompletion_difference o
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => (fun X : H => fun i => E (U i) X)
local notation "B" => p3bdListBudget o b x ρ

def p3biSplitModulus (X : OmegaHaarNamedEnergyCauchy o) (k : TreeN) : TreeN :=
  let j := TreeN.succ k
  let l := TreeN.succ j
  let F := (omegaHaarNamedEnergyLimit_truncation o X).cuts j
  let K := p3bdNameBound o X * (B F).1
  TreeN.maxN (B F).2 (TOField.archBound ((K*(p3bArityCoefficient b (Word.depth (x::ρ))*r249NormSq b (Word.depth (x::ρ)))) * inv (eps (K := QStar) l)))

theorem p3bi_split_square_tail (X : OmegaHaarNamedEnergyCauchy o) :
    p3gSquareTail (c (omegaHaarNamedEnergy_class o X)) (p3biSplitModulus o b x ρ X) := by
  intro k n m hn hm
  let j := TreeN.succ k
  let l := TreeN.succ j
  let F := (omegaHaarNamedEnergyLimit_truncation o X).cuts j
  let A := omegaHaarNamedEnergy_class o X
  let Y := r164EdgeProjection o F A
  let Z := D A Y
  let M := p3bdNameBound o X
  let K := M * (B F).1
  have hF : NodupL F := (omegaHaarNamedEnergyLimit_truncation o X).nodup j
  have hY : r178FiniteSupported o F Y := p3bc_edge_projection_support o F hF A
  have hYbound : E Y Y ≤ TreeR.ofQ M := by
    apply TreeR.le_trans _ (p3bd_name_bound o X)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact p3b_projection_contraction o (r164EdgeProjection o F) (r164EdgeProjection_selfAdjoint o F) (r164EdgeProjection_idem o F hF) A
  have hK : 𝟘 ≤ K := TOField.mul_nonneg (p3bd_name_bound_nonneg o X) (p3bd_list_budget o b x ρ F).1
  have htail := p3bb_weighted_square_modulus o b x ρ (c Y) K hK (B F).2
    (p3bd_finite_budget_bound o b x ρ F hF Y hY M hYbound)
  have hy : p3gSquareSum (c Y) m + -p3gSquareSum (c Y) n ≤ TreeR.ofQ (eps (K := QStar) l) :=
    htail l n m hn hm
  have hZ : E Z Z ≤ TreeR.ofQ (eps (K := QStar) l) := by
    rw [omegaHaarCompletion_pair_self]
    change r73HaarSqDist o A Y ≤ _
    apply TreeR.le_trans (p3bc_named_density o X j)
    exact TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.le_add j j)))
  have hz : p3gSquareSum (c Z) m + -p3gSquareSum (c Z) n ≤ TreeR.ofQ (eps (K := QStar) l) :=
    TreeR.le_trans (p3bd_bessel_tail o b x ρ Z n m) hZ
  have he : c A = (fun i => c Y i+c Z i) := by
    funext i
    change E (U i) A = E (U i) Y + E (U i) (D A Y)
    rw [omegaHaarCompletion_pair_difference_right,add_left_comm,add_neg_cancel,add_zero]
  change p3gSquareSum (c A) m + -p3gSquareSum (c A) n ≤ _
  rw [he]
  apply TreeR.le_trans (p3bd_tail_add_bound (c Y) (c Z) n m hm)
  rw [← omegaRealFourEps_shift k]
  have htwo := omegaRealTwo_nonneg
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left htwo hy) (TreeR.mul_le_mul_of_nonneg_left htwo hz)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3biSplitModulus
#print axioms LocalStar.Rootless.p3bi_split_square_tail
