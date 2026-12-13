import Phase3_0054.ComputedEdgeBudget
import Phase3_0002.Approximation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "B" => p3bdListBudget o b x ρ

theorem p3bd_finite_budget_bound (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (X : H) (hX : r178FiniteSupported o F X) (M : QStar) (hM : E X X ≤ TreeR.ofQ M) :
    ∀ n, TreeN.PathLE (B F).2 n → E (U n) X*E (U n) X ≤ TreeR.ofQ (M*(B F).1)*d n := by
  intro n hn
  let f := r164EdgeCoord o X
  let g := r164EdgeCoord o (U n)
  let S := SComplex.sumRL F (fun e => f e*f e)
  have hs : 𝟘 ≤ S := SComplex.sumRL_nonneg F (fun e _ => omegaReal_square_nonneg (f e))
  have hfix := (r164EdgeProjection_fixed_iff o F hF X).mpr hX
  have hS : E X X = S := by
    have h := r164EdgeSum_pair_right o F f X
    change E X (r164EdgeProjection o F X) = S at h
    rw [hfix] at h
    exact h
  have he : E (U n) X = SComplex.sumRL F (fun e => f e*g e) := by
    have h := r164EdgeSum_pair_right o F f (U n)
    change E (U n) (r164EdgeProjection o F X) = _ at h
    rw [hfix] at h
    exact h
  have hK := p3bd_list_budget o b x ρ F
  rw [he]
  apply TreeR.le_trans (r61C_sumRL_cauchySchwarz f g F)
  change S*SComplex.sumRL F (fun e => g e*g e) ≤ _
  apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hs (hK.2 n hn))
  have hz : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (B F).1*d n := by
    change (𝟘 : TreeR QStar) ≤ TreeR.ofQ (B F).1*TreeR.ofQ (p3fIncrementQ b (x::ρ) n)
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (TOField.mul_nonneg hK.1 (TOField.le_of_lt (p3f_incrementQ_pos b x ρ n)))
  have hSM : S ≤ TreeR.ofQ M := by rw [← hS]; exact hM
  have h := TreeR.mul_le_mul_of_nonneg_left hz hSM
  rw [mul_comm (TreeR.ofQ (B F).1*d n) S,mul_comm (TreeR.ofQ (B F).1*d n) (TreeR.ofQ M),← mul_assoc (TreeR.ofQ M) (TreeR.ofQ (B F).1) (d n),← TreeR.ofQ_mul] at h
  exact h

end

def p3bdNameBound (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCauchy o) : QStar :=
  natCast (twoPow (bnd (p3gEnergyName o X)) + TreeN.one)

theorem p3bd_name_bound_nonneg (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCauchy o) :
    𝟘 ≤ p3bdNameBound o X := TOField.natCast_nonneg _

theorem p3bd_name_bound (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCauchy o) :
    omegaHaarCompletion_pair o (omegaHaarNamedEnergy_class o X) (omegaHaarNamedEnergy_class o X) ≤ TreeR.ofQ (p3bdNameBound o X) := by
  let c := p3gEnergyName o X
  have h : TreeR.mkR c < TreeR.ofQ (p3bdNameBound o X) := by
    apply TreeR.rpos_mk (c := addSeq (constSeq (natCast (twoPow (bnd c) + TreeN.one))) (negSeq c))
    refine ⟨TreeN.zero,c.mod TreeN.zero,fun n hn => ?_⟩
    show eps TreeN.zero ≤ natCast (twoPow (bnd c) + TreeN.one) + -c.seq n
    rw [eps_zero,natCast_add,natCast_one]
    apply le_sub_iff_add_le
    rw [add_comm]
    exact TOField.add_le_add_right _ (TOField.le_trans (le_abs_self _) (abs_le_bnd c hn))
  change TreeR.mkR (p3gEnergyName o X) < _ at h
  rw [p3g_energy_name_class] at h
  rw [omegaHaarCompletion_pair_self]
  exact TreeR.le_of_lt h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bd_finite_budget_bound
#print axioms LocalStar.Rootless.p3bdNameBound
#print axioms LocalStar.Rootless.p3bd_name_bound_nonneg
#print axioms LocalStar.Rootless.p3bd_name_bound
