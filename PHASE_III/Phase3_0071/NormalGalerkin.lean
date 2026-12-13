import Phase3_0065.AdjacentDefect
import Phase3_0002.Independence
import Phase3_0001.Reduction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero) {ι : Type}
local notation "V" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "df" => omegaHaarCompletion_difference p
local notation "S" => p3bFiniteLinearSum p

def p3buNormalEquation (F : List ι) (N : ι → V) (a : ι → TreeR QStar) (X : V) : Prop :=
    ∀ i, InL i F → SComplex.sumRL F (fun j => a j * E (N i) (N j)) = E (N i) X

theorem p3bu_normal_residual (F : List ι) (N : ι → V) (a : ι → TreeR QStar) (X : V)
    (h : p3buNormalEquation p F N a X) (i : ι) (hi : InL i F) : E (N i) (df X (S F N a)) = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_right,p3b_finite_linear_sum_pair,h i hi,add_neg_cancel]

theorem p3bu_normal_residual_span (F : List ι) (N : ι → V) (a t : ι → TreeR QStar) (X : V)
    (h : p3buNormalEquation p F N a X) : E (df X (S F N a)) (S F N t) = 𝟘 := by
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro i hi
  rw [omegaHaarCompletion_pair_comm p (df X (S F N a)) (N i),p3bu_normal_residual p F N a X h i hi,mul_zero]

theorem p3bu_normal_solution_unique (F : List ι) (N : ι → V) (a t : ι → TreeR QStar) (X : V)
    (ha : p3buNormalEquation p F N a X) (ht : p3buNormalEquation p F N t X) : S F N a = S F N t := by
  let D := df (S F N a) (S F N t)
  have hz : ∀ i, InL i F → E D (N i) = 𝟘 := by
    intro i hi
    rw [omegaHaarCompletion_pair_comm p D (N i)]
    change E (N i) (df (S F N a) (S F N t)) = 𝟘
    rw [omegaHaarCompletion_pair_difference_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,ha i hi,ht i hi,add_neg_cancel]
  have hspan (c : ι → TreeR QStar) : E D (S F N c) = 𝟘 := by
    rw [p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_eq_zero
    intro i hi
    rw [hz i hi,mul_zero]
  have he : E D D = 𝟘 := by
    change E D (df (S F N a) (S F N t)) = 𝟘
    rw [omegaHaarCompletion_pair_difference_right,hspan a,hspan t,neg_zero,add_zero]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mp ((omegaHaarCompletion_pair_definite p D).mp he)

theorem p3bu_normal_source_energy (F : List ι) (N : ι → V) (a : ι → TreeR QStar) (X Y : V)
    (ha : p3buNormalEquation p F N a X) (hy : ∀ i, InL i F → E (N i) Y = E (N i) X) :
    E Y Y = E (S F N a) (S F N a) + E (df Y (S F N a)) (df Y (S F N a)) := by
  let U := S F N a
  have hY : p3buNormalEquation p F N a Y := fun i hi => (ha i hi).trans (hy i hi).symm
  have h0 : E (df Y U) U = 𝟘 := p3bu_normal_residual_span p F N a a Y hY
  have h1 : E Y U = E U U := by
    rw [omegaHaarCompletion_pair_difference_left] at h0
    exact CRing.eq_of_add_neg_eq_zero h0
  have h2 : E U Y = E U U := (omegaHaarCompletion_pair_comm p U Y).trans h1
  change E Y Y = E U U + E (df Y U) (df Y U)
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p Y Y U,
    omegaHaarCompletion_pair_difference_right p U Y U,h1,h2,add_neg_cancel,neg_zero,add_zero,
    add_comm (E U U) (E Y Y + -E U U)]
  exact (LocalStar.sub_add_cancel' (E Y Y) (E U U)).symm

theorem p3bu_normal_source_minimum (F : List ι) (N : ι → V) (a : ι → TreeR QStar) (X Y : V)
    (ha : p3buNormalEquation p F N a X) (hy : ∀ i, InL i F → E (N i) Y = E (N i) X) : E (S F N a) (S F N a) ≤ E Y Y := by
  rw [p3bu_normal_source_energy p F N a X Y ha hy]
  have h := TreeR.add_le_add_left (E (S F N a) (S F N a)) (omegaHaarCompletion_pair_nonneg p (df Y (S F N a)))
  rw [add_zero] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3buNormalEquation
#print axioms LocalStar.Rootless.p3bu_normal_residual
#print axioms LocalStar.Rootless.p3bu_normal_residual_span
#print axioms LocalStar.Rootless.p3bu_normal_solution_unique
#print axioms LocalStar.Rootless.p3bu_normal_source_energy
#print axioms LocalStar.Rootless.p3bu_normal_source_minimum
