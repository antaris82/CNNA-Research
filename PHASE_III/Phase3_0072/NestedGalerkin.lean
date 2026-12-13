import Phase3_0071.NormalGalerkin

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero) {ι : Type}
local notation "V" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "df" => omegaHaarCompletion_difference p
local notation "S" => p3bFiniteLinearSum p

theorem p3bv_nested_normal_source (F G : List ι) (N : ι → V) (a : ι → TreeR QStar) (X : V)
    (hsub : ∀ i, InL i F → InL i G) (ha : p3buNormalEquation p G N a X) :
    ∀ i, InL i F → E (N i) (S G N a) = E (N i) X := by
  intro i hi
  rw [p3b_finite_linear_sum_pair,ha i (hsub i hi)]

theorem p3bv_nested_normal_pythagoras (F G : List ι) (N : ι → V) (a t : ι → TreeR QStar) (X : V)
    (hsub : ∀ i, InL i F → InL i G) (ha : p3buNormalEquation p F N a X)
    (ht : p3buNormalEquation p G N t X) :
    E (S G N t) (S G N t) = E (S F N a) (S F N a) + E (df (S G N t) (S F N a)) (df (S G N t) (S F N a)) :=
  p3bu_normal_source_energy p F N a X (S G N t) ha (p3bv_nested_normal_source p F G N t X hsub ht)

theorem p3bv_nested_normal_monotone (F G : List ι) (N : ι → V) (a t : ι → TreeR QStar) (X : V)
    (hsub : ∀ i, InL i F → InL i G) (ha : p3buNormalEquation p F N a X)
    (ht : p3buNormalEquation p G N t X) : E (S F N a) (S F N a) ≤ E (S G N t) (S G N t) :=
  p3bu_normal_source_minimum p F N a X (S G N t) ha (p3bv_nested_normal_source p F G N t X hsub ht)

theorem p3bv_nested_normal_residual (F G : List ι) (N : ι → V) (a t : ι → TreeR QStar) (X : V)
    (hsub : ∀ i, InL i F → InL i G) (ha : p3buNormalEquation p F N a X)
    (ht : p3buNormalEquation p G N t X) :
    E (df (S G N t) (S F N a)) (S F N a) = 𝟘 := by
  have hF : p3buNormalEquation p F N a (S G N t) := fun i hi =>
    (ha i hi).trans (p3bv_nested_normal_source p F G N t X hsub ht i hi).symm
  exact p3bu_normal_residual_span p F N a a (S G N t) hF

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bv_nested_normal_source
#print axioms LocalStar.Rootless.p3bv_nested_normal_pythagoras
#print axioms LocalStar.Rootless.p3bv_nested_normal_monotone
#print axioms LocalStar.Rootless.p3bv_nested_normal_residual
