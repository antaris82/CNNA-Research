import Phase3_0009.PairMasks
import Phase3_0009.ProjectionLimits
import Phase3_0011.MatrixUnits
import Phase3_0011.GlobalMatrixUnits
import Phase3_0008.PairSpaceLaws
import Phase3_0009.PairDynamics
import Phase3_0008.PairSpace
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "M" => p3kPairMatrixUnit o b x ρ

theorem p3l_matrix_commutant_scalar (T : V → V)
    (hs : ∀ r A, T (Aₛ r A) = Aₛ r (T A))
    (hc : ∀ j i A, T (M j i A) = M j i (T A)) :
    ∃ a : TreeR QStar, ∀ A, T A = Aₛ a A := by
  let a := c (T (u TreeN.zero)) TreeN.zero
  refine ⟨a,fun A => ?_⟩
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T A) i = c (Aₛ a A) i
  have h := hc TreeN.zero i A
  unfold p3kPairMatrixUnit at h
  rw [hs] at h
  have hh := congrArg (fun B => c B TreeN.zero) h
  rw [p3i_coeff_scale,p3i_coeff_scale,p3k_unit_coefficient_self,mul_one] at hh
  change c A i * a = c (T A) i at hh
  rw [p3i_coeff_scale,mul_comm a (c A i)]
  exact hh.symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3l_matrix_commutant_scalar
