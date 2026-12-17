import Bridge.SectorHeat.BoundaryHeatOperator
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/3a4d73c2faf94b8d9d710aae2346cd22/BoundaryHeatWitness.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.BoundaryHeatWitness.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

namespace CNNAComparison

noncomputable section

def binaryBoundaryCoefficient (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem binary_boundary_rate_times_coefficient (n : ℕ) :
    boundaryRate 2 n * binaryBoundaryCoefficient n = 1 := by
    unfold boundaryRate binaryBoundaryCoefficient
    calc
      (2-1 : ℝ)*2^n*(1/2)^n = ((2 : ℝ)*(1/2))^n := by
        rw [show (2-1 : ℝ)=1 by norm_num, one_mul, mul_pow]
      _ = 1 := by rw [show (2 : ℝ)*(1/2)=1 by norm_num,one_pow]

theorem binary_boundary_weighted_energy (n : ℕ) :
    boundaryRate 2 n * binaryBoundaryCoefficient n ^ 2 = binaryBoundaryCoefficient n := by
    rw [pow_two, ← mul_assoc, binary_boundary_rate_times_coefficient, one_mul]

theorem binary_boundary_form_witness :
    HasSum (fun n => boundaryRate 2 n * binaryBoundaryCoefficient n ^ 2) 2 := by
    have hh : HasSum (fun n => (1/2 : ℝ)^n) (1-(1/2 : ℝ))⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have h : (fun n => boundaryRate 2 n * binaryBoundaryCoefficient n ^ 2) =
      fun n => (1/2 : ℝ)^n := funext binary_boundary_weighted_energy
    rw [h]
    convert hh using 1
    norm_num

theorem binary_boundary_operator_witness :
    ¬ Summable (fun n => (boundaryRate 2 n * binaryBoundaryCoefficient n) ^ 2) := by
    intro h
    have he : (fun n => (boundaryRate 2 n * binaryBoundaryCoefficient n) ^ 2) = fun _ => (1 : ℝ) :=
      funext (fun n => by rw [binary_boundary_rate_times_coefficient,one_pow])
    rw [he] at h
    let hfin : Finite ℕ := Finite.of_summable_const (by norm_num) h
    exact @not_finite ℕ _ hfin

end

end CNNAComparison
