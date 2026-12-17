import Bridge.SectorHeat.BoundaryHeat
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/3a4d73c2faf94b8d9d710aae2346cd22/BoundaryHeatOperator.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.BoundaryHeatOperator.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped ENNReal

namespace CNNAComparison

noncomputable section

abbrev BoundaryL2 (ι : Type*) := lp (fun _ : ι => ℝ) 2

def boundaryModeRate {ι : Type*} (q : ℝ) (grade : ι → Option ℕ) (i : ι) : ℝ :=
    (grade i).elim 0 (boundaryRate q)

theorem boundary_mode_rate_nonneg {ι : Type*} {q : ℝ} (hq : 1 ≤ q) (grade : ι → Option ℕ)
    (i : ι) : 0 ≤ boundaryModeRate q grade i := by
    unfold boundaryModeRate
    cases grade i with
    | none => exact le_rfl
    | some n => exact boundary_rate_nonneg hq n

def boundaryHeatOp {ι : Type*} (q : ℝ) (hq : 1 ≤ q) (grade : ι → Option ℕ)
    (t : ℝ) (ht : 0 ≤ t) : BoundaryL2 ι →L[ℝ] BoundaryL2 ι :=
    lp.mapCLM 2 (fun i => (boundaryHeatFactor t (boundaryModeRate q grade i)) •
      (ContinuousLinearMap.id ℝ ℝ)) zero_le_one (fun i => by
        rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_eq_abs,
          abs_of_nonneg (boundary_heat_factor_nonneg _ _)]
        exact boundary_heat_factor_le_one ht (boundary_mode_rate_nonneg hq grade i))

theorem boundary_heat_op_apply {ι : Type*} (q : ℝ) (hq : 1 ≤ q) (grade : ι → Option ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : BoundaryL2 ι) (i : ι) :
    boundaryHeatOp q hq grade t ht x i = boundaryHeatFactor t (boundaryModeRate q grade i) * x i := rfl

theorem boundary_heat_op_contract {ι : Type*} (q : ℝ) (hq : 1 ≤ q) (grade : ι → Option ℕ)
    (t : ℝ) (ht : 0 ≤ t) : ‖boundaryHeatOp q hq grade t ht‖ ≤ 1 :=
    lp.norm_mapCLM_le _ _ _ _

theorem boundary_heat_op_zero {ι : Type*} (q : ℝ) (hq : 1 ≤ q) (grade : ι → Option ℕ) :
    boundaryHeatOp q hq grade 0 le_rfl = ContinuousLinearMap.id ℝ (BoundaryL2 ι) := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rw [boundary_heat_op_apply,boundary_heat_factor_one,one_mul]
    rfl

theorem boundary_heat_op_semigroup {ι : Type*} (q : ℝ) (hq : 1 ≤ q) (grade : ι → Option ℕ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    boundaryHeatOp q hq grade (s+t) (add_nonneg hs ht) =
      (boundaryHeatOp q hq grade s hs).comp (boundaryHeatOp q hq grade t ht) := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rw [ContinuousLinearMap.comp_apply, boundary_heat_op_apply, boundary_heat_op_apply,
      boundary_heat_op_apply, boundary_heat_factor_comp, mul_assoc]

theorem boundary_heat_op_constant_mode {ι : Type*} (q : ℝ) (hq : 1 ≤ q) (grade : ι → Option ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : BoundaryL2 ι) (i : ι) (hi : grade i = none) :
    boundaryHeatOp q hq grade t ht x i = x i := by
    rw [boundary_heat_op_apply,boundaryModeRate,hi]
    change Real.exp (-t*0)*x i=x i
    rw [mul_zero,Real.exp_zero,one_mul]

def boundaryMultiplierGraph {ι : Type*} (m : ι → ℝ) : Set (BoundaryL2 ι × BoundaryL2 ι) :=
    {v | ∀ i, v.2 i = m i * v.1 i}

theorem boundary_multiplier_graph_closed {ι : Type*} (m : ι → ℝ) :
    IsClosed (boundaryMultiplierGraph m) := by
    have hc (i : ι) : Continuous (fun x : BoundaryL2 ι => x i) :=
      (lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i).continuous
    have he : boundaryMultiplierGraph m = ⋂ i, {v : BoundaryL2 ι × BoundaryL2 ι | v.2 i = m i * v.1 i} := by
      ext v
      change (∀ i, v.2 i = m i * v.1 i) ↔ _
      rw [Set.mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter (fun i => isClosed_eq ((hc i).comp continuous_snd)
      (continuous_const.mul ((hc i).comp continuous_fst)))

end

end CNNAComparison
