import Bridge.InverseHaar.InverseHaarLevelSeries
import Bridge.InverseHaar.InverseHaarCompact
import Mathlib.Topology.Algebra.InfiniteSum.Real
-- CL-84 (claim 43878daddc4740f5ae69b397535fc9a8): accepted candidate InverseHaarDiagonal.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.InverseHaarDiagonal.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open Filter
open scoped ENNReal Topology InnerProductSpace

namespace CNNAComparison.InverseHaar

noncomputable section

abbrev Mode (q : ℕ) := Σ n : ℕ, Fin ((q - 1) * q ^ n)

def inverseValue (q : ℕ) (n : ℕ) : ℝ := (eig (q : ℝ) n)⁻¹

private theorem qReal {q : ℕ} (hq : 1 < q) : (1 : ℝ) < q := by exact_mod_cast hq

theorem inverseValue_pos {q : ℕ} (hq : 1 < q) (n : ℕ) : 0 < inverseValue q n :=
  inv_pos.mpr (eig_pos (qReal hq) n)

theorem inverseValue_antitone {q : ℕ} (hq : 1 < q) : Antitone (inverseValue q) := by
  intro m n hmn
  apply inv_anti₀ (eig_pos (qReal hq) m)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (qReal hq).le hmn) (sub_nonneg.mpr (qReal hq).le)

theorem inverseValue_tendsto_zero {q : ℕ} (hq : 1 < q) :
    Tendsto (inverseValue q) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (lt_trans zero_lt_one (qReal hq)).le)
    (inv_lt_one_of_one_lt₀ (qReal hq))).const_mul ((q : ℝ) - 1)⁻¹
  have he : inverseValue q = fun n => ((q : ℝ) - 1)⁻¹ * ((q : ℝ)⁻¹) ^ n := by
    funext n
    rw [inverseValue, eig, mul_inv, inv_pow]
  rw [he]
  simpa only [mul_zero] using h

def through (q N : ℕ) : Finset (Mode q) :=
  (Finset.range N).sigma (fun _ => Finset.univ)

theorem mem_through {q N : ℕ} (i : Mode q) : i ∈ through q N ↔ i.1 < N := by
  simp only [through, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]

def inverseCoeff (q : ℕ) (hq : 1 < q) : Coeff (Mode q) →L[ℝ] Coeff (Mode q) :=
  multiplier (fun i => inverseValue q i.1) (inverseValue q 0)
    (inverseValue_pos hq 0).le (fun i => by
      rw [Real.norm_of_nonneg (inverseValue_pos hq i.1).le]
      exact inverseValue_antitone hq (Nat.zero_le i.1))

theorem inverseCoeff_apply (q : ℕ) (hq : 1 < q) (x : Coeff (Mode q)) (i : Mode q) :
    inverseCoeff q hq x i = inverseValue q i.1 * x i := rfl

theorem inverseCoeff_cutoff_norm (q : ℕ) (hq : 1 < q) (N : ℕ) :
    ‖inverseCoeff q hq - finiteMultiplier (fun (i : Mode q) => inverseValue q i.1)
        (through q N)‖ ≤ inverseValue q N := by
  apply multiplier_cutoff_norm _ _ _ _ _ _ (inverseValue_pos hq N).le
  intro i hi
  rw [Real.norm_of_nonneg (inverseValue_pos hq i.1).le]
  exact inverseValue_antitone hq (le_of_not_gt (fun h => hi ((mem_through i).mpr h)))

theorem inverseCoeff_compact (q : ℕ) (hq : 1 < q) :
    IsCompactOperator (inverseCoeff q hq) := by
  apply multiplier_compact _ _ _ _ (through q) (inverseValue q)
    (fun n => (inverseValue_pos hq n).le) (inverseValue_tendsto_zero hq)
  intro n i hi
  rw [Real.norm_of_nonneg (inverseValue_pos hq i.1).le]
  exact inverseValue_antitone hq (le_of_not_gt (fun h => hi ((mem_through i).mpr h)))

theorem inverseCoeff_cutoff_norm_eq (q : ℕ) (hq : 1 < q) (N : ℕ) :
    ‖inverseCoeff q hq - finiteMultiplier (fun (i : Mode q) => inverseValue q i.1)
        (through q N)‖ = inverseValue q N := by
  refine le_antisymm (inverseCoeff_cutoff_norm q hq N) ?_
  let i : Mode q := ⟨N, ⟨0, Nat.mul_pos (Nat.sub_pos_of_lt hq) (Nat.pow_pos (Nat.zero_lt_of_lt hq))⟩⟩
  let e : Coeff (Mode q) := lp.single 2 i 1
  let D := inverseCoeff q hq - finiteMultiplier (fun (i : Mode q) => inverseValue q i.1)
        (through q N)
  have he : ‖e‖ = 1 := by
    change ‖(lp.single 2 i (1 : ℝ) : Coeff (Mode q))‖ = 1
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hi : i ∉ through q N := fun h => (Nat.lt_irrefl N) ((mem_through i).mp h)
  have hx : D e i = inverseValue q N := by
    dsimp only [D]
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, inverseCoeff_apply, finiteMultiplier_apply]
    simp only [hi, ite_false, sub_zero]
    change inverseValue q N * (lp.single 2 i (1 : ℝ) : Coeff (Mode q)) i = inverseValue q N
    rw [lp.coeFn_single, Pi.single_eq_same, mul_one]
  calc
    inverseValue q N = ‖D e i‖ := by rw [hx, Real.norm_of_nonneg (inverseValue_pos hq N).le]
    _ ≤ ‖D e‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _
    _ ≤ ‖D‖ * ‖e‖ := D.le_opNorm e
    _ = ‖D‖ := by rw [he, mul_one]

def FormDomain (q : ℕ) (x : Coeff (Mode q)) : Prop :=
  Summable (fun i : Mode q => eig (q : ℝ) i.1 * ‖x i‖ ^ 2)

def tailMass (q N : ℕ) (x : Coeff (Mode q)) : ℝ :=
  ∑' i : Mode q, if N ≤ i.1 then ‖x i‖ ^ 2 else 0

def tailEnergy (q N : ℕ) (x : Coeff (Mode q)) : ℝ :=
  ∑' i : Mode q, if N ≤ i.1 then eig (q : ℝ) i.1 * ‖x i‖ ^ 2 else 0

theorem cutoff_mass_energy (q : ℕ) (hq : 1 < q) (N : ℕ) (x : Coeff (Mode q))
    (hx : FormDomain q x) : eig (q : ℝ) N * tailMass q N x ≤ tailEnergy q N x := by
  have hm : Summable (fun i : Mode q => ‖x i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hm' : Summable (fun i : Mode q => if N ≤ i.1 then ‖x i‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun i => by split <;> positivity)
      (fun i => by split; exact le_rfl; exact sq_nonneg _) hm
  have he' : Summable (fun i : Mode q => if N ≤ i.1 then eig (q : ℝ) i.1 * ‖x i‖ ^ 2 else 0) := by
    apply Summable.of_nonneg_of_le _ _ hx
    · intro i
      split
      · exact mul_nonneg (eig_pos (qReal hq) i.1).le (sq_nonneg _)
      · exact le_rfl
    · intro i
      split
      · exact le_rfl
      · exact mul_nonneg (eig_pos (qReal hq) i.1).le (sq_nonneg _)
  rw [tailMass, tailEnergy, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) (hm'.mul_left _) he'
  by_cases hi : N ≤ i.1
  · simp only [hi, ite_true]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (qReal hq).le hi) (sub_nonneg.mpr (qReal hq).le)
  · simp only [hi, ite_false, mul_zero, le_refl]

def OperatorDomain (q : ℕ) (x : Coeff (Mode q)) : Prop :=
  Memℓp (fun i => eig (q : ℝ) i.1 * x i) 2

def energyCoeff (q : ℕ) (x : Coeff (Mode q)) (hx : OperatorDomain q x) : Coeff (Mode q) :=
  ⟨fun i => eig (q : ℝ) i.1 * x i, hx⟩

theorem inverseCoeff_in_domain (q : ℕ) (hq : 1 < q) (x : Coeff (Mode q)) :
    OperatorDomain q (inverseCoeff q hq x) := by
  have h (i : Mode q) : eig (q : ℝ) i.1 * inverseCoeff q hq x i = x i := by
    rw [inverseCoeff_apply, ← mul_assoc, inverseValue, weighted_trace_level (qReal hq), one_mul]
  unfold OperatorDomain
  rw [show (fun i => eig (q : ℝ) i.1 * inverseCoeff q hq x i) = fun i => x i from funext h]
  exact lp.memℓp x

theorem energyCoeff_inverse (q : ℕ) (hq : 1 < q) (x : Coeff (Mode q)) :
    energyCoeff q (inverseCoeff q hq x) (inverseCoeff_in_domain q hq x) = x := by
  ext i
  change eig (q : ℝ) i.1 * inverseCoeff q hq x i = x i
  rw [inverseCoeff_apply, ← mul_assoc, inverseValue, weighted_trace_level (qReal hq), one_mul]

theorem inverseCoeff_energy (q : ℕ) (hq : 1 < q) (x : Coeff (Mode q))
    (hx : OperatorDomain q x) : inverseCoeff q hq (energyCoeff q x hx) = x := by
  ext i
  rw [inverseCoeff_apply]
  change ((eig (q : ℝ) i.1)⁻¹) * (eig (q : ℝ) i.1 * x i) = x i
  rw [← mul_assoc, mul_comm ((eig (q : ℝ) i.1)⁻¹) (eig (q : ℝ) i.1),
    weighted_trace_level (qReal hq), one_mul]

private theorem cast_multiplicity (q : ℕ) (hq : 1 < q) (n : ℕ) :
    (((q - 1) * q ^ n : ℕ) : ℝ) = eig (q : ℝ) n := by
  rw [eig, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq.le, Nat.cast_one]

theorem mode_squares_hasSum (q : ℕ) (hq : 1 < q) :
    HasSum (fun i : Mode q => (inverseValue q i.1) ^ 2)
      ((q : ℝ) / ((q : ℝ) - 1) ^ 2) := by
  have hlevel (n : ℕ) :
      (∑' _ : Fin ((q - 1) * q ^ n), (inverseValue q n) ^ 2) =
        eig (q : ℝ) n * (inverseValue q n) ^ 2 := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cast_multiplicity q hq]
  have hlevels : HasSum (fun n : ℕ => eig (q : ℝ) n * (inverseValue q n) ^ 2)
      ((q : ℝ) / ((q : ℝ) - 1) ^ 2) := weighted_square_hasSum (qReal hq)
  have hs : Summable (fun i : Mode q => (inverseValue q i.1) ^ 2) := by
    apply (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun _ => Summable.of_finite, hlevels.summable.congr (fun n => (hlevel n).symm)⟩
  have hv : (∑' i : Mode q, (inverseValue q i.1) ^ 2) = (q : ℝ) / ((q : ℝ) - 1) ^ 2 := by
    rw [hs.tsum_sigma]
    exact (tsum_congr hlevel).trans hlevels.tsum_eq
  rw [← hv]
  exact hs.hasSum

theorem mode_inverse_not_summable (q : ℕ) (hq : 1 < q) :
    ¬ Summable (fun i : Mode q => inverseValue q i.1) := by
  intro hs
  have h := ((summable_sigma_of_nonneg (fun i : Mode q => (inverseValue_pos hq i.1).le)).mp hs).2
  apply weighted_trace_not_summable (qReal hq)
  apply h.congr
  intro n
  change (∑' _ : Fin ((q - 1) * q ^ n), inverseValue q n) = eig (q : ℝ) n * (eig (q : ℝ) n)⁻¹
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cast_multiplicity q hq]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def hilbertInverse (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H) : H →L[ℝ] H :=
  (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((inverseCoeff q hq).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem hilbertInverse_compact (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H) :
    IsCompactOperator (hilbertInverse q hq b) :=
  ((inverseCoeff_compact q hq).comp_clm b.repr.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem hilbertInverse_coeff (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H)
    (x : H) (i : Mode q) : b.repr (hilbertInverse q hq b x) i = inverseValue q i.1 * b.repr x i := by
  change b.repr (b.repr.symm (inverseCoeff q hq (b.repr x))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply, inverseCoeff_apply]

theorem hilbertInverse_nonneg (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H)
    (x : H) : 0 ≤ ⟪x, hilbertInverse q hq b x⟫_ℝ := by
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
  apply tsum_nonneg
  intro i
  rw [hilbertInverse_coeff, ← smul_eq_mul, real_inner_smul_self_right]
  exact mul_nonneg (inverseValue_pos hq i.1).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem hilbertInverse_symmetric (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H)
    (x y : H) : ⟪hilbertInverse q hq b x, y⟫_ℝ = ⟪x, hilbertInverse q hq b y⟫_ℝ := by
  rw [← b.repr.inner_map_map (hilbertInverse q hq b x) y,
    ← b.repr.inner_map_map x (hilbertInverse q hq b y), lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [hilbertInverse_coeff, hilbertInverse_coeff, ← smul_eq_mul, ← smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right]

theorem hilbertInverse_eigen (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H)
    (i : Mode q) : hilbertInverse q hq b (b i) = (inverseValue q i.1) • b i := by
  apply b.repr.injective
  ext j
  rw [hilbertInverse_coeff, map_smul]
  change inverseValue q j.1 * (b.repr (b i)) j = inverseValue q i.1 * (b.repr (b i)) j
  rw [b.repr_self, lp.coeFn_single]
  by_cases hj : j = i
  · rw [hj]
  · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]

theorem hilbertInverse_unique (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H)
    (T : H →L[ℝ] H) (hT : ∀ i, T (b i) = (inverseValue q i.1) • b i) :
    T = hilbertInverse q hq b := by
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨i, rfl⟩
  exact (hT i).trans (hilbertInverse_eigen q hq b i).symm

theorem hilbertInverse_mode_norm (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H)
    (i : Mode q) : ‖hilbertInverse q hq b (b i)‖ = inverseValue q i.1 := by
  rw [hilbertInverse_eigen, norm_smul, b.orthonormal.norm_eq_one i, mul_one,
    Real.norm_of_nonneg (inverseValue_pos hq i.1).le]

theorem hilbertInverse_squares_hasSum (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H) :
    HasSum (fun i => ‖hilbertInverse q hq b (b i)‖ ^ 2) ((q : ℝ) / ((q : ℝ) - 1) ^ 2) :=
  (mode_squares_hasSum q hq).congr_fun (fun i => by rw [hilbertInverse_mode_norm])

theorem hilbertInverse_norms_not_summable (q : ℕ) (hq : 1 < q) (b : HilbertBasis (Mode q) ℝ H) :
    ¬ Summable (fun i => ‖hilbertInverse q hq b (b i)‖) := by
  intro h
  exact mode_inverse_not_summable q hq (h.congr (hilbertInverse_mode_norm q hq b))

end

end CNNAComparison.InverseHaar
