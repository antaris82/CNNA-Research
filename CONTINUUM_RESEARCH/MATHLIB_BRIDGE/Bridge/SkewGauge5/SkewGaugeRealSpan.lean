import Bridge.SkewGauge5.SkewGaugeNativePort
import Bridge.RealEvaluation
import Mathlib.Data.Matrix.Basis
-- CL-85 (claim 68d3f207fd83458ead71629730dd174f): accepted candidate SkewGaugeRealSpan.lean, body verbatim; integrated as comparison module Bridge.SkewGauge5.SkewGaugeRealSpan.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.PLie
open Matrix
open scoped Matrix BigOperators

namespace CNNAComparison.SkewGauge5

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

def skewCenter : Mat5 →ₗ[ℝ] Mat5 where
  toFun A := centered * (A - Aᵀ) * centered
  map_add' A B := by
    change centered * ((A + B) - (A + B)ᵀ) * centered =
      centered * (A - Aᵀ) * centered + centered * (B - Bᵀ) * centered
    rw [Matrix.transpose_add, add_sub_add_comm, mul_add, add_mul]
  map_smul' c A := by
    change centered * ((c • A) - (c • A)ᵀ) * centered =
      c • (centered * (A - Aᵀ) * centered)
    rw [Matrix.transpose_smul, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]

theorem skewCenter_mem (A : Mat5) : skewCenter A ∈ Gauge5 := by
  change (centered * (A - Aᵀ) * centered)ᵀ = -(centered * (A - Aᵀ) * centered) ∧
    centered * (A - Aᵀ) * centered * centered = centered * (A - Aᵀ) * centered
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
      centered_transpose, ← neg_sub, neg_mul, mul_neg, mul_assoc]
  · rw [mul_assoc (centered * (A - Aᵀ)) centered centered, centered_square]

theorem skewCenter_double_of_mem {A : Mat5} (hA : A ∈ Gauge5) : skewCenter A = (2 : ℝ) • A := by
  change Aᵀ = -A ∧ A * centered = A at hA
  change centered * (A - Aᵀ) * centered = (2 : ℝ) • A
  rw [hA.1, sub_neg_eq_add, mul_add, supported_left hA.1 hA.2, add_mul, hA.2, two_smul]

private def centeredRat : Matrix (Fin 5) (Fin 5) ℚ :=
  1 - Matrix.of (fun _ _ => (1 : ℚ) / 5)

private theorem centeredRat_cast :
    centeredRat.map (Rat.castHom ℝ) = centered := by
  ext i j
  by_cases h : i = j <;> norm_num [centeredRat, centered, meanPart, Matrix.one_apply, h]

def rationalOp (A : Matrix (Fin 5) (Fin 5) ℚ) : Op four :=
  fun u v => rationalInput (A (vertexIndex u) (vertexIndex v))

theorem realOp_rationalOp (A : Matrix (Fin 5) (Fin 5) ℚ) :
    realOp (rationalOp A) = A.map (Rat.castHom ℝ) := by
  ext i j
  change rationalValue (rationalInput (A (vertexIndex (vertex i)) (vertexIndex (vertex j)))) = (A i j : ℝ)
  rw [index_vertex, index_vertex, rationalInput_spec]

private def nativeAtom (i j : Fin 5) : Op four :=
  rationalOp (centeredRat * (Matrix.single i j 1 - (Matrix.single i j 1)ᵀ) * centeredRat)

private theorem nativeAtom_value (i j : Fin 5) :
    realOp (nativeAtom i j) = skewCenter (Matrix.single i j 1) := by
  rw [nativeAtom, realOp_rationalOp]
  simp only [Matrix.map_mul, centeredRat_cast, Matrix.map_sub (Rat.castHom ℝ) (map_sub _),
    Matrix.transpose_map, Matrix.map_single, map_one]
  rfl

theorem real_span_native :
    Submodule.span ℝ (realOp '' {X | b23aj2SkewGauge X}) = Gauge5.toSubmodule := by
  let S : Submodule ℝ Mat5 := Submodule.span ℝ (realOp '' {X | b23aj2SkewGauge X})
  change S = Gauge5.toSubmodule
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro A ⟨X, hX, rfl⟩
    exact (realOp_mem_iff X).mpr hX
  · intro A hA
    have hg : A ∈ Gauge5 := hA
    have hsingle (i j : Fin 5) : skewCenter (Matrix.single i j 1) ∈ S := by
      rw [← nativeAtom_value]
      apply Submodule.subset_span
      exact ⟨nativeAtom i j, (realOp_mem_iff _).mp ((nativeAtom_value i j).symm ▸ skewCenter_mem _), rfl⟩
    have hA' : skewCenter A ∈ S := by
      have he : (∑ i : Fin 5, ∑ j : Fin 5, A i j • Matrix.single i j (1 : ℝ)) = A := by
        simp only [Matrix.smul_single, smul_eq_mul, mul_one]
        exact (Matrix.matrix_eq_sum_single A).symm
      rw [← he]
      simp only [map_sum, map_smul]
      exact Submodule.sum_mem S (fun i _ => Submodule.sum_mem S (fun j _ => S.smul_mem _ (hsingle i j)))
    have hh := S.smul_mem (1 / 2 : ℝ) hA'
    rw [skewCenter_double_of_mem hg, smul_smul] at hh
    have hscalar : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rwa [hscalar, one_smul] at hh

theorem real_span_longitudinal :
    Submodule.span ℝ (realOp '' {X | LieGen b23aj20LongFam X}) = Gauge5.toSubmodule := by
  have he : {X | LieGen b23aj20LongFam X} = {X | b23aj2SkewGauge X} := by
    ext X
    exact b23aj20_lieGen_iff_skewGauge X
  rw [he, real_span_native]

end

end CNNAComparison.SkewGauge5
