import Bridge.HaarGibbs.WordToeplitz
import Mathlib.Analysis.InnerProductSpace.PiL2
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate UniformHaarBoundary.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.UniformHaarBoundary.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.HaarGibbs

open Function

noncomputable section

def childSum (q : ℕ) : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] ℂ where
  toFun x := ∑ a, x a
  map_add' x y := by
    change (∑ a, (x a+y a)) = (∑ a, x a) + ∑ a, y a
    exact Finset.sum_add_distrib
  map_smul' c x := by
    change (∑ a, c*x a) = c * ∑ a, x a
    exact (Finset.mul_sum _ _ _).symm

abbrev ChildContrast (q : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin q)) := (childSum q).ker

theorem contrast_sum_zero (q : ℕ) (u : ChildContrast q) : (∑ a, u.val a) = 0 := u.property

theorem childSum_surjective (q : ℕ) (hq : 0 < q) : Surjective (childSum q) := by
  intro z
  let i : Fin q := ⟨0,hq⟩
  refine ⟨EuclideanSpace.single i z,?_⟩
  change (∑ a : Fin q, Pi.single i z a) = z
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_apply,ite_eq_left rfl]
  · intro j _ hj
    rw [Pi.single_apply,ite_eq_right hj]
  · intro hh
    exact (hh (Finset.mem_univ _)).elim

theorem contrast_dimension (q : ℕ) (hq : 0 < q) :
    Module.finrank ℂ (ChildContrast q) = q-1 := by
  have h := (childSum q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (childSum_surjective q hq),finrank_top,finrank_euclideanSpace,
    Fintype.card_fin,Module.finrank_self] at h
  change 1 + Module.finrank ℂ (ChildContrast q) = q at h
  omega

def childONB (q : ℕ) (hq : 0 < q) : OrthonormalBasis (Fin (q-1)) ℂ (ChildContrast q) :=
  (stdOrthonormalBasis ℂ (ChildContrast q)).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_fin,contrast_dimension q hq]))

abbrev UniformHaarHilbert (q : ℕ) := lp (fun _ : List (Fin q) => ChildContrast q) 2

def cylinderWeight {q : ℕ} (u : List (Fin q)) : ℝ := ((q : ℝ)^(u.length+1))⁻¹

def uniformCell {q : ℕ} (u : List (Fin q)) (z : ChildContrast q) : UniformHaarHilbert q :=
  lp.single 2 u ((Real.sqrt (cylinderWeight u) : ℂ) • z)

theorem cylinder_weight_pos {q : ℕ} (hq : 0 < q) (u : List (Fin q)) :
    0 < cylinderWeight u :=
  inv_pos.mpr (pow_pos (by exact_mod_cast hq) _)

theorem uniform_cell_pair {q : ℕ} (hq : 0 < q) (u : List (Fin q)) (z v : ChildContrast q) :
    ⟪uniformCell u z,uniformCell u v⟫_ℂ = (cylinderWeight u : ℂ) * ⟪z,v⟫_ℂ := by
  rw [uniformCell,uniformCell,lp.inner_single_left,lp.single_apply_self]
  let a : ℂ := (Real.sqrt (cylinderWeight u) : ℂ)
  change ⟪a • z,a • v⟫_ℂ = _
  calc
    _ = starRingEnd ℂ a * (a * ⟪z,v⟫_ℂ) :=
      (inner_smul_left z (a • v) a).trans (congrArg (fun w => starRingEnd ℂ a * w) (inner_smul_right z v a))
    _ = _ := by
      dsimp only [a]
      rw [Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,← sq,
        Real.sq_sqrt (cylinder_weight_pos hq u).le]

theorem uniform_cells_orthogonal {q : ℕ} (u v : List (Fin q)) (huv : u ≠ v) (z w : ChildContrast q) :
    ⟪uniformCell u z,uniformCell v w⟫_ℂ = 0 := by
  rw [uniformCell,uniformCell,lp.inner_single_left,lp.single_apply_ne _ _ _ huv,inner_zero_right]

def haarVector (q : ℕ) (hq : 0 < q) (i : WordIndex q) : UniformHaarHilbert q :=
  lp.single 2 i.1 (childONB q hq i.2)

theorem haar_orthonormal (q : ℕ) (hq : 0 < q) : Orthonormal ℂ (haarVector q hq) := by
  rw [orthonormal_iff_ite]
  rintro ⟨u,i⟩ ⟨v,j⟩
  unfold haarVector
  rw [lp.inner_single_left]
  by_cases huv : u = v
  · subst v
    rw [lp.single_apply_self]
    have h := (orthonormal_iff_ite.mp (childONB q hq).orthonormal) i j
    rw [h]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right (fun he => h (congrArg Prod.snd he))]
  · rw [lp.single_apply_ne _ _ _ huv,inner_zero_right,
      ite_eq_right (fun h => huv (congrArg Prod.fst h))]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem haar_dense (q : ℕ) (hq : 0 < q) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (haarVector q hq))).topologicalClosure := by
  intro z _
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) z)
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro w _
  let B := (childONB q hq).toBasis
  let L := lp.singleContinuousLinearMap ℂ (fun _ : List (Fin q) => ChildContrast q) 2 w
  have he := congrArg L (B.sum_repr (z w))
  rw [map_sum] at he
  simp only [map_smul] at he
  change L (z w) ∈ Submodule.span ℂ (Set.range (haarVector q hq))
  rw [← he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (w,j))))

def uniformHaarBasis (q : ℕ) (hq : 0 < q) : HilbertBasis (WordIndex q) ℂ (UniformHaarHilbert q) :=
  HilbertBasis.mk (haar_orthonormal q hq) (haar_dense q hq)

theorem uniform_haar_basis_apply (q : ℕ) (hq : 0 < q) (i : WordIndex q) :
    uniformHaarBasis q hq i = haarVector q hq i :=
  congrFun (HilbertBasis.coe_mk _ _) i

def uniformPrefix (q : ℕ) (hq : 0 < q) (u : List (Fin q)) :
    UniformHaarHilbert q →L[ℂ] UniformHaarHilbert q :=
  let B := (uniformHaarBasis q hq).repr.toContinuousLinearEquiv
  (B.symm.toContinuousLinearMap.comp (prefixOp u)).comp B.toContinuousLinearMap

theorem uniform_prefix_basis (q : ℕ) (hq : 0 < q) (u : List (Fin q)) (i : WordIndex q) :
    uniformPrefix q hq u (uniformHaarBasis q hq i) =
      uniformHaarBasis q hq (prefixIndex u i) := by
  change (uniformHaarBasis q hq).repr.symm
    (prefixOp u ((uniformHaarBasis q hq).repr (uniformHaarBasis q hq i))) = _
  rw [HilbertBasis.repr_self,← unitWord,prefix_unitWord,unitWord,HilbertBasis.repr_symm_single]

end

end CNNAComparison.HaarGibbs
