import Bridge.HaarGibbs.UniformHaarBoundary
import Bridge.HaarGibbs.NormalizedGauge
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate BoundaryGaugeBinding.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.BoundaryGaugeBinding.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators Topology

namespace CNNAComparison.HaarGibbs

open LocalStar LocalStar.Rootless CNNAComparison.InverseHaar Filter

noncomputable section

theorem uniform_cell_weight_native (b n : TreeN) (u : List (Fin (count (TreeN.succ b))))
    (hu : u.length = count n) :
    cylinderWeight u = rationalValue (omegaSectorCylinderWeight (TreeN.succ b) (TreeN.succ n)) := by
  let a := omegaWordLevelCount (TreeN.succ b) (TreeN.succ n)
  have he : rationalValue a = (count (TreeN.succ b) : ℝ)^(count n+1) :=
    native_level_count (TreeN.succ b) (TreeN.succ n)
  have hp : (0 : ℝ) < count (TreeN.succ b) := by change 0 < ((count b+1 : ℕ) : ℝ); positivity
  have hn : rationalValue a ≠ 0 := by rw [he]; exact pow_ne_zero _ hp.ne'
  have ha : a ≠ CSR.zero := by
    intro h
    apply hn
    rw [h,rational_zero]
  have h := congrArg rationalValue (TField.mul_inv_cancel' ha)
  rw [rational_mul,rational_one] at h
  change ((count (TreeN.succ b) : ℝ)^(u.length+1))⁻¹ = rationalValue (TField.inv a)
  rw [hu,← he]
  rw [← one_div]
  exact ((eq_div_iff hn).2 ((mul_comm _ _).trans h)).symm

theorem uniform_cell_pair_native (b n : TreeN) (u : List (Fin (count (TreeN.succ b))))
    (hu : u.length = count n) (x y : ChildContrast (count (TreeN.succ b))) :
    ⟪uniformCell u x,uniformCell u y⟫_ℂ =
      (rationalValue (omegaSectorCylinderWeight (TreeN.succ b) (TreeN.succ n)) : ℂ) * ⟪x,y⟫_ℂ := by
  rw [uniform_cell_pair (by change 0 < count b+1; omega),uniform_cell_weight_native b n u hu]

theorem uniform_cells_dense (q : ℕ) (hq : 0 < q) :
    ⊤ ≤ (Submodule.span ℂ
      (Set.range (fun p : List (Fin q) × ChildContrast q => uniformCell p.1 p.2))).topologicalClosure := by
  refine (haar_dense q hq).trans (Submodule.topologicalClosure_mono ?_)
  apply Submodule.span_le.2
  rintro _ ⟨⟨u,i⟩,rfl⟩
  let a : ℂ := (Real.sqrt (cylinderWeight u) : ℂ)
  have ha : a ≠ 0 := by
    change (↑(Real.sqrt (cylinderWeight u)) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (cylinder_weight_pos hq u)))
  have he : uniformCell u (a⁻¹ • childONB q hq i) = haarVector q hq (u,i) := by
    change lp.single (E := fun _ : List (Fin q) => ChildContrast q) 2 u (a • (a⁻¹ • childONB q hq i)) = _
    rw [smul_smul,mul_inv_cancel₀ ha,one_smul]
    rfl
  rw [← he]
  exact Submodule.subset_span (Set.mem_range_self (u,a⁻¹ • childONB q hq i))

def toBoundary (q : ℕ) (hq : 0 < q) (A : WordHilbert q →L[ℂ] WordHilbert q) :
    UniformHaarHilbert q →L[ℂ] UniformHaarHilbert q :=
  let B := (uniformHaarBasis q hq).repr.toContinuousLinearEquiv
  (B.symm.toContinuousLinearMap.comp A).comp B.toContinuousLinearMap

theorem boundary_repr_transport (q : ℕ) (hq : 0 < q) (A : WordHilbert q →L[ℂ] WordHilbert q)
    (x : UniformHaarHilbert q) :
    (uniformHaarBasis q hq).repr (toBoundary q hq A x) = A ((uniformHaarBasis q hq).repr x) := by
  change (uniformHaarBasis q hq).repr.symm.symm
    ((uniformHaarBasis q hq).repr.symm (A ((uniformHaarBasis q hq).repr x))) = _
  exact LinearIsometryEquiv.apply_symm_apply _ _

abbrev uniformAdjoint {q : ℕ} (F : UniformHaarHilbert q →L[ℂ] UniformHaarHilbert q) :
    UniformHaarHilbert q →L[ℂ] UniformHaarHilbert q :=
  ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := UniformHaarHilbert q) (F := UniformHaarHilbert q) F

theorem toBoundary_adjoint (q : ℕ) (hq : 0 < q) (A : WordHilbert q →L[ℂ] WordHilbert q) :
    uniformAdjoint (toBoundary q hq A) = toBoundary q hq A.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [uniformAdjoint,ContinuousLinearMap.adjoint_inner_right]
  let B := (uniformHaarBasis q hq).repr
  calc
    _ = ⟪B (toBoundary q hq A y),B x⟫_ℂ := (B.inner_map_map _ _).symm
    _ = ⟪A (B y),B x⟫_ℂ := by rw [boundary_repr_transport]
    _ = ⟪B y,A.adjoint (B x)⟫_ℂ := (A.adjoint_inner_right _ _).symm
    _ = ⟪y,toBoundary q hq A.adjoint x⟫_ℂ := by
      rw [← B.inner_map_map y (toBoundary q hq A.adjoint x),boundary_repr_transport]

def uniformVacuum (q : ℕ) (hq : 0 < q) : UniformHaarHilbert q →L[ℂ] UniformHaarHilbert q :=
  toBoundary q hq vacuum

theorem uniform_toeplitz_defect (q : ℕ) (hq : 0 < q) :
    ContinuousLinearMap.id ℂ (UniformHaarHilbert q) -
      ∑ a : Fin q, (uniformPrefix q hq [a]).comp (uniformAdjoint (uniformPrefix q hq [a])) = uniformVacuum q hq := by
  apply ContinuousLinearMap.ext
  intro x
  apply (uniformHaarBasis q hq).repr.injective
  simp only [sub_apply,ContinuousLinearMap.id_apply,sum_apply,map_sub,map_sum,ContinuousLinearMap.comp_apply,
    uniformVacuum,boundary_repr_transport]
  change _ - (∑ a : Fin q, (uniformHaarBasis q hq).repr
    (toBoundary q hq (prefixOp [a]) (uniformAdjoint (toBoundary q hq (prefixOp [a])) x))) = _
  simp only [toBoundary_adjoint,boundary_repr_transport]
  rw [vacuum,sub_apply,ContinuousLinearMap.id_apply,sum_apply]
  rfl

def normalizedBoundaryGraph (q : ℕ) (hq : 0 < q)
    (x y : UniformHaarHilbert q) : Prop :=
  ∀ i, (uniformHaarBasis q hq).repr y i =
    (normalizedGenerator q (level q i) : ℂ) * (uniformHaarBasis q hq).repr x i

theorem boundary_generator_on_basis (q : ℕ) (hq : 0 < q) (j : WordIndex q) :
    normalizedBoundaryGraph q hq (uniformHaarBasis q hq j)
      ((normalizedGenerator q (level q j) : ℂ) • uniformHaarBasis q hq j) := by
  intro i
  rw [map_smul,HilbertBasis.repr_self,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases he : i = j
  · subst i
    rfl
  · rw [lp.single_apply_ne _ _ _ he,mul_zero,mul_zero]

theorem normalized_graph_bound_to_log_generator (q : ℕ) (hq : 0 < q)
    (x y : UniformHaarHilbert q) :
    normalizedBoundaryGraph q hq x y ↔
      generatorGraph ((uniformHaarBasis q hq).repr x)
        ((uniformHaarBasis q hq).repr y + (Real.log ((q : ℝ)-1) : ℂ) • (uniformHaarBasis q hq).repr x) := by
  let B := (uniformHaarBasis q hq).repr
  constructor
  · intro h i
    change B y i + (Real.log ((q : ℝ)-1) : ℂ)*B x i =
      (levelGenerator q (level q i) : ℂ)*B x i
    rw [h i,normalizedGenerator,levelGenerator]
    push_cast
    ring
  · intro h i
    have hh := h i
    change B y i + (Real.log ((q : ℝ)-1) : ℂ)*B x i =
      (levelGenerator q (level q i) : ℂ)*B x i at hh
    change B y i = (normalizedGenerator q (level q i) : ℂ)*B x i
    rw [normalizedGenerator]
    rw [levelGenerator] at hh
    push_cast at hh ⊢
    linear_combination hh

theorem normalized_boundary_graph_closed (q : ℕ) (hq : 0 < q) :
    IsClosed {z : UniformHaarHilbert q × UniformHaarHilbert q | normalizedBoundaryGraph q hq z.1 z.2} := by
  let B := (uniformHaarBasis q hq).repr
  let F : UniformHaarHilbert q × UniformHaarHilbert q → WordHilbert q × WordHilbert q :=
    fun z => (B z.1, B z.2 + (Real.log ((q : ℝ)-1) : ℂ) • B z.1)
  have he : {z : UniformHaarHilbert q × UniformHaarHilbert q | normalizedBoundaryGraph q hq z.1 z.2} =
      F ⁻¹' {z | generatorGraph z.1 z.2} := by
    ext z
    exact normalized_graph_bound_to_log_generator q hq z.1 z.2
  rw [he]
  have h₁ : Continuous (fun z : UniformHaarHilbert q × UniformHaarHilbert q => B z.1) :=
    B.continuous.comp continuous_fst
  have h₂ : Continuous (fun z : UniformHaarHilbert q × UniformHaarHilbert q => B z.2) :=
    B.continuous.comp continuous_snd
  have hc : Continuous F :=
    h₁.prodMk (h₂.add (h₁.const_smul (Real.log ((q : ℝ)-1) : ℂ)))
  exact (generator_graph_closed q).preimage hc

def fromBoundary (q : ℕ) (hq : 0 < q)
    (A : UniformHaarHilbert q →L[ℂ] UniformHaarHilbert q) : WordHilbert q →L[ℂ] WordHilbert q :=
  let B := (uniformHaarBasis q hq).repr.toContinuousLinearEquiv
  (B.toContinuousLinearMap.comp A).comp B.symm.toContinuousLinearMap

theorem from_boundary_to_boundary (q : ℕ) (hq : 0 < q)
    (A : WordHilbert q →L[ℂ] WordHilbert q) : fromBoundary q hq (toBoundary q hq A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  change (uniformHaarBasis q hq).repr (toBoundary q hq A ((uniformHaarBasis q hq).repr.symm x)) = _
  rw [boundary_repr_transport,LinearIsometryEquiv.apply_symm_apply]

def boundaryGibbs (q : ℕ) (hq : 0 < q) (r : ℝ)
    (A : UniformHaarHilbert q →L[ℂ] UniformHaarHilbert q) : ℂ := gibbs r (fromBoundary q hq A)

theorem boundary_gibbs_transport (q : ℕ) (hq : 0 < q) (r : ℝ)
    (A : WordHilbert q →L[ℂ] WordHilbert q) :
    boundaryGibbs q hq r (toBoundary q hq A) = gibbs r A := by
  rw [boundaryGibbs,from_boundary_to_boundary]

theorem boundary_gibbs_word_limit (q : ℕ) (h : 1 < q) (u v : List (Fin q)) :
    Tendsto (fun β : ℝ => boundaryGibbs q (Nat.zero_lt_of_lt h) (stepFactor q β)
      (toBoundary q (Nat.zero_lt_of_lt h) (wordMonomial u v))) (𝓝[>]1)
      (𝓝 (moment ((q : ℝ)⁻¹) u v)) := by
  simp only [boundary_gibbs_transport]
  exact actual_gibbs_word_limit h u v

theorem boundary_gibbs_positive_vacuum (q : ℕ) (h : 1 < q) (β : ℝ) (hβ : 1 < β) :
    0 < (boundaryGibbs q (Nat.zero_lt_of_lt h) (stepFactor q β) (uniformVacuum q (Nat.zero_lt_of_lt h))).re := by
  rw [uniformVacuum,boundary_gibbs_transport]
  exact finite_gibbs_does_not_kill_vacuum h _ (Real.exp_pos _).le (stepFactor_supercritical q h β hβ)


end

end CNNAComparison.HaarGibbs
