import Bridge.PairDefect.OmegaPairHilbert
import Bridge.PairDefect.FiniteShiftDefect
import Mathlib.Analysis.Normed.Module.FiniteDimension
-- CL-86 (claim 9a234129bfb14c6cb05479a8611f76e4): accepted candidate OmegaPairDefect.lean, body verbatim; integrated as comparison module Bridge.PairDefect.OmegaPairDefect.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped InnerProductSpace BigOperators

namespace CNNAComparison.OmegaPair

open LocalStar LocalStar.Rootless Function

noncomputable section

variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)

local notation "T" => shift o b x ρ
local notation "S" => back o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "C" => p3bdComponentMap o b x ρ
local notation "M" => p3iPairMask o b x ρ p3biHeadMask
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "j" => embed o

def headIndex (i : Fin 2) : TreeN := if i = 0 then TreeN.zero else TreeN.one

private theorem headIndex_injective : Injective headIndex := by
  intro i k h
  fin_cases i <;> fin_cases k <;> first | rfl | exact False.elim (by cases h)

def head (i : Fin 2) : RealHilbert o := j (R (u (headIndex i)))

theorem head_orthonormal : Orthonormal ℝ (head o b x ρ) := by
  rw [orthonormal_iff_ite]
  intro i k
  unfold head
  rw [embed_pair,p3i_pair_unit_realize,p3i_pair_unit_realize]
  by_cases h : i = k
  · subst k
    rw [p3f_unit_increment_self,real_one,ite_eq_left rfl]
  · rw [p3f_unit_increment_pair_distinct _ _ _ _ _ (fun h' => h (headIndex_injective h')),
      real_zero,ite_eq_right h]

private theorem real_add_embed (a d : R174Vector o) :
    j (omegaHaarCompletion_add o a d) = j a + j d :=
  UniformSpace.Completion.coe_add (show RealCore o from a) (show RealCore o from d)

private theorem real_scale_embed (r : TreeRStar) (a : R174Vector o) :
    j (omegaHaarCompletion_scale o r a) = realValue r • j a := by
  have he : realInput (realValue r) = r := real_injective (realInput_spec _)
  change j (omegaHaarCompletion_scale o r a) = _
  calc
    j (omegaHaarCompletion_scale o r a) =
        j (omegaHaarCompletion_scale o (realInput (realValue r)) a) := by rw [he]
    _ = realValue r • j a :=
      UniformSpace.Completion.coe_smul (realValue r) (show RealCore o from a)

theorem one_defect_embed (a : R174Vector o) :
    finiteDefect T S 1 (j a) = j (R (M (C a))) := by
  rw [finiteDefect,iterate_one,iterate_one,back_embed,shift_embed,sub_eq_iff_eq_add]
  rw [← real_add_embed]
  exact congrArg j (p3bi_ambient_defect_split o b x ρ a).symm

theorem one_defect_coordinates (a : R174Vector o) :
    finiteDefect T S 1 (j a) =
      realValue (c (C a) TreeN.zero) • head o b x ρ (0 : Fin 2) +
      realValue (c (C a) TreeN.one) • head o b x ρ (1 : Fin 2) := by
  rw [one_defect_embed,p3bi_defect_coordinates,p3h_pair_realize_add,p3h_pair_realize_scale,
    p3h_pair_realize_scale,real_add_embed,real_scale_embed,real_scale_embed]
  rfl

theorem back_shift (a : RealHilbert o) : S (T a) = a := by
  have h := (shift o b x ρ).isometry_iff_adjoint_comp_self.mp (shift_isometry o b x ρ)
  exact congrArg (fun L : RealHilbert o →L[ℝ] RealHilbert o => L a) h

theorem shift_adjoint (a d : RealHilbert o) : ⟪T a,d⟫_ℝ = ⟪a,S d⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right T a d).symm

private theorem mask_unit_fixed (i : Fin 2) : M (u (headIndex i)) = u (headIndex i) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro n
  change c (M (u (headIndex i))) n = c (u (headIndex i)) n
  rw [p3i_pair_mask_coeff]
  by_cases h : n = headIndex i
  · subst n
    have hh : p3biHeadMask (headIndex i) = true := by fin_cases i <;> rfl
    rw [hh]
    rfl
  · rw [p3bi_unit_coeff_distinct _ _ _ _ _ _ h]
    cases p3biHeadMask n <;> rfl

theorem head_in_back_kernel (i : Fin 2) : S (head o b x ρ i) = 0 := by
  have hh : finiteDefect T S 1 (head o b x ρ i) = head o b x ρ i := by
    unfold head
    rw [one_defect_embed,p3bd_component_retract,mask_unit_fixed]
  have hz : S (finiteDefect T S 1 (head o b x ρ i)) = 0 := by
    rw [finiteDefect,iterate_one,iterate_one,map_sub,back_shift,sub_self]
  rwa [hh] at hz

theorem one_defect_head_span (a : RealHilbert o) :
    finiteDefect T S 1 a ∈ Submodule.span ℝ (Set.range (head o b x ρ)) := by
  let V := Submodule.span ℝ (Set.range (head o b x ρ))
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  change finiteDefect T S 1 a ∈ V
  simp only [← finiteDefectMap_apply]
  refine UniformSpace.Completion.induction_on a (V.closed_of_finiteDimensional.preimage
    (finiteDefectMap T S 1).continuous) ?_
  intro v
  change finiteDefectMap T S 1 (j v) ∈ V
  rw [finiteDefectMap_apply,one_defect_coordinates]
  exact V.add_mem (V.smul_mem _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (V.smul_mem _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

theorem shift_iterate_embed (n : ℕ) (a : R174Vector o) :
    T^[n] (j a) = j ((shiftNative o b x ρ)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply' T,iterate_succ_apply' (shiftNative o b x ρ),ih,shift_embed]

theorem back_iterate_embed (n : ℕ) (a : R174Vector o) :
    S^[n] (j a) = j ((backNative o b x ρ)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply' S,iterate_succ_apply' (backNative o b x ρ),ih,back_embed]

theorem ambient_defect_on_native (n : ℕ) (a : R174Vector o) :
    finiteDefect T S n (j a) =
      j (omegaHaarCompletion_difference o a ((shiftNative o b x ρ)^[n] ((backNative o b x ρ)^[n] a))) := by
  rw [finiteDefect,back_iterate_embed,shift_iterate_embed]
  exact (UniformSpace.Completion.coe_sub (show RealCore o from a)
    (show RealCore o from (shiftNative o b x ρ)^[n] ((backNative o b x ρ)^[n] a))).symm

theorem ambient_defect_sum (n : ℕ) (a : RealHilbert o) :
    finiteDefect T S n a = ∑ k ∈ Finset.range n, T^[k] (finiteDefect T S 1 (S^[k] a)) :=
  finiteDefect_sum T S n a

theorem ambient_translates_orthonormal (n : ℕ) :
    Orthonormal ℝ (translatedHead T (head o b x ρ) n) :=
  translatedHead_orthonormal T S (back_shift o b x ρ) (shift_adjoint o b x ρ)
    (head o b x ρ) (head_orthonormal o b x ρ) (head_in_back_kernel o b x ρ) n

theorem ambient_translated_head_ranges_orthogonal (m n : ℕ) (hne : m ≠ n) :
    translatedHeadRange T (head o b x ρ) m ⟂ translatedHeadRange T (head o b x ρ) n :=
  translatedHeadRanges_orthogonal T S (back_shift o b x ρ) (shift_adjoint o b x ρ)
    (head o b x ρ) (head_in_back_kernel o b x ρ) m n hne

theorem ambient_defect_range (n : ℕ) :
    (finiteDefectMap T S n).range = Submodule.span ℝ (Set.range (translatedHead T (head o b x ρ) n)) :=
  finiteDefect_range T S (back_shift o b x ρ) (head o b x ρ)
    (head_in_back_kernel o b x ρ) (one_defect_head_span o b x ρ) n

theorem ambient_defect_rank (n : ℕ) : Module.finrank ℝ (finiteDefectMap T S n).range = 2*n :=
  finiteDefect_rank T S (back_shift o b x ρ) (shift_adjoint o b x ρ)
    (head o b x ρ) (head_orthonormal o b x ρ) (head_in_back_kernel o b x ρ) (one_defect_head_span o b x ρ) n

end

end CNNAComparison.OmegaPair
