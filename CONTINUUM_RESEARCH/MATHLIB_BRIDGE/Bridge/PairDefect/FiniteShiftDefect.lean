import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
-- CL-86 (claim 9a234129bfb14c6cb05479a8611f76e4): accepted candidate FiniteShiftDefect.lean, body verbatim; integrated as comparison module Bridge.PairDefect.FiniteShiftDefect.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace BigOperators

namespace CNNAComparison.OmegaPair

open Function

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def finiteDefect (T S : H →L[ℝ] H) (n : ℕ) (u : H) : H :=
  u - T^[n] (S^[n] u)

def finiteDefectMap (T S : H →L[ℝ] H) (n : ℕ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - T ^ n * S ^ n

private theorem clm_pow_apply (T : H →L[ℝ] H) (n : ℕ) (u : H) :
    (T ^ n) u = T^[n] u := by
  induction n generalizing u with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ]
    change (T ^ n) (T u) = T^[n+1] u
    rw [ih,iterate_succ_apply]

theorem finiteDefectMap_apply (T S : H →L[ℝ] H) (n : ℕ) (u : H) :
    finiteDefectMap T S n u = finiteDefect T S n u := by
  change u - (T ^ n) ((S ^ n) u) = _
  rw [clm_pow_apply,clm_pow_apply,finiteDefect]

theorem finiteDefect_step (T S : H →L[ℝ] H) (n : ℕ) (u : H) :
    finiteDefect T S (n+1) u = finiteDefect T S 1 u + T (finiteDefect T S n (S u)) := by
  unfold finiteDefect
  rw [iterate_succ_apply' T,iterate_succ_apply S,iterate_one,iterate_one,map_sub]
  abel

theorem finiteDefect_sum (T S : H →L[ℝ] H) (n : ℕ) (u : H) :
    finiteDefect T S n u = ∑ k ∈ Finset.range n, T^[k] (finiteDefect T S 1 (S^[k] u)) := by
  induction n generalizing u with
  | zero => simp only [finiteDefect,iterate_zero,id_eq,sub_self,Finset.range_zero,Finset.sum_empty]
  | succ n ih =>
    rw [finiteDefect_step,ih,map_sum,Finset.sum_range_succ']
    simp only [iterate_zero,id_eq,iterate_succ_apply' T,iterate_succ_apply S]
    exact add_comm _ _

variable (T S : H →L[ℝ] H)
variable (hST : ∀ u, S (T u) = u)
variable (hA : ∀ u v, ⟪T u,v⟫_ℝ = ⟪u,S v⟫_ℝ)

include hST in
theorem back_forward_iterate (n : ℕ) (u : H) : S^[n] (T^[n] u) = u := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [iterate_succ_apply' T,iterate_succ_apply S,hST]

include hST in
theorem finiteDefect_range_iff_back_iterate_zero (n : ℕ) (u : H) :
    u ∈ (finiteDefectMap T S n).range ↔ S^[n] u = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    change S^[n] ((finiteDefectMap T S n) v) = 0
    rw [finiteDefectMap_apply,finiteDefect,← clm_pow_apply,map_sub,clm_pow_apply,clm_pow_apply,
      back_forward_iterate T S hST,sub_self]
  · intro h
    refine ⟨u,?_⟩
    change finiteDefectMap T S n u = u
    rw [finiteDefectMap_apply,finiteDefect,h,iterate_fixed T.map_zero,sub_zero]

include hST in
theorem finiteDefect_idempotent (n : ℕ) (u : H) :
    finiteDefectMap T S n (finiteDefectMap T S n u) = finiteDefectMap T S n u := by
  have hm : finiteDefectMap T S n u ∈ (finiteDefectMap T S n).range := ⟨u,rfl⟩
  have hz := (finiteDefect_range_iff_back_iterate_zero T S hST n _).1 hm
  conv_lhs => rw [finiteDefectMap_apply,finiteDefect,hz,iterate_fixed T.map_zero,sub_zero]

include hST in
theorem back_iterate_kills (e : H) (he : S e = 0) (k n : ℕ) (hkn : k < n) :
    S^[n] (T^[k] e) = 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [iterate_zero,id_eq,iterate_succ_apply,he,iterate_fixed S.map_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iterate_succ_apply' T,iterate_succ_apply S,hST]
      exact ih n (by omega)

include hST hA in
theorem translate_orthogonal (u v : H) (hu : S u = 0) (hv : S v = 0)
    (j k : ℕ) (hne : j ≠ k) : ⟪T^[j] u,T^[k] v⟫_ℝ = 0 := by
  have ha (a : H) : ∀ m : ℕ, ⟪T^[m] u,a⟫_ℝ = ⟪u,S^[m] a⟫_ℝ := by
    intro m
    induction m generalizing a with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply' T,hA,ih,iterate_succ_apply S]
  have hb (a : H) : ∀ m : ℕ, ⟪T^[m] v,a⟫_ℝ = ⟪v,S^[m] a⟫_ℝ := by
    intro m
    induction m generalizing a with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply' T,hA,ih,iterate_succ_apply S]
  rcases lt_or_gt_of_ne hne with hj | hk
  · rw [real_inner_comm,hb,back_iterate_kills T S hST u hu j k hj,inner_zero_right]
  · rw [ha,back_iterate_kills T S hST v hv k j hk,inner_zero_right]

include hST hA in
theorem translate_inner_self_level (u v : H) (k : ℕ) :
    ⟪T^[k] u,T^[k] v⟫_ℝ = ⟪u,v⟫_ℝ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply' T,iterate_succ_apply' T,hA,hST,ih]

variable {r : ℕ} (e : Fin r → H) (he : Orthonormal ℝ e) (hk : ∀ i, S (e i) = 0)

def translatedHead (n : ℕ) (i : Fin n × Fin r) : H := T^[i.1.val] (e i.2)

include hST hA he hk in
theorem translatedHead_orthonormal (n : ℕ) : Orthonormal ℝ (translatedHead T e n) := by
  rw [orthonormal_iff_ite] at he ⊢
  rintro ⟨j,i⟩ ⟨k,l⟩
  by_cases hj : j = k
  · subst k
    change ⟪T^[j.val] (e i),T^[j.val] (e l)⟫_ℝ = _
    rw [translate_inner_self_level T S hST hA,he]
    by_cases h : i = l
    · subst l; rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right (fun he => h (congrArg Prod.snd he))]
  · have hn : j.val ≠ k.val := fun h => hj (Fin.ext h)
    change ⟪T^[j.val] (e i),T^[k.val] (e l)⟫_ℝ = _
    rw [translate_orthogonal T S hST hA _ _ (hk i) (hk l) _ _ hn,
      ite_eq_right (fun he => hj (congrArg Prod.fst he))]

def translatedHeadRange (k : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (fun i : Fin r => T^[k] (e i)))

include hST hA hk in
theorem translatedHeadRanges_orthogonal (j k : ℕ) (hne : j ≠ k) :
    translatedHeadRange T e j ⟂ translatedHeadRange T e k := by
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩
  exact translate_orthogonal T S hST hA _ _ (hk i) (hk l) _ _ hne

variable (hHead : ∀ u, finiteDefect T S 1 u ∈ Submodule.span ℝ (Set.range e))

include hST hk hHead in
theorem finiteDefect_range (n : ℕ) :
    (finiteDefectMap T S n).range = Submodule.span ℝ (Set.range (translatedHead T e n)) := by
  let V := Submodule.span ℝ (Set.range (translatedHead T e n))
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    change finiteDefectMap T S n u ∈ V
    rw [finiteDefectMap_apply,finiteDefect_sum]
    apply Submodule.sum_mem
    intro k hk'
    let Tk := (T ^ k).toLinearMap
    have hh : Submodule.span ℝ (Set.range e) ≤ V.comap Tk := by
      apply Submodule.span_le.2
      rintro _ ⟨i,rfl⟩
      change (T ^ k) (e i) ∈ V
      rw [clm_pow_apply]
      exact Submodule.subset_span (Set.mem_range_self (f := translatedHead T e n) ((⟨k,Finset.mem_range.mp hk'⟩ : Fin n),i))
    have hm := hh (hHead (S^[k] u))
    change (T ^ k) (finiteDefect T S 1 (S^[k] u)) ∈ V at hm
    rwa [clm_pow_apply] at hm
  · apply Submodule.span_le.2
    rintro _ ⟨⟨k,i⟩,rfl⟩
    refine ⟨translatedHead T e n (k,i),?_⟩
    change finiteDefectMap T S n (translatedHead T e n (k,i)) = _
    rw [finiteDefectMap_apply,finiteDefect]
    change translatedHead T e n (k,i) - T^[n] (S^[n] (T^[k.val] (e i))) = _
    rw [back_iterate_kills T S hST _ (hk i) _ _ k.isLt,iterate_fixed T.map_zero,sub_zero]

include hST hA e he hk hHead in
theorem finiteDefect_rank (n : ℕ) : Module.finrank ℝ (finiteDefectMap T S n).range = r*n := by
  rw [finiteDefect_range T S hST e hk hHead]
  let B := Module.Basis.span (translatedHead_orthonormal T S hST hA e he hk n).linearIndependent
  rw [Module.finrank_eq_card_basis B,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm]

end

end CNNAComparison.OmegaPair
