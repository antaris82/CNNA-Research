import Bridge.HaarGibbs.WordLevels
import Mathlib.Analysis.InnerProductSpace.Adjoint
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate WordToeplitz.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.WordToeplitz.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.HaarGibbs

open Function CNNAComparison.InverseHaar

noncomputable section

abbrev WordHilbert (q : ℕ) := lp (fun _ : WordIndex q => ℂ) 2

def prefixIndex {q : ℕ} (u : List (Fin q)) (i : WordIndex q) : WordIndex q :=
  (u ++ i.1,i.2)

theorem prefixIndex_injective {q : ℕ} (u : List (Fin q)) :
    Injective (prefixIndex u) := by
  intro i j h
  exact Prod.ext (List.append_right_injective u (congrArg Prod.fst h)) (show (prefixIndex u i).2 = (prefixIndex u j).2 from congrArg Prod.snd h)

theorem prefixIndex_level {q : ℕ} (u : List (Fin q)) (i : WordIndex q) :
    level q (prefixIndex u i) = u.length + level q i :=
  List.length_append

def pushRaw {q : ℕ} (u : List (Fin q)) (x : WordIndex q → ℂ) :
    WordIndex q → ℂ := Function.extend (prefixIndex u) x (fun _ => 0)

theorem push_at_prefix {q : ℕ} (u : List (Fin q)) (x : WordIndex q → ℂ) (i : WordIndex q) :
    pushRaw u x (prefixIndex u i) = x i :=
  (prefixIndex_injective u).extend_apply x _ i

theorem push_off_prefix {q : ℕ} (u : List (Fin q)) (x : WordIndex q → ℂ) (i : WordIndex q)
    (hi : i ∉ Set.range (prefixIndex u)) : pushRaw u x i = 0 :=
  Function.extend_apply' x _ i hi

private theorem toReal_two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem prefix_mem {q : ℕ} (u : List (Fin q)) (x : WordHilbert q) :
    Memℓp (pushRaw u x) 2 := by
  apply (memℓp_gen_iff toReal_two_pos).mpr
  apply ((prefixIndex_injective u).summable_iff (fun i hi => ?_)).mp
  · have hs := (memℓp_gen_iff toReal_two_pos).mp x.property
    apply hs.congr
    intro i
    change ‖x i‖ ^ (2 : ℝ≥0∞).toReal = ‖pushRaw u x (prefixIndex u i)‖ ^ _
    rw [push_at_prefix]
  · rw [push_off_prefix u x i hi,norm_zero,Real.zero_rpow toReal_two_pos.ne']

def prefixIsometry {q : ℕ} (u : List (Fin q)) : WordHilbert q →ₗᵢ[ℂ] WordHilbert q where
  toFun x := ⟨pushRaw u x,prefix_mem u x⟩
  map_add' x y := by
    ext i
    change pushRaw u (fun k => x k + y k) i = pushRaw u x i + pushRaw u y i
    by_cases h : i ∈ Set.range (prefixIndex u)
    · obtain ⟨j,rfl⟩ := h
      rw [push_at_prefix,push_at_prefix,push_at_prefix]
    · rw [push_off_prefix _ _ _ h,push_off_prefix _ _ _ h,push_off_prefix _ _ _ h,add_zero]
  map_smul' a x := by
    ext i
    change pushRaw u (fun k => a * x k) i = a * pushRaw u x i
    by_cases h : i ∈ Set.range (prefixIndex u)
    · obtain ⟨j,rfl⟩ := h
      rw [push_at_prefix,push_at_prefix]
    · rw [push_off_prefix _ _ _ h,push_off_prefix _ _ _ h,mul_zero]
  norm_map' x := by
    let y : WordHilbert q := ⟨pushRaw u x,prefix_mem u x⟩
    change ‖y‖ = ‖x‖
    apply (Real.rpow_left_injOn toReal_two_pos.ne') (norm_nonneg _) (norm_nonneg _)
    change ‖y‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum toReal_two_pos,lp.norm_rpow_eq_tsum toReal_two_pos]
    have ht := (prefixIndex_injective u).tsum_eq (f := fun i =>
      ‖pushRaw u x i‖ ^ (2 : ℝ≥0∞).toReal) (fun i hi => by
        by_contra hn
        apply hi
        change ‖pushRaw u x i‖ ^ (2 : ℝ≥0∞).toReal = 0
        rw [push_off_prefix _ _ _ hn,norm_zero,Real.zero_rpow toReal_two_pos.ne'])
    rw [← ht]
    exact tsum_congr (fun i => by
      rw [push_at_prefix])

def prefixOp {q : ℕ} (u : List (Fin q)) : WordHilbert q →L[ℂ] WordHilbert q :=
  (prefixIsometry u).toContinuousLinearMap

theorem prefixOp_at {q : ℕ} (u : List (Fin q)) (x : WordHilbert q) (i : WordIndex q) :
    prefixOp u x (prefixIndex u i) = x i :=
  push_at_prefix u x i

theorem prefixOp_off {q : ℕ} (u : List (Fin q)) (x : WordHilbert q) (i : WordIndex q)
    (hi : i ∉ Set.range (prefixIndex u)) : prefixOp u x i = 0 :=
  push_off_prefix u x i hi

def unitWord {q : ℕ} (i : WordIndex q) : WordHilbert q := lp.single 2 i 1

theorem inner_unitWord {q : ℕ} (i : WordIndex q) (x : WordHilbert q) :
    ⟪unitWord i,x⟫_ℂ = x i := by
  rw [unitWord,lp.inner_single_left]
  simp only [RCLike.inner_apply',map_one,one_mul]

theorem prefix_unitWord {q : ℕ} (u : List (Fin q)) (i : WordIndex q) :
    prefixOp u (unitWord i) = unitWord (prefixIndex u i) := by
  ext j
  by_cases hj : j ∈ Set.range (prefixIndex u)
  · obtain ⟨k,rfl⟩ := hj
    rw [prefixOp_at]
    by_cases h : k = i
    · subst k
      simp only [unitWord,lp.single_apply_self]
    · simp only [unitWord,lp.single_apply_ne _ _ _ h,
        lp.single_apply_ne _ _ _ (fun h' => h (prefixIndex_injective u h'))]
  · rw [prefixOp_off _ _ _ hj,unitWord,lp.single_apply_ne _ _ _ (fun he => hj ⟨i,he.symm⟩)]

theorem prefix_adjoint_at {q : ℕ} (u : List (Fin q)) (x : WordHilbert q) (i : WordIndex q) :
    (prefixOp u).adjoint x i = x (prefixIndex u i) := by
  rw [← inner_unitWord i,ContinuousLinearMap.adjoint_inner_right,prefix_unitWord,inner_unitWord]

theorem prefix_isometry_left_inverse {q : ℕ} (u : List (Fin q)) :
    (prefixOp u).adjoint.comp (prefixOp u) = ContinuousLinearMap.id ℂ _ := by
  ext x i
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,prefix_adjoint_at,prefixOp_at]

theorem distinct_letter_adjoint_zero {q : ℕ} (a b : Fin q) (h : a ≠ b) :
    (prefixOp [a]).adjoint.comp (prefixOp [b]) = 0 := by
  ext x i
  rw [ContinuousLinearMap.comp_apply,prefix_adjoint_at]
  change prefixOp [b] x (prefixIndex [a] i) = 0
  apply prefixOp_off
  rintro ⟨k,hk⟩
  have he := congrArg Prod.fst hk
  exact h ((List.cons.inj he).1.symm)

def wordMonomial {q : ℕ} (u v : List (Fin q)) : WordHilbert q →L[ℂ] WordHilbert q :=
  (prefixOp u).comp (prefixOp v).adjoint

open scoped Classical in
theorem word_monomial_diagonal {q : ℕ} (u v : List (Fin q)) (i : WordIndex q) :
    ⟪unitWord i,wordMonomial u v (unitWord i)⟫_ℂ =
      if u = v ∧ i ∈ Set.range (prefixIndex u) then 1 else 0 := by
  classical
  rw [inner_unitWord,wordMonomial,ContinuousLinearMap.comp_apply]
  by_cases hi : i ∈ Set.range (prefixIndex u)
  · obtain ⟨k,rfl⟩ := hi
    rw [prefixOp_at,prefix_adjoint_at]
    by_cases hu : u = v
    · subst v
      rw [ite_eq_left ⟨rfl,⟨k,rfl⟩⟩,unitWord,lp.single_apply_self]
    · rw [ite_eq_right (fun h => hu h.1),unitWord]
      apply lp.single_apply_ne
      intro he
      exact hu ((List.append_left_injective k.1 (congrArg Prod.fst he)).symm)
  · rw [prefixOp_off _ _ _ hi,ite_eq_right (fun h => hi h.2)]

def vacuumWeight (q : ℕ) (i : WordIndex q) : ℂ := if i.1 = [] then 1 else 0

def vacuum {q : ℕ} : WordHilbert q →L[ℂ] WordHilbert q :=
  ContinuousLinearMap.id ℂ _ - ∑ a : Fin q, wordMonomial [a] [a]

theorem vacuum_apply {q : ℕ} (x : WordHilbert q) (i : WordIndex q) :
    vacuum x i = vacuumWeight q i * x i := by
  classical
  change (x - (∑ a : Fin q, wordMonomial [a] [a]) x) i = _
  rw [lp.coeFn_sub,sum_apply]
  simp only [Pi.sub_apply,lp.coeFn_sum,Finset.sum_apply]
  rcases i with ⟨w,j⟩
  cases w with
  | nil =>
    have hz (a : Fin q) : wordMonomial [a] [a] x ([],j) = 0 := by
      apply prefixOp_off
      rintro ⟨k,hk⟩
      have hh := congrArg Prod.fst hk
      cases hh
    simp only [hz,Finset.sum_const_zero,sub_zero,vacuumWeight,ite_true,one_mul]
  | cons a w =>
    have hmain : wordMonomial [a] [a] x (a::w,j) = x (a::w,j) := by
      change prefixOp [a] ((prefixOp [a]).adjoint x) (prefixIndex [a] (w,j)) = _
      rw [prefixOp_at,prefix_adjoint_at]
      rfl
    have hother (b : Fin q) (hb : b ≠ a) : wordMonomial [b] [b] x (a::w,j) = 0 := by
      apply prefixOp_off
      rintro ⟨k,hk⟩
      exact hb (List.cons.inj (congrArg Prod.fst hk)).1
    rw [Finset.sum_eq_single a]
    · rw [hmain,sub_self]
      simp only [vacuumWeight,List.cons_ne_nil,ite_false,zero_mul]
    · intro b _ hb
      exact hother b hb
    · intro h
      exact (h (Finset.mem_univ _)).elim

end

end CNNAComparison.HaarGibbs
