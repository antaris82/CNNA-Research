import Bridge.ReflectionNoWord.CommonFrontier
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Abel
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/FrontierProduct.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.FrontierProduct.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

noncomputable section

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "A" => OmegaHaarAnchorIndex
local notation "V" => RealCore
local notation "C" => fun b => Child (r248Arity b)

private theorem list_mul_sum_eq_zero {R α : Type*} [Ring R]
        (P : α → R) (a : R) (l : List α) (h : ∀ i ∈ l, a * P i = 0) :
        a * (l.map P).sum = 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
        rw [List.map_cons, List.sum_cons, mul_add, h i List.mem_cons_self,
            ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), _root_.add_zero]

private theorem signed_list_product {X α : Type*} [AddCommGroup X] [Module ℝ X]
        (P : α → X →ₗ[ℝ] X) (l : List α) (hn : l.Nodup)
        (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → P i * P j = 0) :
        (l.map fun i => 1 - (2 : ℝ) • P i).prod = 1 - (2 : ℝ) • (l.map P).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
        rcases List.nodup_cons.mp hn with ⟨ha, hl⟩
        have h₀ : P a * (l.map P).sum = 0 := list_mul_sum_eq_zero P (P a) l
            (fun z hz => h a List.mem_cons_self z (List.mem_cons_of_mem _ hz)
                (fun he => ha (he.symm ▸ hz)))
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
            ih hl (fun u hu v hv => h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))]
        simp only [two_smul, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add, h₀,
            _root_.add_zero, _root_.sub_zero]
        abel

def frontierList (v : N) (b : TreeN) (d : ℕ) : List A :=
    ((wordsOfLen (α := C b) d).toList).map (r249Deep v b b)

def normalSign (p : N) (a : A) : V p →ₗ[ℝ] V p := 1 - (2 : ℝ) • actualCut p a

private theorem frontier_cut_pair_zero (p v : N) (b : TreeN) (d : ℕ)
        (u w : R248Word b) (hu : u ∈ wordsOfLen d) (hw : w ∈ wordsOfLen d) (hne : u ≠ w) :
        actualCut p (r249Deep v b b u) * actualCut p (r249Deep v b b w) = 0 := by
    have hh : heightInt (r249Deep v b b u).root = heightInt (r249Deep v b b w).root := by
        rw [frontier_word_height, frontier_word_height,
            (mem_wordsOfLen _ _).mp hu, (mem_wordsOfLen _ _).mp hw]
    have hroot : (r249Deep v b b u).root ≠ (r249Deep v b b w).root := fun h =>
        hne (omegaSelectedWordNode_injective o v u w h)
    have hheight : omegaHeight o (r249Deep v b b u).root =
            omegaHeight o (r249Deep v b b w).root := by
        apply integer_injective
        rw [height_value_eq, height_value_eq, hh]
    ext x
    exact actual_cut_off_disjoint p _ _ (cl104_equal_height_tail_disjoint _ _ hheight hroot) x

theorem normalized_tail_product (p v : N) (b : TreeN) (d : ℕ) :
        ((frontierList v b d).map (normalSign p)).prod =
            1 - (2 : ℝ) • actualTailAt p v b d := by
    unfold frontierList normalSign actualTailAt
    rw [List.map_map]
    let s := wordsOfLen (α := C b) d
    let P := fun u => actualCut p (r249Deep v b b u)
    change (s.toList.map (fun i => 1 - (2 : ℝ) • P i)).prod =
        1 - (2 : ℝ) • (∑ u ∈ s, P u)
    rw [signed_list_product P _ s.nodup_toList]
    · rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
      simp only [Finset.toList_toFinset]
    · intro u hu w hw hn
      exact frontier_cut_pair_zero p v b d u w (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hw) hn

theorem normalized_original_cut_factor (p v : N) (b : TreeN) (d : ℕ) :
        normalSign p (r249Base v b) =
            ((frontierList v b d).map (normalSign p)).prod * (1 - (2 : ℝ) • actualShallowAt p v b d) := by
    rw [normalized_tail_product]
    exact normalized_letter_frontier_factor p v b d

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.normalized_tail_product
#print axioms CNNAComparison.C104Rank.normalized_original_cut_factor
