import Bridge.ReflectionNoWord.RebasedFrontier
import Phase3_0212.CR19b74TailBand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/CommonFrontier.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.CommonFrontier.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "A" => OmegaHaarAnchorIndex
local notation "V" => RealCore

def heightInt (v : N) : ℤ :=
    (IndexPort.count (omegaHeight o v).pos : ℤ) - IndexPort.count (omegaHeight o v).neg

private theorem count_index_count (x : TreeN) : count x = IndexPort.count x := by
    induction x with
    | nil => rfl
    | cons c x ih =>
        change count x + 1 = IndexPort.count x + 1
        rw [ih]

theorem height_value_eq (v : N) :
        integerValue (omegaHeight o v) = (heightInt v : ℝ) := by
    unfold heightInt integerValue
    push_cast
    rw [count_index_count, count_index_count]

private theorem word_depth_count {α : Type} (w : List α) :
        count (Word.depth w) = w.length := by
    induction w with
    | nil => rfl
    | cons j w ih =>
        change count (Word.depth w) + 1 = w.length + 1
        rw [ih]

theorem frontier_word_height (v : N) (b : TreeN) (w : R248Word b) :
        heightInt (r249Deep v b b w).root = heightInt v + w.length := by
    have hh := congrArg integerValue (omegaHeight_descend o v (ArityEmbedding.wordOmega w))
    rw [integer_add, integer_ofN] at hh
    change integerValue (omegaHeight o (r249Deep v b b w).root) =
        integerValue (omegaHeight o v) + (count (Word.depth (ArityEmbedding.wordOmega w)) : ℝ) at hh
    rw [height_value_eq, height_value_eq] at hh
    unfold ArityEmbedding.wordOmega at hh
    rw [ArityEmbedding.depth_mapWord, word_depth_count] at hh
    exact_mod_cast hh

def commonHeight (w : List A) : ℤ :=
    1 + w.foldr (fun a h => max (heightInt a.root) h) 0

def frontierDepth (h : ℤ) (a : A) : ℕ := (h - heightInt a.root).toNat

theorem root_lt_common_height (w : List A) (a : A) (ha : a ∈ w) :
        heightInt a.root < commonHeight w := by
    have hb : heightInt a.root ≤ w.foldr (fun a h => max (heightInt a.root) h) 0 := by
        induction w with
        | nil => cases ha
        | cons d w ih =>
            rw [List.foldr_cons]
            rcases List.mem_cons.mp ha with h | h
            · subst d; exact le_max_left _ _
            · exact (ih h).trans (le_max_right _ _)
    change heightInt a.root < 1 + w.foldr (fun a h => max (heightInt a.root) h) 0
    omega

theorem frontier_depth_positive (w : List A) (a : A) (ha : a ∈ w) :
        0 < frontierDepth (commonHeight w) a := by
    have hh := root_lt_common_height w a ha
    unfold frontierDepth
    omega

theorem frontier_at_common_height (w : List A) (a : A) (ha : a ∈ w)
        (π : R248Word a.b) (hp : π.length = frontierDepth (commonHeight w) a) :
        heightInt (r249Deep a.root a.b a.b π).root = commonHeight w := by
    have hh := root_lt_common_height w a ha
    rw [frontier_word_height, hp]
    unfold frontierDepth
    omega

theorem actual_cuts_same_height_commute (p : N) (a d : A)
        (h : heightInt a.root = heightInt d.root) :
        Commute (actualCut p a) (actualCut p d) := by
    have hh : omegaHeight o a.root = omegaHeight o d.root := by
        apply integer_injective
        rw [height_value_eq, height_value_eq, h]
    show actualCut p a * actualCut p d = actualCut p d * actualCut p a
    ext x
    change actualCut p a (actualCut p d x) = actualCut p d (actualCut p a x)
    by_cases hr : a.root = d.root
    · rcases TreeN.le_or_lt a.b d.b with hl | hl
      · have hle : OmegaHaarAnchorLE a d := ⟨hl, hr.symm ▸ OmegaSelectedWordReach.origin⟩
        exact (omegaHaarCompletion_reminimize_nested_down p a d hle x).trans
            (actual_cut_on_nested p a d hle x).symm
      · have hle : OmegaHaarAnchorLE d a := ⟨TreeN.le_of_lt hl, hr ▸ OmegaSelectedWordReach.origin⟩
        exact (actual_cut_on_nested p d a hle x).trans
            (omegaHaarCompletion_reminimize_nested_down p d a hle x).symm
    · exact (actual_cut_off_disjoint p a d (cl104_equal_height_tail_disjoint a d hh hr) x).trans
          (actual_cut_off_disjoint p d a (cl104_equal_height_tail_disjoint d a hh.symm (Ne.symm hr)) x).symm

theorem actual_frontier_pair_commute (p : N) (w : List A) (a d : A) (ha : a ∈ w) (hd : d ∈ w)
        (π : R248Word a.b) (ρ : R248Word d.b)
        (hp : π.length = frontierDepth (commonHeight w) a)
        (hr : ρ.length = frontierDepth (commonHeight w) d) :
        Commute (actualCut p (r249Deep a.root a.b a.b π))
            (actualCut p (r249Deep d.root d.b d.b ρ)) :=
    actual_cuts_same_height_commute p _ _
        ((frontier_at_common_height w a ha π hp).trans (frontier_at_common_height w d hd ρ hr).symm)

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.frontier_word_height
#print axioms CNNAComparison.C104Rank.frontier_depth_positive
#print axioms CNNAComparison.C104Rank.frontier_at_common_height
#print axioms CNNAComparison.C104Rank.actual_cuts_same_height_commute
#print axioms CNNAComparison.C104Rank.actual_frontier_pair_commute
