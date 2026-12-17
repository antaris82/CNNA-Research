import Bridge.ReflectionNoWord.ActualOrientationObstruction
import Phase3_0212.CR19b74WordParity
import Mathlib.Tactic.Abel
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/CL104RankReflectionNoWord.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.CL104RankReflectionNoWord.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TreeR
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

noncomputable section

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "A" => OmegaHaarAnchorIndex
local notation "V" => RealCore
local notation "R" => omegaHaarCompletion_reflection

private theorem actual_positive_sign (p : N) (a : A) (x : V p) :
        normalSign p a x = -(R p a x : V p) := by
    have htwo : realInput 2 = omegaRealTwo := by
        apply real_injective
        rw [realInput_spec]
        unfold omegaRealTwo
        rw [real_add, real_one]
        norm_num
    change x - (2 : ℝ) • (omegaHaarCompletion_reminimize p a x : V p) =
        -(R p a x : V p)
    unfold omegaHaarCompletion_reflection
    change x - (2 : ℝ) • (omegaHaarCompletion_reminimize p a x : V p) =
        -((omegaHaarCompletion_scale p omegaRealTwo (omegaHaarCompletion_reminimize p a x) : V p) - x)
    rw [← htwo]
    change x - (2 : ℝ) • (omegaHaarCompletion_reminimize p a x : V p) =
        -((2 : ℝ) • (omegaHaarCompletion_reminimize p a x : V p) - x)
    abel

theorem normalized_reverse_word_apply (p : N) (w : List A) (x : V p) :
        ((w.reverse.map (normalSign p)).prod) x =
            (-1 : ℝ) ^ w.length • (p3psWord p w x : V p) := by
    induction w generalizing x with
    | nil => simp only [List.reverse_nil, List.map_nil, List.prod_nil, Module.End.one_apply,
        List.length_nil, pow_zero, one_smul]; rfl
    | cons a w ih =>
        rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
            Module.End.mul_apply, actual_positive_sign, map_neg, ih, List.length_cons, pow_succ,
            _root_.mul_neg, _root_.mul_one, neg_smul]
        rfl

theorem cl104_word_even_iff_length (w : List A) :
        cl104WordEven w = true ↔ Even w.length := by
    induction w with
    | nil => simp [cl104WordEven]
    | cons a w ih =>
        rw [cl104WordEven, List.length_cons, Nat.even_add_one, ← ih]
        cases h : cl104WordEven w <;> simp

theorem actual_cell_reflection_not_primitive_word (p v : N) (b : TreeN)
        (c d : Child (r248Arity b)) (hn : c ≠ d) (i j : TreeN) (s t : TreeR QStar)
        (hu : s*s+t*t = CSR.one) (w : List A) :
        ¬ ∀ x : OmegaHaarNamedEnergyCompletion p,
            p3psWord p w x = ffFoilCellReflect p v b c d i j s t x := by
    intro hw
    have he := (cl104_word_even_iff_length w).mp
        (cl104_cell_reflection_requires_even_word p v b c d i j s t w hw)
    let z : V p := ffFoilCellMixNormal p v b c d i j s t
    have hz : inner ℝ z z = 1 := actual_foil_cell_unit p v b c d hn i j s t hu
    have hne : z ≠ 0 := by
        intro h
        rw [h, inner_zero_right] at hz
        norm_num at hz
    have hd : Even w.reverse.length := by simpa only [List.length_reverse] using he
    apply normalized_word_not_line p w.reverse hd z hne
    apply LinearMap.ext
    intro x
    rw [normalized_reverse_word_apply, he.neg_pow, one_pow, one_smul, hw,
        actual_foil_cell_hyperplane]
    have hnz : ‖z‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq z).symm.trans hz
    change x - (2 * inner ℝ z x) • z = posSign ((ℝ ∙ z).starProjection.toLinearMap) x
    rw [← smul_smul]
    change x - (2 : ℝ) • (inner ℝ z x • z) = x - (2 : ℝ) • (ℝ ∙ z).starProjection x
    rw [Submodule.starProjection_singleton, hnz]
    simp

theorem cl104_first_cell_not_primitive_word (p : N) (g : FFLateralSite)
        (k : Child (r248Arity g.arity)) (hk : k.idx ≠ g.out.idx) (w : List A) :
        ¬ ∀ x : OmegaHaarNamedEnergyCompletion p,
            p3psWord p w x = ffFoilCellReflect p g.node g.arity k g.out o o CSR.zero CSR.one x :=
    actual_cell_reflection_not_primitive_word p g.node g.arity k g.out
        (cl104_k_ne_out g k hk) o o _ _ cl104_zero_one_norm w

theorem cl104_second_cell_not_primitive_word (p : N) (g : FFLateralSite)
        (k : Child (r248Arity g.arity)) (hk : k.idx ≠ g.out.idx) (b : TreeN) (w : List A) :
        ¬ ∀ x : OmegaHaarNamedEnergyCompletion p,
            p3psWord p w x = ffFoilCellReflect p g.node g.arity k g.out o o
                (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1) x :=
    actual_cell_reflection_not_primitive_word p g.node g.arity k g.out
        (cl104_k_ne_out g k hk) o o _ _ (cl104_coord_norm b) w

theorem cl104_three_child_cells_not_primitive_words
        (p : N) (b : TreeN) (w : List A) :
        (¬ ∀ x : OmegaHaarNamedEnergyCompletion p,
            p3psWord p w x = ffFoilCellReflect p cl104WitnessSite.node cl104WitnessSite.arity
                cl104WitnessChild cl104WitnessSite.out o o CSR.zero CSR.one x) ∧
        (¬ ∀ x : OmegaHaarNamedEnergyCompletion p,
            p3psWord p w x = ffFoilCellReflect p cl104WitnessSite.node cl104WitnessSite.arity
                cl104WitnessChild cl104WitnessSite.out o o
                (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1) x) :=
    ⟨cl104_first_cell_not_primitive_word p cl104WitnessSite cl104WitnessChild
        cl104_witness_separate.1 w,
     cl104_second_cell_not_primitive_word p cl104WitnessSite cl104WitnessChild
        cl104_witness_separate.1 b w⟩

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.normalized_reverse_word_apply
#print axioms CNNAComparison.C104Rank.actual_cell_reflection_not_primitive_word
#print axioms CNNAComparison.C104Rank.cl104_first_cell_not_primitive_word
#print axioms CNNAComparison.C104Rank.cl104_second_cell_not_primitive_word

#print axioms CNNAComparison.C104Rank.cl104_three_child_cells_not_primitive_words
