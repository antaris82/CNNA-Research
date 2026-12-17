import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Bridge.ReflectionNoWord.ShallowDimension
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/FiniteFrontier.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.FiniteFrontier.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

namespace CNNAComparison.C104Rank

variable {α : Type*} [Fintype α] [DecidableEq α]

def wordsOfLen : ℕ → Finset (List α)
    | 0 => {[]}
    | d + 1 => (Finset.univ ×ˢ wordsOfLen d).map
        ⟨fun i => i.1 :: i.2, fun _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

omit [DecidableEq α] in
theorem mem_wordsOfLen (d : ℕ) (w : List α) :
        w ∈ wordsOfLen d ↔ w.length = d := by
    induction d generalizing w with
    | zero => simp [wordsOfLen]
    | succ d ih =>
        cases w with
        | nil => simp [wordsOfLen]
        | cons a w =>
            simp only [wordsOfLen, Finset.mem_map, List.length_cons, Nat.succ.injEq]
            constructor
            · rintro ⟨⟨j,u⟩, hu, he⟩
              have hh := (List.cons.inj he).2
              exact (ih w).mp (hh ▸ (Finset.mem_product.mp hu).2)
            · intro h
              exact ⟨(a,w), Finset.mem_product.mpr ⟨Finset.mem_univ _, (ih w).mpr h⟩, rfl⟩

omit [DecidableEq α] in
theorem card_wordsOfLen (d : ℕ) :
        (wordsOfLen (α := α) d).card = Fintype.card α ^ d := by
    induction d with
    | zero => simp [wordsOfLen]
    | succ d ih =>
        rw [wordsOfLen, Finset.card_map, Finset.card_product, Finset.card_univ, ih, pow_succ, Nat.mul_comm]

def wordsBefore : ℕ → Finset (List α)
    | 0 => ∅
    | d + 1 => wordsOfLen d ∪ wordsBefore d

theorem mem_wordsBefore (d : ℕ) (w : List α) :
        w ∈ wordsBefore d ↔ w.length < d := by
    induction d with
    | zero => simp [wordsBefore]
    | succ d ih =>
        rw [wordsBefore, Finset.mem_union, mem_wordsOfLen, ih]
        omega

theorem card_wordsBefore_mul (d : ℕ) :
        (wordsBefore (α := α) d).card * (Fintype.card α - 1) =
            C104Orientation.shallowDimension (Fintype.card α) d := by
    induction d with
    | zero => simp [wordsBefore, C104Orientation.shallowDimension]
    | succ d ih =>
        have hd : Disjoint (wordsOfLen (α := α) d) (wordsBefore d) := by
            refine Finset.disjoint_left.mpr ?_
            intro w hw hw'
            rw [mem_wordsOfLen] at hw
            rw [mem_wordsBefore] at hw'
            omega
        rw [wordsBefore, Finset.card_union_of_disjoint hd, Nat.add_mul, ih, card_wordsOfLen,
            C104Orientation.shallowDimension]
        exact Nat.add_comm _ _

omit [DecidableEq α] in
theorem unique_suffix_at_height (d : ℕ) (w : List α) (h : d ≤ w.length) :
        ∃ π ∈ wordsOfLen d, ∀ z ∈ wordsOfLen d,
            (∃ u : List α, w = u ++ z) ↔ z = π := by
    let π := w.drop (w.length - d)
    have hπ : π ∈ wordsOfLen d := (mem_wordsOfLen _ _).mpr (by
        dsimp only [π]
        rw [List.length_drop]
        omega)
    refine ⟨π, hπ, fun z hz => ?_⟩
    constructor
    · rintro ⟨u, he⟩
      have hz := (mem_wordsOfLen _ _).mp hz
      have hd : (u ++ z).length - d = u.length := by rw [List.length_append]; omega
      change z = w.drop (w.length - d)
      rw [he, hd, List.drop_left]
    · intro he
      subst z
      exact ⟨w.take (w.length - d), (List.take_append_drop _ _).symm⟩

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.mem_wordsOfLen
#print axioms CNNAComparison.C104Rank.mem_wordsBefore
#print axioms CNNAComparison.C104Rank.card_wordsBefore_mul
#print axioms CNNAComparison.C104Rank.unique_suffix_at_height
