import TreeNumbers.FoundationsLedger
import TreeAnalysis.SupremumScope
open TreeN CSR CRing TOField TreeR
namespace ClaudeCheck

/-- The unary triple data are exactly the pairs with numerator different from 0 and from -D. -/
theorem unary_image (A : TreeZ) (D : TreeN) (hD : PathLT TreeN.zero D) :
    (∃ t : TriplePath UnitChild, TriplePath.numer t = A ∧ TriplePath.denom t = D) ↔
      A ≠ 𝟘 ∧ A ≠ -(TreeZ.ofN D) := by
  constructor
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨TriplePath.unary_numer_ne_zero t, fun h => t.ne13 ?_⟩
    have e : TreeN.PairEq (Word.pathSum t.p1) (Word.pathSum t.p2) TreeN.zero (TriplePath.denom t) :=
      TreeZ.mkZ_exact (h.trans (TreeZ.neg_mk (TriplePath.denom t) TreeN.zero))
    have s := TriplePath.denom_spec t
    rw [UnaryTree.pathSum_self, UnaryTree.pathSum_self] at e s
    have e' : t.p1 + TriplePath.denom t = TreeN.zero + t.p2 := e
    rw [TreeN.zero_add, ← s] at e'
    apply TreeN.add_left_cancel (k := TriplePath.denom t)
    rw [TreeN.add_comm _ t.p1, TreeN.add_comm _ t.p3]
    exact e'
  · rintro ⟨h0, h1⟩
    have hA := TreeZ.mkZ_self A
    have g : PathLT A.neg (A.neg + D) := TreeN.lt_add_of_pos hD
    refine ⟨⟨A.pos + D, A.neg + D, A.neg, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro h
      apply h0
      rw [← hA]
      apply TreeZ.mkZ_eq_zero_of
      apply TreeN.add_left_cancel (k := D)
      rw [TreeN.add_comm D, TreeN.add_comm D]
      exact h
    · intro h
      apply h1
      rw [← hA]
      refine (TreeZ.mkZ_sound ?_).trans (TreeZ.neg_mk D TreeN.zero).symm
      show A.pos + D = TreeN.zero + A.neg
      rw [TreeN.zero_add]
      exact h
    · intro h
      rw [h] at g
      exact TreeN.lt_irrefl _ g
    · rw [UnaryTree.pathSum_self, UnaryTree.pathSum_self]
      exact g
    · show TreeZ.mkZ (Word.pathSum (A.pos + D)) (Word.pathSum (A.neg + D)) = A
      rw [UnaryTree.pathSum_self, UnaryTree.pathSum_self]
      refine (TreeZ.mkZ_sound ?_).trans hA
      show A.pos + D + A.neg = A.pos + (A.neg + D)
      rw [TreeN.add_assoc, TreeN.add_comm D]
    · symm
      apply TriplePath.denom_unique
      exact (congrArg (fun x => x + D) (UnaryTree.pathSum_self A.neg)).trans
        (UnaryTree.pathSum_self (A.neg + D)).symm

/-- Unrestricted suprema decide not-P or not-not-P for every proposition P. -/
theorem weak_em_of_unrestrictedLUB {K : Type} [TOField K] (h : UnrestrictedLUB K) (P : Prop) :
    ¬P ∨ ¬¬P :=
  (predicateTwoPoint_lub_iff (K := K) P).mp
    (h (predicateTwoPoint P) ⟨𝟘, Or.inl rfl⟩
      ⟨𝟙, fun x hx => by
        cases hx with
        | inl h0 => rw [h0]; exact le_of_lt zero_lt_one
        | inr h1 => rw [h1.1]; exact le_refl _⟩)
end ClaudeCheck
#print axioms ClaudeCheck.unary_image
#print axioms ClaudeCheck.weak_em_of_unrestrictedLUB
