import Phase3_0054.NamedFiniteBudget

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "B" => p3bdListBudget o b x ρ
local notation "L" => p3bdEdgeBudget o b x ρ

theorem p3bh_dedup_budget (F : List (OmegaOrientedEdge TreeN.zero)) :
    (B (LocalStar.FTree.dedupL F)).1 ≤ (B F).1 ∧ TreeN.PathLE (B (LocalStar.FTree.dedupL F)).2 (B F).2 := by
  induction F with
  | nil => exact ⟨TOField.le_refl _,TreeN.le_refl _⟩
  | cons e F ih =>
    unfold LocalStar.FTree.dedupL
    cases h : memB e F with
    | true =>
      change (B (LocalStar.FTree.dedupL F)).1 ≤ (L e).1+(B F).1 ∧
        TreeN.PathLE (B (LocalStar.FTree.dedupL F)).2 (TreeN.maxN (L e).2 (B F).2)
      have hp := TOField.add_le_add_right (B F).1 (p3bd_edge_budget o b x ρ e).1
      rw [zero_add] at hp
      exact ⟨TOField.le_trans ih.1 hp,TreeN.le_trans ih.2 (TreeN.le_maxN_right _ _)⟩
    | false =>
      change (L e).1+(B (LocalStar.FTree.dedupL F)).1 ≤ (L e).1+(B F).1 ∧
        TreeN.PathLE (TreeN.maxN (L e).2 (B (LocalStar.FTree.dedupL F)).2) (TreeN.maxN (L e).2 (B F).2)
      exact ⟨TOField.add_le_add_left _ ih.1,TreeN.maxN_le
        (TreeN.le_maxN_left _ _) (TreeN.le_trans ih.2 (TreeN.le_maxN_right _ _))⟩

theorem p3bh_finite_budget_bound (F : List (OmegaOrientedEdge TreeN.zero))
    (X : H) (hX : r178FiniteSupported o F X) (M : QStar) (hM : E X X ≤ TreeR.ofQ M) :
    ∀ n, TreeN.PathLE (B F).2 n → E (U n) X*E (U n) X ≤ TreeR.ofQ (M*(B F).1)*TreeR.ofQ (p3fIncrementQ b (x::ρ) n) := by
  intro n hn
  let G := LocalStar.FTree.dedupL F
  have hG : NodupL G := LocalStar.FTree.nodup_dedupL F
  have hXG : r178FiniteSupported o G X := by
    intro e he
    exact hX e (fun h => he ((LocalStar.FTree.mem_dedupL F e).mpr h))
  have hb := p3bh_dedup_budget o b x ρ F
  have h := p3bd_finite_budget_bound o b x ρ G hG X hXG M hM n (TreeN.le_trans hb.2 hn)
  have hMp : 𝟘 ≤ M := TreeR.le_of_ofQ_le (by
    rw [TreeR.ofQ_zero]
    exact TreeR.le_trans (omegaHaarCompletion_pair_nonneg o X) hM)
  have hK := TOField.mul_le_mul_of_nonneg_left hMp hb.1
  have hh := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.ofQ_le_ofQ (TOField.le_of_lt (p3f_incrementQ_pos b x ρ n))) (TreeR.ofQ_le_ofQ hK)
  rw [mul_comm (TreeR.ofQ (p3fIncrementQ b (x::ρ) n)) (TreeR.ofQ (M*(B G).1)),
    mul_comm (TreeR.ofQ (p3fIncrementQ b (x::ρ) n)) (TreeR.ofQ (M*(B F).1))] at hh
  exact TreeR.le_trans h hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bh_dedup_budget
#print axioms LocalStar.Rootless.p3bh_finite_budget_bound
