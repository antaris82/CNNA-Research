import TreeAnalysis.SupremumScope

open CSR CRing TField TOField

namespace TreeR

variable {K : Type} [TOField K]

def predicateTwoPoint (P : Prop) (x : TreeR K) : Prop :=
  x = 𝟘 ∨ (x = 𝟙 ∧ P)

private theorem predicateTwoPoint_bound (P : Prop) :
    IsUpperBound (predicateTwoPoint (K := K) P) 𝟙 := by
  intro x hx
  rcases hx with h | ⟨h, _⟩
  · rw [h]
    exact le_of_lt zero_lt_one
  · rw [h]
    exact le_refl _

private theorem predicateTwoPoint_zero_bound {P : Prop} (hn : ¬ P) :
    IsUpperBound (predicateTwoPoint (K := K) P) 𝟘 := by
  intro x hx
  rcases hx with h | ⟨_, hp⟩
  · rw [h]
    exact le_refl _
  · exact False.elim (hn hp)

theorem predicateTwoPoint_lub_iff (P : Prop) :
    (∃ y : TreeR K, IsLUB (predicateTwoPoint P) y) ↔ (¬ P ∨ ¬¬ P) := by
  constructor
  · rintro ⟨y, hy⟩
    cases lt_cotrans y (ofQ_eps_succ_lt (K := K) (TreeN.succ TreeN.zero)) with
    | inl hlow =>
      apply Or.inr
      intro hn
      have hy0 := hy.2 𝟘 (predicateTwoPoint_zero_bound hn)
      exact lt_irrefl _ (lt_trans (zero_lt_ofQ_eps _) (lt_of_lt_of_le hlow hy0))
    | inr hhigh =>
      apply Or.inl
      intro hp
      have h := lt_of_le_of_lt (hy.1 𝟙 (Or.inr ⟨rfl, hp⟩)) hhigh
      rw [← ofQ_one] at h
      exact TOField.not_lt_of_le (eps_le_one (K := K) _) (lt_of_ofQ_lt h)
  · intro hm
    cases hm with
    | inl hn =>
      exact ⟨𝟘, predicateTwoPoint_zero_bound hn, fun z hz => hz 𝟘 (Or.inl rfl)⟩
    | inr hnn =>
      refine ⟨𝟙, predicateTwoPoint_bound P, ?_⟩
      intro z hz
      apply le_of_not_lt
      intro hz1
      exact hnn (fun hp => not_lt_of_le (hz 𝟙 (Or.inr ⟨rfl, hp⟩)) hz1)

theorem predicateTwoPoint_data_iff (P : Prop) :
    Nonempty (SupData (predicateTwoPoint (K := K) P)) ↔ (P ∨ ¬ P) := by
  constructor
  · rintro ⟨D⟩
    let k := TreeN.succ TreeN.zero
    rcases D.mem k with h | ⟨_, hp⟩
    · apply Or.inr
      intro hp
      have h1 := le_trans (D.upper k 𝟙 (Or.inr ⟨rfl, hp⟩)) (D.approx k)
      rw [h, zero_add, ← ofQ_one] at h1
      exact TOField.not_lt_of_le (le_of_ofQ_le h1) (by
        change eps (K := K) (TreeN.succ TreeN.zero) < 𝟙
        rw [← eps_zero (K := K)]
        exact eps_succ_lt _)
    · exact Or.inl hp
  · intro hem
    cases hem with
    | inl hp =>
      refine ⟨⟨fun _ => 𝟙, fun _ => 𝟙, fun _ => Or.inr ⟨rfl, hp⟩, ?_, ?_⟩⟩
      · intro _ x hx
        rw [ofQ_one]
        exact predicateTwoPoint_bound P x hx
      · intro k
        rw [ofQ_one]
        exact (rclose_self (𝟙 : TreeR K) (eps k) (eps_nonneg _)).1
    | inr hn =>
      refine ⟨⟨fun _ => 𝟘, fun _ => 𝟘, fun _ => Or.inl rfl, ?_, ?_⟩⟩
      · intro _ x hx
        rw [ofQ_zero]
        exact predicateTwoPoint_zero_bound hn x hx
      · intro k
        rw [ofQ_zero]
        exact (rclose_self (𝟘 : TreeR K) (eps k) (eps_nonneg _)).1

end TreeR
