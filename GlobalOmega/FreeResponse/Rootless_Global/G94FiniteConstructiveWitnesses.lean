import Foundation.ListSums

open ListOps

/-- Finitely many existentially specified witnesses can be assembled into
    total functions by list induction and a *decidable* key test. There is no
    choice over an infinite family and no Classical.choice dependency. -/
theorem omegaFiniteWitnessFunctions
    {α β γ : Type} [DecidableEq α]
    (keys : List α) (P : α → β → γ → Prop)
    (defaultβ : β) (defaultγ : γ)
    (hexists : ∀ k, InL k keys → ∃ b c, P k b c) :
    ∃ (f : α → β) (g : α → γ),
      ∀ k, InL k keys → P k (f k) (g k) := by
  revert hexists
  induction keys with
  | nil =>
      intro hexists
      exact ⟨fun _ => defaultβ, fun _ => defaultγ, fun _ hk => hk.elim⟩
  | cons head tail ih =>
      intro hexists
      obtain ⟨b, c, hbc⟩ := hexists head (Or.inl rfl)
      obtain ⟨f, g, hf⟩ := ih (fun k hk => hexists k (Or.inr hk))
      refine ⟨(fun k => if k = head then b else f k),
        (fun k => if k = head then c else g k), ?_⟩
      intro k hk
      by_cases heq : k = head
      · subst k
        simp only
        exact hbc
      · have htail : InL k tail := by
          cases hk with
          | inl he => exact (heq he).elim
          | inr h => exact h
        simp only [ite_eq_right heq]
        exact hf k htail
