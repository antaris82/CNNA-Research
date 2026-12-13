module

public import TreeAnalysis.SupremumScope
public import TreeFoundation.InfiniteRays

@[expose] public section

/-!
# B03.1 – Unterscheidung von Strahlen und die Prinzipien MP, WLPO, LPO

Für ein Alphabet mit entscheidbarer Gleichheit und zwei verschiedenen Buchstaben sind die drei
Entscheidungsfragen über Strahlenpaare genau so stark wie die projektinternen Prinzipien
`TreeR.MarkovPrinciple`, `TreeR.WLPO` und `TreeR.LPO`. Keines der Prinzipien wird vorausgesetzt;
es sind reine Äquivalenzen. `RayDiff r s` ist die positive Unterscheidung `∃ n, r n ≠ s n`.
-/

namespace RayDecision

variable {α : Type}

/-- Positive Unterscheidbarkeit zweier Strahlen. -/
def RayDiff (r s : Ray α) : Prop := ∃ n, r n ≠ s n

/-- Differenztest eines Strahlpaars. -/
def diffTest [DecidableEq α] (r s : Ray α) : TreeN → Bool := fun n => !decide (r n = s n)

theorem diffTest_true_iff [DecidableEq α] (r s : Ray α) (n : TreeN) : diffTest r s n = true ↔ r n ≠ s n := by
  unfold diffTest
  cases h : decide (r n = s n) with
  | true =>
    constructor
    · intro e
      exact absurd e (by decide)
    · intro hne
      exact (hne (of_decide_eq_true h)).elim
  | false =>
    constructor
    · intro _
      exact of_decide_eq_false h
    · intro _
      rfl

theorem diffTest_all_false_iff [DecidableEq α] (r s : Ray α) : (∀ n, diffTest r s n = false) ↔ r = s := by
  constructor
  · intro h
    funext n
    have hn := h n
    unfold diffTest at hn
    cases hd : decide (r n = s n) with
    | true => exact of_decide_eq_true hd
    | false => rw [hd] at hn; exact nomatch hn
  · intro h n
    subst h
    unfold diffTest
    rw [decide_eq_true rfl]
    rfl

theorem diffTest_exists_iff [DecidableEq α] (r s : Ray α) : (∃ n, diffTest r s n = true) ↔ RayDiff r s :=
  ⟨fun ⟨n, h⟩ => ⟨n, (diffTest_true_iff r s n).mp h⟩, fun ⟨n, h⟩ => ⟨n, (diffTest_true_iff r s n).mpr h⟩⟩

/-- Kodierung einer Bool-Folge als Strahl über zwei verschiedene Buchstaben. -/
def boolRay (c₀ c₁ : α) (p : TreeN → Bool) : Ray α := fun n => cond (p n) c₁ c₀

theorem boolRay_ne_iff {c₀ c₁ : α} (h01 : c₀ ≠ c₁) (p : TreeN → Bool) (n : TreeN) :
    boolRay c₀ c₁ p n ≠ c₀ ↔ p n = true := by
  unfold boolRay
  cases p n with
  | true => exact ⟨fun _ => rfl, fun _ e => h01 e.symm⟩
  | false => exact ⟨fun h => (h rfl).elim, fun e => nomatch e⟩

theorem boolRay_eq_const_iff {c₀ c₁ : α} (h01 : c₀ ≠ c₁) (p : TreeN → Bool) :
    boolRay c₀ c₁ p = (fun _ => c₀) ↔ ∀ n, p n = false := by
  constructor
  · intro h n
    cases hp : p n with
    | false => rfl
    | true =>
      have := congrFun h n
      unfold boolRay at this
      rw [hp] at this
      exact (h01 this.symm).elim
  · intro h
    funext n
    unfold boolRay
    rw [h n]
    rfl

/-- **B03.1 (MP)**: Ungleichheit liefert eine Unterscheidungsstelle für alle Strahlenpaare
    genau dann, wenn Markovs Prinzip gilt. -/
theorem ray_ne_diff_iff_markov [DecidableEq α] {c₀ c₁ : α} (h01 : c₀ ≠ c₁) :
    (∀ r s : Ray α, r ≠ s → RayDiff r s) ↔ TreeR.MarkovPrinciple := by
  constructor
  · intro h p hp
    obtain ⟨n, hn⟩ := h (boolRay c₀ c₁ p) (fun _ => c₀) (fun he =>
      hp (fun ⟨m, hm⟩ => by
        have := (boolRay_eq_const_iff h01 p).mp he m
        rw [hm] at this
        exact nomatch this))
    exact ⟨n, (boolRay_ne_iff h01 p n).mp hn⟩
  · intro hM r s hne
    apply (diffTest_exists_iff r s).mp
    apply hM
    intro hno
    apply hne
    apply (diffTest_all_false_iff r s).mp
    intro n
    cases hd : diffTest r s n with
    | false => rfl
    | true => exact (hno ⟨n, hd⟩).elim

/-- **B03.1 (WLPO)**: Gleichheit von Strahlen ist propositional entscheidbar genau unter WLPO. -/
theorem ray_eq_or_ne_iff_wlpo [DecidableEq α] {c₀ c₁ : α} (h01 : c₀ ≠ c₁) :
    (∀ r s : Ray α, r = s ∨ r ≠ s) ↔ TreeR.WLPO := by
  constructor
  · intro h p
    cases h (boolRay c₀ c₁ p) (fun _ => c₀) with
    | inl he => exact Or.inl ((boolRay_eq_const_iff h01 p).mp he)
    | inr hne => exact Or.inr (fun ha => hne ((boolRay_eq_const_iff h01 p).mpr ha))
  · intro hW r s
    cases hW (diffTest r s) with
    | inl ha => exact Or.inl ((diffTest_all_false_iff r s).mp ha)
    | inr hna => exact Or.inr (fun he => hna ((diffTest_all_false_iff r s).mpr he))

/-- **B03.1 (LPO)**: Gleichheit oder positive Unterscheidung für alle Strahlenpaare genau unter LPO. -/
theorem ray_eq_or_diff_iff_lpo [DecidableEq α] {c₀ c₁ : α} (h01 : c₀ ≠ c₁) :
    (∀ r s : Ray α, r = s ∨ RayDiff r s) ↔ TreeR.LPO := by
  constructor
  · intro h p
    cases h (boolRay c₀ c₁ p) (fun _ => c₀) with
    | inl he => exact Or.inr ((boolRay_eq_const_iff h01 p).mp he)
    | inr hd =>
      obtain ⟨n, hn⟩ := hd
      exact Or.inl ⟨n, (boolRay_ne_iff h01 p n).mp hn⟩
  · intro hL r s
    cases hL (diffTest r s) with
    | inl hex => exact Or.inr ((diffTest_exists_iff r s).mp hex)
    | inr ha => exact Or.inl ((diffTest_all_false_iff r s).mp ha)

end RayDecision

end
