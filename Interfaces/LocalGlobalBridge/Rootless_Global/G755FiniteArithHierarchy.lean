import Rootless_Global.G754DecidedChoiceExactStrength
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar
namespace Rootless
theorem r33Sigma1_decided (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → Prop)
    (hd : ∀ n j, P n j ∨ ¬ P n j) :
    ∀ n, (∃ j, P n j) ∨ ¬ (∃ j, P n j) := by
  intro n
  cases r31ExistsOrNone_of_lpo_uniqueBinary hl hu (P n) (hd n) with
  | inl h => exact Or.inl h
  | inr h =>
    apply Or.inr
    intro he
    obtain ⟨j,hj⟩ := he
    exact (h j) hj
theorem r33Sigma2_decided (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t, P n j t ∨ ¬ P n j t) :
    ∀ n, (∃ j, ∀ t, P n j t) ∨ ¬ (∃ j, ∀ t, P n j t) := by
  intro n
  have hdj (j : TreeN) :
      (∀ t, P n j t) ∨ ¬ (∀ t, P n j t) :=
    r31ForallOrNot_of_lpo_uniqueBinary hl hu (P n j) (hd n j)
  cases r31ExistsOrNone_of_lpo_uniqueBinary hl hu
      (fun j => ∀ t, P n j t) hdj with
  | inl h => exact Or.inl h
  | inr h =>
    apply Or.inr
    intro he
    obtain ⟨j,hj⟩ := he
    exact (h j) hj
theorem r33Pi2_decided (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t, P n j t ∨ ¬ P n j t) :
    ∀ n, (∀ j, ∃ t, P n j t) ∨ ¬ (∀ j, ∃ t, P n j t) := by
  intro n
  exact r31ForallOrNot_of_lpo_uniqueBinary hl hu
    (fun j => ∃ t, P n j t)
    (fun j => r33Sigma1_decided hl hu (P n) (hd n) j)
theorem r33Sigma3_decided (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t u, P n j t u ∨ ¬ P n j t u) :
    ∀ n, (∃ j, ∀ t, ∃ u, P n j t u) ∨
      ¬ (∃ j, ∀ t, ∃ u, P n j t u) := by
  intro n
  have hdj (j : TreeN) :
      (∀ t, ∃ u, P n j t u) ∨ ¬ (∀ t, ∃ u, P n j t u) :=
    r33Pi2_decided hl hu (P n) (hd n) j
  cases r31ExistsOrNone_of_lpo_uniqueBinary hl hu
      (fun j => ∀ t, ∃ u, P n j t u) hdj with
  | inl h => exact Or.inl h
  | inr h =>
    apply Or.inr
    intro he
    obtain ⟨j,hj⟩ := he
    exact (h j) hj
theorem r33Pi3_decided (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t u, P n j t u ∨ ¬ P n j t u) :
    ∀ n, (∀ j, ∃ t, ∀ u, P n j t u) ∨
      ¬ (∀ j, ∃ t, ∀ u, P n j t u) := by
  intro n
  exact r31ForallOrNot_of_lpo_uniqueBinary hl hu
    (fun j => ∃ t, ∀ u, P n j t u)
    (fun j => r33Sigma2_decided hl hu (P n) (hd n) j)
theorem r33Sigma2_choice (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ k n j t, P k n j t ∨ ¬ P k n j t)
    (he : ∀ k, ∃ n, ∃ j, ∀ t, P k n j t) :
    ∃ f : TreeN → TreeN, ∀ k, ∃ j, ∀ t, P k (f k) j t := by
  exact r31DecidedCountableChoice hu
    (fun k n => ∃ j, ∀ t, P k n j t)
    (fun k n => r33Sigma2_decided hl hu (P k) (hd k) n) he
theorem r33Pi2_choice (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ k n j t, P k n j t ∨ ¬ P k n j t)
    (he : ∀ k, ∃ n, ∀ j, ∃ t, P k n j t) :
    ∃ f : TreeN → TreeN, ∀ k j, ∃ t, P k (f k) j t := by
  obtain ⟨f,hf⟩ := r31DecidedCountableChoice hu
    (fun k n => ∀ j, ∃ t, P k n j t)
    (fun k n => r33Pi2_decided hl hu (P k) (hd k) n) he
  exact ⟨f,fun k j => hf k j⟩
theorem r33Sigma3_choice (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ k n j t u, P k n j t u ∨ ¬ P k n j t u)
    (he : ∀ k, ∃ n, ∃ j, ∀ t, ∃ u, P k n j t u) :
    ∃ f : TreeN → TreeN, ∀ k, ∃ j, ∀ t, ∃ u, P k (f k) j t u := by
  exact r31DecidedCountableChoice hu
    (fun k n => ∃ j, ∀ t, ∃ u, P k n j t u)
    (fun k n => r33Sigma3_decided hl hu (P k) (hd k) n) he
theorem r33Pi3_choice (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ k n j t u, P k n j t u ∨ ¬ P k n j t u)
    (he : ∀ k, ∃ n, ∀ j, ∃ t, ∀ u, P k n j t u) :
    ∃ f : TreeN → TreeN, ∀ k j, ∃ t, ∀ u, P k (f k) j t u := by
  obtain ⟨f,hf⟩ := r31DecidedCountableChoice hu
    (fun k n => ∀ j, ∃ t, ∀ u, P k n j t u)
    (fun k n => r33Pi3_decided hl hu (P k) (hd k) n) he
  exact ⟨f,fun k j => hf k j⟩
theorem r33Sigma2_markov (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → Prop)
    (hd : ∀ n j, P n j ∨ ¬ P n j)
    (hnn : ¬ ¬ (∃ n, ∀ j, P n j)) :
    ∃ n, ∀ j, P n j := by
  cases r33Sigma2_decided hl hu (fun _ n j => P n j)
      (fun _ n j => hd n j) TreeN.zero with
  | inl h => exact h
  | inr h => exact False.elim (hnn h)
end Rootless
end LocalStar
