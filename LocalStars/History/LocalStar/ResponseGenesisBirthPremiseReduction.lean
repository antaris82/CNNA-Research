module

public import LocalStar.ResponseGenesisStageRelativeTriple

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem r194Birth_card {b : TreeN} (A B : Child b → Bool) (n : Child b)
    (hB : ∀ i, B i = (A i || single n i)) (hn : A n = false) :
    card (K := QStar) b B = card (K := QStar) b A + 𝟙 := by
  have hpoint : ∀ i, ind (K := QStar) (B i) = ind (A i) + delta n 𝟙 i := by
    intro i
    by_cases he : i = n
    · subst i
      rw [hB n, hn, single_self, delta_self, ind_false, zero_add] <;> rfl
    · rw [hB i, single_ne he, delta_ne _ he, add_zero] <;> cases A i <;> rfl
  rw [card_eq_sum, card_eq_sum, sumC_congr hpoint, sumC_add, sumC_delta]

theorem r194Birth_subset {b : TreeN} (A B : Child b → Bool) (n : Child b)
    (hB : ∀ i, B i = (A i || single n i)) : ∀ i, A i = true → B i = true := by
  intro i hi
  rw [hB i,hi] <;> rfl

theorem r194Birth_difference {b : TreeN} (A B : Child b → Bool) (n : Child b)
    (hB : ∀ i, B i = (A i || single n i)) (hn : A n = false) :
    (fun i => B i && !A i) = single n := by
  funext i
  by_cases he : i = n
  · subst i
    rw [hB n, hn, single_self] <;> rfl
  · rw [hB i, single_ne he] <;> cases A i <;> rfl

theorem r194Birth_effective_noCard (A B : Child four → Bool) (n old : Child four)
    (hB : ∀ i, B i = (A i || single n i)) (hn : A n = false) (hOld : A old = true) :
    b23yEffectiveGoal A B n :=
  b23y_effective_general A B n old hB hn hOld (r194Birth_card A B n hB hn)

theorem r194Birth_triplet_minimal (A B : Child four → Bool) (n old : Child four)
    (hB : ∀ i, B i = (A i || single n i)) (hn : A n = false) (hOld : A old = true) :
    b23zTripletGoal A B n :=
  b23z_triplet_general A B n old hB hn hOld (r194Birth_card A B n hB hn)
    (r194Birth_subset A B n hB) (r194Birth_difference A B n hB hn)

end PLie
end LocalStar
