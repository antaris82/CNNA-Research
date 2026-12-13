module

public import LocalStar.ResponseGenesisStageRelativeMixing

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23zTripletGoal (A B : Child four → Bool) (n : Child four) : Prop :=
  b23yEffectiveGoal A B n ∧
  (∀ i j : Child four,
    comm (respR B) (respR A) (LV.leaf i) (LV.leaf j) =
      card (K := QStar) four A *
        (b23xInnovation A n i * b23xOldMean A j +
          -(b23xOldMean A i * b23xInnovation A n j))) ∧
  (∀ u w : LV four,
    b23zStageMixed B n u w =
      b23yRate A B *
        (b23yInnovation A n u * b23zStageLong B n w +
          b23zStageLong B n u * b23yInnovation A n w))

theorem b23z_triplet_general
    (A B : Child four → Bool) (n old : Child four)
    (hB : ∀ i, B i = (A i || single n i))
    (hn : A n = false) (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙)
    (hAB : ∀ i, A i = true → B i = true)
    (hBirth : (fun i : Child four => B i && !A i) = single n) :
    b23zTripletGoal A B n := by
  refine ⟨b23y_effective_general A B n old hB hn hOld hCard, ?_, ?_⟩
  · intro i j
    exact b23x_historical_general A B n old hAB hBirth hOld i j
  · intro u w
    exact b23z_mixed_general A B n old hB hn hOld hCard u w

theorem b23z_triplet_stage12 :
    b23zTripletGoal b15Stage1 b15Stage2 q2 := by
  exact b23z_triplet_general b15Stage1 b15Stage2 q2 q1
    (fun _ => rfl) rfl rfl b23y_stage12_count
    b23x_stage12_subset b23x_stage12_birth

theorem b23z_triplet_stage23 :
    b23zTripletGoal b15Stage2 b15Stage3 q3 := by
  exact b23z_triplet_general b15Stage2 b15Stage3 q3 q1
    (fun _ => rfl) rfl rfl b23y_stage23_count
    b23x_stage23_subset b23x_stage23_birth

end PLie
end LocalStar
