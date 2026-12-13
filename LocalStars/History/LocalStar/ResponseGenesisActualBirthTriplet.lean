module

public import LocalStar.ResponseGenesisStageProjectorMixedEquality

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23aeActualTripletGoal (A B : Child four → Bool) (n : Child four) : Prop :=
  b23yEffectiveGoal A B n ∧
  (∀ i j : Child four,
    comm (respR B) (respR A) (LV.leaf i) (LV.leaf j) =
      card (K := QStar) four A *
        (b23xInnovation A n i * b23xOldMean A j +
          -(b23xOldMean A i * b23xInnovation A n j))) ∧
  (∀ u w : LV four,
    b23aaStageProjectorMixed B n u w =
      b23yRate A B *
        (b23yInnovation A n u * b23zStageLong B n w +
          b23zStageLong B n u * b23yInnovation A n w))

theorem b23ae_actual_triplet_general
    (A B : Child four → Bool) (n old : Child four)
    (hB : ∀ i, B i = (A i || single n i))
    (hn : A n = false) (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙)
    (hAB : ∀ i, A i = true → B i = true)
    (hBirth : (fun i : Child four => B i && !A i) = single n) :
    b23aeActualTripletGoal A B n := by
  have hTriplet : b23zTripletGoal A B n :=
    b23z_triplet_general A B n old hB hn hOld hCard hAB hBirth
  rcases hTriplet with ⟨hEffective, hHistorical, hMixed⟩
  have hBn : B n = true := by
    rw [hB n]
    cases A n with
    | false => exact single_self n
    | true => rfl
  refine ⟨hEffective, hHistorical, ?_⟩
  intro u w
  rw [b23ad_stage_projector_mixed B n hBn]
  exact hMixed u w

theorem b23ae_actual_triplet_stage12 :
    b23aeActualTripletGoal b15Stage1 b15Stage2 q2 := by
  exact b23ae_actual_triplet_general b15Stage1 b15Stage2 q2 q1
    (fun _ => rfl) rfl rfl b23y_stage12_count
    b23x_stage12_subset b23x_stage12_birth

theorem b23ae_actual_triplet_stage23 :
    b23aeActualTripletGoal b15Stage2 b15Stage3 q3 := by
  exact b23ae_actual_triplet_general b15Stage2 b15Stage3 q3 q1
    (fun _ => rfl) rfl rfl b23y_stage23_count
    b23x_stage23_subset b23x_stage23_birth

theorem b23ae_actual_triplet_stage34 :
    b23aeActualTripletGoal b15Stage3 b15Stage4 q4 := by
  exact b23ae_actual_triplet_general b15Stage3 b15Stage4 q4 q1
    (fun _ => rfl) rfl rfl b23v_card_successor
    b15_stage3_subset b15_last_birth

end PLie
end LocalStar
