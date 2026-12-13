module

public import LocalStar.ResponseGenesisLongitudinalTriangularCriterion

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj5_comm_equal_old_rows (A B : Child four → Bool)
    (old i j z : Child four)
    (hAB : ∀ l, A l = true → B l = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙)
    (hAi : A i = A j) (hBi : B i = B j) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf i) (LV.leaf z) =
      comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf j) (LV.leaf z) := by
  let r : QStar := inv (card (K := QStar) four B) *
    inv (card (K := QStar) four B)
  calc
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf i) (LV.leaf z) =
        r * wedge (sigR B) (sigR A) (LV.leaf i) (LV.leaf z) :=
      b23ah_longitudinal_comm_entry A B old hAB hOld hCard _ _
    _ = r * wedge (sigR B) (sigR A) (LV.leaf j) (LV.leaf z) := by
      exact congrArg (fun x : QStar => r * x) (by
        change ind (B i) * ind (A z) +
            -(ind (A i) * ind (B z)) =
          ind (B j) * ind (A z) +
            -(ind (A j) * ind (B z))
        rw [hAi, hBi])
    _ = comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf j) (LV.leaf z) :=
      (b23ah_longitudinal_comm_entry A B old hAB hOld hCard _ _).symm

theorem b23aj5_W23_q1q3_eq_q2q3 :
    b23ajW23 (LV.leaf q1) (LV.leaf q3) =
      b23ajW23 (LV.leaf q2) (LV.leaf q3) := by
  exact b23aj5_comm_equal_old_rows b15Stage2 b15Stage3
    q1 q1 q2 q3 b23x_stage23_subset rfl b23y_stage23_count rfl rfl

theorem b23aj5_W34_q1q3_eq_q2q3 :
    b23ajW34 (LV.leaf q1) (LV.leaf q3) =
      b23ajW34 (LV.leaf q2) (LV.leaf q3) := by
  exact b23aj5_comm_equal_old_rows b15Stage3 b15Stage4
    q1 q1 q2 q3 b15_stage3_subset rfl b23v_card_successor rfl rfl

theorem b23aj5_W34_q1q4_eq_q2q4 :
    b23ajW34 (LV.leaf q1) (LV.leaf q4) =
      b23ajW34 (LV.leaf q2) (LV.leaf q4) := by
  exact b23aj5_comm_equal_old_rows b15Stage3 b15Stage4
    q1 q1 q2 q4 b15_stage3_subset rfl b23v_card_successor rfl rfl

theorem b23aj5_W34_q2q4_eq_q3q4 :
    b23ajW34 (LV.leaf q2) (LV.leaf q4) =
      b23ajW34 (LV.leaf q3) (LV.leaf q4) := by
  exact b23aj5_comm_equal_old_rows b15Stage3 b15Stage4
    q1 q2 q3 q4 b15_stage3_subset rfl b23v_card_successor rfl rfl

theorem b23aj5_F13_W12_zero : b23aj4F13_23 b23ajW12 = 𝟘 := by
  change b23ajW12 (LV.leaf q1) (LV.leaf q3) +
    -b23ajW12 (LV.leaf q2) (LV.leaf q3) = 𝟘
  rw [b23aj_W12_q3_zero (LV.leaf q1),
    b23aj_W12_q3_zero (LV.leaf q2), neg_zero, zero_add]

theorem b23aj5_F13_W23_zero : b23aj4F13_23 b23ajW23 = 𝟘 := by
  change b23ajW23 (LV.leaf q1) (LV.leaf q3) +
    -b23ajW23 (LV.leaf q2) (LV.leaf q3) = 𝟘
  rw [b23aj5_W23_q1q3_eq_q2q3, add_neg_cancel]

theorem b23aj5_F13_W34_zero : b23aj4F13_23 b23ajW34 = 𝟘 := by
  change b23ajW34 (LV.leaf q1) (LV.leaf q3) +
    -b23ajW34 (LV.leaf q2) (LV.leaf q3) = 𝟘
  rw [b23aj5_W34_q1q3_eq_q2q3, add_neg_cancel]

theorem b23aj5_F14_W12_zero : b23aj4F14_24 b23ajW12 = 𝟘 := by
  change b23ajW12 (LV.leaf q1) (LV.leaf q4) +
    -b23ajW12 (LV.leaf q2) (LV.leaf q4) = 𝟘
  rw [b23aj_W12_q4_zero (LV.leaf q1),
    b23aj_W12_q4_zero (LV.leaf q2), neg_zero, zero_add]

theorem b23aj5_F14_W23_zero : b23aj4F14_24 b23ajW23 = 𝟘 := by
  change b23ajW23 (LV.leaf q1) (LV.leaf q4) +
    -b23ajW23 (LV.leaf q2) (LV.leaf q4) = 𝟘
  rw [b23aj_W23_q4_zero (LV.leaf q1),
    b23aj_W23_q4_zero (LV.leaf q2), neg_zero, zero_add]

theorem b23aj5_F14_W34_zero : b23aj4F14_24 b23ajW34 = 𝟘 := by
  change b23ajW34 (LV.leaf q1) (LV.leaf q4) +
    -b23ajW34 (LV.leaf q2) (LV.leaf q4) = 𝟘
  rw [b23aj5_W34_q1q4_eq_q2q4, add_neg_cancel]

theorem b23aj5_F24_W12_zero : b23aj4F24_34 b23ajW12 = 𝟘 := by
  change b23ajW12 (LV.leaf q2) (LV.leaf q4) +
    -b23ajW12 (LV.leaf q3) (LV.leaf q4) = 𝟘
  rw [b23aj_W12_q4_zero (LV.leaf q2),
    b23aj_W12_q4_zero (LV.leaf q3), neg_zero, zero_add]

theorem b23aj5_F24_W23_zero : b23aj4F24_34 b23ajW23 = 𝟘 := by
  change b23ajW23 (LV.leaf q2) (LV.leaf q4) +
    -b23ajW23 (LV.leaf q3) (LV.leaf q4) = 𝟘
  rw [b23aj_W23_q4_zero (LV.leaf q2),
    b23aj_W23_q4_zero (LV.leaf q3), neg_zero, zero_add]

theorem b23aj5_F24_W34_zero : b23aj4F24_34 b23ajW34 = 𝟘 := by
  change b23ajW34 (LV.leaf q2) (LV.leaf q4) +
    -b23ajW34 (LV.leaf q3) (LV.leaf q4) = 𝟘
  rw [b23aj5_W34_q2q4_eq_q3q4, add_neg_cancel]

end PLie
end LocalStar
