module

public import LocalStar.ResponseGenesisLongitudinalStageCoordinates

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj9_comm_column_zero (X Y : Op four) (v : LV four)
    (hX : ∀ z, X z v = 𝟘) (hY : ∀ z, Y z v = 𝟘)
    (u : LV four) : comm X Y u v = 𝟘 := by
  change sumV four (fun z => X u z * Y z v) +
    -sumV four (fun z => Y u z * X z v) = 𝟘
  rw [sumV_eq_zero (fun z => by rw [hY z, mul_zero]),
    sumV_eq_zero (fun z => by rw [hX z, mul_zero]),
    neg_zero, zero_add]

theorem b23aj9_comm_equal_rows (X Y : Op four)
    (i j v : LV four) (hX : ∀ z, X i z = X j z)
    (hY : ∀ z, Y i z = Y j z) :
    comm X Y i v = comm X Y j v := by
  have hXY : opMul X Y i v = opMul X Y j v :=
    sumV_congr (fun z => by rw [hX z])
  have hYX : opMul Y X i v = opMul Y X j v :=
    sumV_congr (fun z => by rw [hY z])
  change opMul X Y i v + -opMul Y X i v =
    opMul X Y j v + -opMul Y X j v
  rw [hXY, hYX]

theorem b23aj9_birth_equal_old_rows (A B : Child four → Bool)
    (old i j : Child four) (v : LV four)
    (hAB : ∀ l, A l = true → B l = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙)
    (hAi : A i = A j) (hBi : B i = B j) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf i) v =
      comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf j) v := by
  let r : QStar := inv (card (K := QStar) four B) *
    inv (card (K := QStar) four B)
  calc
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf i) v =
        r * wedge (sigR B) (sigR A) (LV.leaf i) v :=
      b23ah_longitudinal_comm_entry A B old hAB hOld hCard _ _
    _ = r * wedge (sigR B) (sigR A) (LV.leaf j) v := by
      exact congrArg (fun x : QStar => r * x) (by
        change ind (B i) * sigR A v +
            -(ind (A i) * sigR B v) =
          ind (B j) * sigR A v +
            -(ind (A j) * sigR B v)
        rw [hAi, hBi])
    _ = comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        (LV.leaf j) v :=
      (b23ah_longitudinal_comm_entry A B old hAB hOld hCard _ _).symm

theorem b23aj9_W23_equal_rows (z : LV four) :
    b23ajW23 (LV.leaf q1) z = b23ajW23 (LV.leaf q2) z := by
  exact b23aj9_birth_equal_old_rows b15Stage2 b15Stage3
    q1 q1 q2 z b23x_stage23_subset rfl b23y_stage23_count rfl rfl

theorem b23aj9_W34_equal_rows (z : LV four) :
    b23ajW34 (LV.leaf q1) z = b23ajW34 (LV.leaf q2) z := by
  exact b23aj9_birth_equal_old_rows b15Stage3 b15Stage4
    q1 q1 q2 z b15_stage3_subset rfl b23v_card_successor rfl rfl

theorem b23aj9_B12_q4_zero (u : LV four) :
    b23aj2B12 u (LV.leaf q4) = 𝟘 := by
  exact b23aj9_comm_column_zero b23ajW12 b23ajW23
    (LV.leaf q4) b23aj_W12_q4_zero b23aj_W23_q4_zero u

theorem b23aj9_B23_equal_rows (v : LV four) :
    b23aj2B23 (LV.leaf q1) v = b23aj2B23 (LV.leaf q2) v := by
  exact b23aj9_comm_equal_rows b23ajW23 b23ajW34
    (LV.leaf q1) (LV.leaf q2) v
    b23aj9_W23_equal_rows b23aj9_W34_equal_rows

theorem b23aj9_F14_B12_zero : b23aj4F14_24 b23aj2B12 = 𝟘 := by
  change b23aj2B12 (LV.leaf q1) (LV.leaf q4) +
    -b23aj2B12 (LV.leaf q2) (LV.leaf q4) = 𝟘
  rw [b23aj9_B12_q4_zero, b23aj9_B12_q4_zero,
    neg_zero, zero_add]

theorem b23aj9_F24_B12_zero : b23aj4F24_34 b23aj2B12 = 𝟘 := by
  change b23aj2B12 (LV.leaf q2) (LV.leaf q4) +
    -b23aj2B12 (LV.leaf q3) (LV.leaf q4) = 𝟘
  rw [b23aj9_B12_q4_zero, b23aj9_B12_q4_zero,
    neg_zero, zero_add]

theorem b23aj9_F13_B23_zero : b23aj4F13_23 b23aj2B23 = 𝟘 := by
  change b23aj2B23 (LV.leaf q1) (LV.leaf q3) +
    -b23aj2B23 (LV.leaf q2) (LV.leaf q3) = 𝟘
  rw [b23aj9_B23_equal_rows, add_neg_cancel]

theorem b23aj9_F14_B23_zero : b23aj4F14_24 b23aj2B23 = 𝟘 := by
  change b23aj2B23 (LV.leaf q1) (LV.leaf q4) +
    -b23aj2B23 (LV.leaf q2) (LV.leaf q4) = 𝟘
  rw [b23aj9_B23_equal_rows, add_neg_cancel]

end PLie
end LocalStar
