module

public import LocalStar.ResponseGenesisLieCoefficientUniqueness
public import LocalStar.ResponseFullLieClassification

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b22jFrameAct (X : Op four) (v : Cliff.V4 QStar) : Cliff.V4 QStar :=
  b22FrameRead (act X (b22FrameLift v))

theorem b22j_act_zeroSum {X : Op four}
    (hX : FullLie.DoubleZero X) (v : LV four → QStar) :
    sumV four (act X v) = 𝟘 := by
  change sumV four (fun u => sumV four (fun w => X u w * v w)) = 𝟘
  rw [sumV_swap]
  apply sumV_eq_zero
  intro w
  rw [sumV_mul_right, hX.2 w, zero_mul]

theorem b22j_act_mul (X Y : Op four) (v : LV four → QStar)
    (u : LV four) :
    act (opMul X Y) v u = act X (act Y v) u := by
  change sumV four (fun w =>
      (sumV four (fun x => X u x * Y x w)) * v w) =
    sumV four (fun x => X u x *
      sumV four (fun w => Y x w * v w))
  calc
    sumV four (fun w =>
        (sumV four (fun x => X u x * Y x w)) * v w) =
        sumV four (fun w =>
          sumV four (fun x => (X u x * Y x w) * v w)) := by
      apply sumV_congr
      intro w
      exact (sumV_mul_right (v w) (fun x => X u x * Y x w)).symm
    _ = sumV four (fun x =>
          sumV four (fun w => (X u x * Y x w) * v w)) :=
      sumV_swap _
    _ = sumV four (fun x => X u x *
          sumV four (fun w => Y x w * v w)) := by
      apply sumV_congr
      intro x
      calc
        sumV four (fun w => (X u x * Y x w) * v w) =
            sumV four (fun w => X u x * (Y x w * v w)) :=
          sumV_congr (fun w => mul_assoc _ _ _)
        _ = X u x * sumV four (fun w => Y x w * v w) :=
          sumV_mul_left _ _

theorem b22j_frame_mul (X Y : Op four)
    (hY : FullLie.DoubleZero Y) (v : Cliff.V4 QStar) :
    b22jFrameAct (opMul X Y) v =
      b22jFrameAct X (b22jFrameAct Y v) := by
  unfold b22jFrameAct
  apply congrArg b22FrameRead
  funext u
  calc
    act (opMul X Y) (b22FrameLift v) u =
        act X (act Y (b22FrameLift v)) u :=
      b22j_act_mul X Y (b22FrameLift v) u
    _ = act X
          (b22FrameLift (b22FrameRead (act Y (b22FrameLift v)))) u := by
      apply act_congr_fun X
      intro w
      exact (b22_frame_lift_read _ (b22j_act_zeroSum hY _) w).symm

theorem b22j_frame_singleton (i : Child four) (v : Cliff.V4 QStar) :
    b22jFrameAct (singletonMixed i) v =
      Cliff.actG b21LorentzD1 b21LorentzD2
        b21LorentzD3 b21LorentzD4 (b22ResponseBiv i) v := by
  change b22ActualResponseFrame i v = _
  exact b22_actual_response_biv i v

end PLie
end LocalStar
