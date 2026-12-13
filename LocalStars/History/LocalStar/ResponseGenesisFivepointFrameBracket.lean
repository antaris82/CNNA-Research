module

public import LocalStar.ResponseGenesisFivepointFrameFaithfulness
public import LocalStar.ResponseGenesisActualLieRotations
public import LocalStar.ResponseLorentzB13UnitObstruction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b22l_lift_add (v w : Cliff.V4 QStar) (u : LV four) :
    b22FrameLift (Cliff.addV4 v w) u =
      b22FrameLift v u + b22FrameLift w u := by
  change sumC four (fun i =>
    b22FrameCoeffs (Cliff.addV4 v w) i * b13xBasis i u) =
    sumC four (fun i => b22FrameCoeffs v i * b13xBasis i u) +
      sumC four (fun i => b22FrameCoeffs w i * b13xBasis i u)
  rw [← sumC_add]
  apply sumC_congr
  intro i
  have hi : b22FrameCoeffs (Cliff.addV4 v w) i =
      b22FrameCoeffs v i + b22FrameCoeffs w i := by
    rcases four_cases i with h | h | h | h
    · subst i; rfl
    · subst i; rfl
    · subst i; rfl
    · subst i; rfl
  rw [hi, right_distrib]

theorem b22l_lift_neg (v : Cliff.V4 QStar) (u : LV four) :
    b22FrameLift (Cliff.negV4 v) u = -b22FrameLift v u := by
  change sumC four (fun i =>
    b22FrameCoeffs (Cliff.negV4 v) i * b13xBasis i u) =
    -sumC four (fun i => b22FrameCoeffs v i * b13xBasis i u)
  rw [← sumC_neg]
  apply sumC_congr
  intro i
  have hi : b22FrameCoeffs (Cliff.negV4 v) i =
      -b22FrameCoeffs v i := by
    rcases four_cases i with h | h | h | h
    · subst i; rfl
    · subst i; rfl
    · subst i; rfl
    · subst i; rfl
  rw [hi, neg_mul]

theorem b22l_read_add_zeroSum (f g : LV four → QStar)
    (hf : sumV four f = 𝟘) (hg : sumV four g = 𝟘) :
    b22FrameRead (fun u => f u + g u) =
      Cliff.addV4 (b22FrameRead f) (b22FrameRead g) := by
  have hsum : sumV four (fun u => f u + g u) = 𝟘 := by
    rw [sumV_add, hf, hg, add_zero]
  have hLift :
      b22FrameLift (b22FrameRead (fun u => f u + g u)) =
        b22FrameLift (Cliff.addV4 (b22FrameRead f) (b22FrameRead g)) := by
    funext u
    calc
      b22FrameLift (b22FrameRead (fun u => f u + g u)) u =
          f u + g u := b22_frame_lift_read _ hsum u
      _ = b22FrameLift (b22FrameRead f) u +
          b22FrameLift (b22FrameRead g) u := by
            rw [b22_frame_lift_read f hf u, b22_frame_lift_read g hg u]
      _ = b22FrameLift
          (Cliff.addV4 (b22FrameRead f) (b22FrameRead g)) u :=
          (b22l_lift_add _ _ u).symm
  calc
    b22FrameRead (fun u => f u + g u) =
        b22FrameRead (b22FrameLift (b22FrameRead (fun u => f u + g u))) :=
      (b22_frame_read_lift _).symm
    _ = b22FrameRead
        (b22FrameLift (Cliff.addV4 (b22FrameRead f) (b22FrameRead g))) := by
      rw [hLift]
    _ = Cliff.addV4 (b22FrameRead f) (b22FrameRead g) :=
      b22_frame_read_lift _

theorem b22l_read_neg_zeroSum (f : LV four → QStar)
    (hf : sumV four f = 𝟘) :
    b22FrameRead (fun u => -f u) = Cliff.negV4 (b22FrameRead f) := by
  have hsum : sumV four (fun u => -f u) = 𝟘 := by
    rw [sumV_neg, hf, neg_zero]
  have hLift : b22FrameLift (b22FrameRead (fun u => -f u)) =
      b22FrameLift (Cliff.negV4 (b22FrameRead f)) := by
    funext u
    calc
      b22FrameLift (b22FrameRead (fun u => -f u)) u =
          -f u := b22_frame_lift_read _ hsum u
      _ = -b22FrameLift (b22FrameRead f) u := by
        rw [b22_frame_lift_read f hf u]
      _ = b22FrameLift (Cliff.negV4 (b22FrameRead f)) u :=
          (b22l_lift_neg _ u).symm
  calc
    b22FrameRead (fun u => -f u) =
        b22FrameRead (b22FrameLift (b22FrameRead (fun u => -f u))) :=
      (b22_frame_read_lift _).symm
    _ = b22FrameRead (b22FrameLift (Cliff.negV4 (b22FrameRead f))) := by
      rw [hLift]
    _ = Cliff.negV4 (b22FrameRead f) := b22_frame_read_lift _

theorem b22l_act_sub (X Y : Op four) (f : LV four → QStar)
    (u : LV four) :
    act (opSub X Y) f u = act X f u + -act Y f u := by
  change sumV four (fun w => (X u w + -Y u w) * f w) =
    sumV four (fun w => X u w * f w) +
      -sumV four (fun w => Y u w * f w)
  rw [← sumV_sub]
  apply sumV_congr
  intro w
  rw [right_distrib, neg_mul]

theorem b22l_frame_sub (X Y : Op four)
    (hX : FullLie.DoubleZero X) (hY : FullLie.DoubleZero Y)
    (v : Cliff.V4 QStar) :
    b22jFrameAct (opSub X Y) v =
      Cliff.addV4 (b22jFrameAct X v)
        (Cliff.negV4 (b22jFrameAct Y v)) := by
  have hXz : sumV four (act X (b22FrameLift v)) = 𝟘 :=
    b22j_act_zeroSum hX _
  have hYz : sumV four (act Y (b22FrameLift v)) = 𝟘 :=
    b22j_act_zeroSum hY _
  have hneg : sumV four (fun u => -act Y (b22FrameLift v) u) = 𝟘 := by
    rw [sumV_neg, hYz, neg_zero]
  unfold b22jFrameAct
  calc
    b22FrameRead (act (opSub X Y) (b22FrameLift v)) =
        b22FrameRead (fun u =>
          act X (b22FrameLift v) u + -act Y (b22FrameLift v) u) := by
      apply congrArg b22FrameRead
      funext u
      exact b22l_act_sub X Y _ u
    _ = Cliff.addV4 (b22FrameRead (act X (b22FrameLift v)))
        (b22FrameRead (fun u => -act Y (b22FrameLift v) u)) :=
      b22l_read_add_zeroSum _ _ hXz hneg
    _ = Cliff.addV4 (b22FrameRead (act X (b22FrameLift v)))
        (Cliff.negV4 (b22FrameRead (act Y (b22FrameLift v)))) := by
      rw [b22l_read_neg_zeroSum _ hYz]

theorem b22l_frame_comm (X Y : Op four)
    (hX : FullLie.DoubleZero X) (hY : FullLie.DoubleZero Y)
    (v : Cliff.V4 QStar) :
    b22jFrameAct (comm X Y) v =
      Cliff.addV4 (b22jFrameAct X (b22jFrameAct Y v))
        (Cliff.negV4 (b22jFrameAct Y (b22jFrameAct X v))) := by
  calc
    b22jFrameAct (comm X Y) v =
        b22jFrameAct (opSub (opMul X Y) (opMul Y X)) v := rfl
    _ = Cliff.addV4 (b22jFrameAct (opMul X Y) v)
          (Cliff.negV4 (b22jFrameAct (opMul Y X) v)) :=
      b22l_frame_sub _ _
        (FullLie.doubleZero_mul hX hY)
        (FullLie.doubleZero_mul hY hX) v
    _ = Cliff.addV4 (b22jFrameAct X (b22jFrameAct Y v))
          (Cliff.negV4 (b22jFrameAct Y (b22jFrameAct X v))) := by
      rw [b22j_frame_mul X Y hY v, b22j_frame_mul Y X hX v]

theorem b22l_actual_comm_clifford (i j : Child four)
    (v : Cliff.V4 QStar) :
    b22jFrameAct (comm (singletonMixed i) (singletonMixed j)) v =
      Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
        (Cliff.bbrG b21LorentzD1 b21LorentzD2
          b21LorentzD3 b21LorentzD4
          (b22ResponseBiv i) (b22ResponseBiv j)) v := by
  calc
    b22jFrameAct (comm (singletonMixed i) (singletonMixed j)) v =
        b22gFrameBracket i j v := by
      exact b22l_frame_comm _ _
        (b13u_mixed_doubleZero i) (b13u_mixed_doubleZero j) v
    _ = _ := b22g_actual_frame_bracket i j v

end PLie
end LocalStar
