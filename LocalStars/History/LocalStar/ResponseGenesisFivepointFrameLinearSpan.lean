module

public import LocalStar.ResponseGenesisFivepointFrameBracket

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b22m_lift_smul (c : QStar) (v : Cliff.V4 QStar) (u : LV four) :
    b22FrameLift (Cliff.smulV4 c v) u = c * b22FrameLift v u := by
  change sumC four (fun i =>
      b22FrameCoeffs (Cliff.smulV4 c v) i * b13xBasis i u) =
    c * sumC four (fun i => b22FrameCoeffs v i * b13xBasis i u)
  rw [← sumC_mul_left]
  apply sumC_congr
  intro i
  have hi : b22FrameCoeffs (Cliff.smulV4 c v) i =
      c * b22FrameCoeffs v i := by
    rcases four_cases i with h | h | h | h
    · subst i; rfl
    · subst i; rfl
    · subst i; rfl
    · subst i; rfl
  rw [hi, mul_assoc]

theorem b22m_read_smul_zeroSum (c : QStar) (f : LV four → QStar)
    (hf : sumV four f = 𝟘) :
    b22FrameRead (fun u => c * f u) =
      Cliff.smulV4 c (b22FrameRead f) := by
  have hsum : sumV four (fun u => c * f u) = 𝟘 := by
    rw [sumV_mul_left, hf, mul_zero]
  have hLift :
      b22FrameLift (b22FrameRead (fun u => c * f u)) =
        b22FrameLift (Cliff.smulV4 c (b22FrameRead f)) := by
    funext u
    calc
      b22FrameLift (b22FrameRead (fun u => c * f u)) u =
          c * f u := b22_frame_lift_read _ hsum u
      _ = c * b22FrameLift (b22FrameRead f) u := by
          rw [b22_frame_lift_read f hf u]
      _ = b22FrameLift (Cliff.smulV4 c (b22FrameRead f)) u :=
          (b22m_lift_smul c (b22FrameRead f) u).symm
  calc
    b22FrameRead (fun u => c * f u) =
        b22FrameRead (b22FrameLift (b22FrameRead (fun u => c * f u))) :=
      (b22_frame_read_lift _).symm
    _ = b22FrameRead (b22FrameLift (Cliff.smulV4 c (b22FrameRead f))) := by
      rw [hLift]
    _ = Cliff.smulV4 c (b22FrameRead f) := b22_frame_read_lift _

theorem b22m_act_add (X Y : Op four) (f : LV four → QStar)
    (u : LV four) :
    act (opAdd X Y) f u = act X f u + act Y f u := by
  change sumV four (fun w => (X u w + Y u w) * f w) =
    sumV four (fun w => X u w * f w) +
      sumV four (fun w => Y u w * f w)
  rw [← sumV_add]
  apply sumV_congr
  intro w
  exact right_distrib _ _ _

theorem b22m_act_smul (c : QStar) (X : Op four)
    (f : LV four → QStar) (u : LV four) :
    act (opSmul c X) f u = c * act X f u := by
  change sumV four (fun w => (c * X u w) * f w) =
    c * sumV four (fun w => X u w * f w)
  rw [← sumV_mul_left]
  apply sumV_congr
  intro w
  exact mul_assoc _ _ _

theorem b22m_frame_add (X Y : Op four)
    (hX : FullLie.DoubleZero X) (hY : FullLie.DoubleZero Y)
    (v : Cliff.V4 QStar) :
    b22jFrameAct (opAdd X Y) v =
      Cliff.addV4 (b22jFrameAct X v) (b22jFrameAct Y v) := by
  have hXz : sumV four (act X (b22FrameLift v)) = 𝟘 :=
    b22j_act_zeroSum hX _
  have hYz : sumV four (act Y (b22FrameLift v)) = 𝟘 :=
    b22j_act_zeroSum hY _
  unfold b22jFrameAct
  calc
    b22FrameRead (act (opAdd X Y) (b22FrameLift v)) =
        b22FrameRead (fun u =>
          act X (b22FrameLift v) u + act Y (b22FrameLift v) u) := by
      apply congrArg b22FrameRead
      funext u
      exact b22m_act_add X Y _ u
    _ = Cliff.addV4 (b22FrameRead (act X (b22FrameLift v)))
        (b22FrameRead (act Y (b22FrameLift v))) :=
      b22l_read_add_zeroSum _ _ hXz hYz

theorem b22m_frame_smul (c : QStar) (X : Op four)
    (hX : FullLie.DoubleZero X) (v : Cliff.V4 QStar) :
    b22jFrameAct (opSmul c X) v =
      Cliff.smulV4 c (b22jFrameAct X v) := by
  have hXz : sumV four (act X (b22FrameLift v)) = 𝟘 :=
    b22j_act_zeroSum hX _
  unfold b22jFrameAct
  calc
    b22FrameRead (act (opSmul c X) (b22FrameLift v)) =
        b22FrameRead (fun u => c * act X (b22FrameLift v) u) := by
      apply congrArg b22FrameRead
      funext u
      exact b22m_act_smul c X _ u
    _ = Cliff.smulV4 c (b22FrameRead (act X (b22FrameLift v))) :=
      b22m_read_smul_zeroSum c _ hXz

def b22mMixedFam (X : Op four) : Prop :=
  ∃ i : Child four, X = singletonMixed i

theorem b22m_mixed_mem (i : Child four) :
    LieGen b22mMixedFam (singletonMixed i) :=
  LieGen.base ⟨i, rfl⟩

theorem b22m_comm_mem (i j : Child four) :
    LieGen b22mMixedFam (comm (singletonMixed i) (singletonMixed j)) :=
  LieGen.br (b22m_mixed_mem i) (b22m_mixed_mem j)

def b22mActualSixSum (c : Cliff.Biv QStar) : Op four :=
  opAdd
    (opAdd
      (opAdd
        (opSmul c.b12 (singletonMixed q1))
        (opSmul c.b13 (singletonMixed q2)))
      (opSmul c.b23 (singletonMixed q3)))
    (opAdd
      (opAdd
        (opSmul c.b14 (comm (singletonMixed q1) (singletonMixed q2)))
        (opSmul c.b24 (comm (singletonMixed q1) (singletonMixed q3))))
      (opSmul c.b34 (comm (singletonMixed q2) (singletonMixed q3))))

theorem b22m_actual_six_mem (c : Cliff.Biv QStar) :
    LieGen b22mMixedFam (b22mActualSixSum c) := by
  unfold b22mActualSixSum
  exact LieGen.add
    (LieGen.add
      (LieGen.add
        (LieGen.smul _ (b22m_mixed_mem q1))
        (LieGen.smul _ (b22m_mixed_mem q2)))
      (LieGen.smul _ (b22m_mixed_mem q3)))
    (LieGen.add
      (LieGen.add
        (LieGen.smul _ (b22m_comm_mem q1 q2))
        (LieGen.smul _ (b22m_comm_mem q1 q3)))
      (LieGen.smul _ (b22m_comm_mem q2 q3)))

theorem b22m_actual_six_doubleZero (c : Cliff.Biv QStar) :
    FullLie.DoubleZero (b22mActualSixSum c) := by
  have hbase : ∀ X : Op four, b22mMixedFam X →
      FullLie.DoubleZero X := by
    intro X h
    rcases h with ⟨i, hi⟩
    subst X
    exact b13u_mixed_doubleZero i
  exact FullLie.lieGen_doubleZero hbase (b22m_actual_six_mem c)

end PLie
end LocalStar
