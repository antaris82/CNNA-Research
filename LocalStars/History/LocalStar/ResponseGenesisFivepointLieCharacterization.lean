module

public import LocalStar.ResponseGenesisFivepointSixSurjectivity
public import LocalStar.ResponseGenesisFivepointFrameFaithfulness

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

abbrev b22pAct (B : Cliff.Biv QStar) (v : Cliff.V4 QStar) : Cliff.V4 QStar :=
  Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B v

def b22pLorentzDZ (X : Op four) : Prop :=
  FullLie.DoubleZero X ∧
    ∃ N : Cliff.LinV,
      Cliff.SkewV b21LorentzD1 b21LorentzD2
        b21LorentzD3 b21LorentzD4 N ∧
      ∀ v : Cliff.V4 QStar, b22jFrameAct X v = N.fn v

theorem b22p_liegen_doubleZero {X : Op four}
    (h : LieGen b22mMixedFam X) : FullLie.DoubleZero X := by
  have hbase : ∀ Y : Op four, b22mMixedFam Y → FullLie.DoubleZero Y := by
    intro Y hY
    rcases hY with ⟨i, hi⟩
    rw [hi]
    exact b13u_mixed_doubleZero i
  exact FullLie.lieGen_doubleZero hbase h

def b22pRepresented (X : Op four) : Prop :=
  ∃ B : Cliff.Biv QStar,
    ∀ v : Cliff.V4 QStar, b22jFrameAct X v = b22pAct B v

theorem b22p_rep_zero : b22pRepresented (opZero : Op four) := by
  refine ⟨Cliff.smulB 𝟘 (b22ResponseBiv q1), ?_⟩
  intro v
  have hz : (opZero : Op four) = opSmul 𝟘 (singletonMixed q1) := by
    funext u w
    change (𝟘 : QStar) = 𝟘 * singletonMixed q1 u w
    exact (zero_mul _).symm
  calc
    b22jFrameAct (opZero : Op four) v =
        b22jFrameAct (opSmul 𝟘 (singletonMixed q1)) v :=
      congrArg (fun Y : Op four => b22jFrameAct Y v) hz
    _ = Cliff.smulV4 𝟘 (b22jFrameAct (singletonMixed q1) v) :=
      b22m_frame_smul 𝟘 _ (b13u_mixed_doubleZero q1) v
    _ = Cliff.smulV4 𝟘 (b22pAct (b22ResponseBiv q1) v) := by
      rw [b22j_frame_singleton q1 v]
    _ = b22pAct (Cliff.smulB 𝟘 (b22ResponseBiv q1)) v :=
      (b22n_act_smul 𝟘 (b22ResponseBiv q1) v).symm

theorem b22p_rep_add (X Y : Op four)
    (hX : FullLie.DoubleZero X) (hY : FullLie.DoubleZero Y)
    (hrX : b22pRepresented X) (hrY : b22pRepresented Y) :
    b22pRepresented (opAdd X Y) := by
  rcases hrX with ⟨B, hB⟩
  rcases hrY with ⟨C, hC⟩
  refine ⟨Cliff.addB B C, ?_⟩
  intro v
  calc
    b22jFrameAct (opAdd X Y) v =
        Cliff.addV4 (b22jFrameAct X v) (b22jFrameAct Y v) :=
      b22m_frame_add X Y hX hY v
    _ = Cliff.addV4 (b22pAct B v) (b22pAct C v) := by
      rw [hB v, hC v]
    _ = b22pAct (Cliff.addB B C) v :=
      (b22n_act_add B C v).symm

theorem b22p_rep_smul (c : QStar) (X : Op four)
    (hX : FullLie.DoubleZero X) (hrX : b22pRepresented X) :
    b22pRepresented (opSmul c X) := by
  rcases hrX with ⟨B, hB⟩
  refine ⟨Cliff.smulB c B, ?_⟩
  intro v
  calc
    b22jFrameAct (opSmul c X) v =
        Cliff.smulV4 c (b22jFrameAct X v) :=
      b22m_frame_smul c X hX v
    _ = Cliff.smulV4 c (b22pAct B v) := by rw [hB v]
    _ = b22pAct (Cliff.smulB c B) v :=
      (b22n_act_smul c B v).symm

theorem b22p_rep_br (X Y : Op four)
    (hX : FullLie.DoubleZero X) (hY : FullLie.DoubleZero Y)
    (hrX : b22pRepresented X) (hrY : b22pRepresented Y) :
    b22pRepresented (comm X Y) := by
  rcases hrX with ⟨B, hB⟩
  rcases hrY with ⟨C, hC⟩
  refine ⟨Cliff.bbrG b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4 B C, ?_⟩
  intro v
  have hXC :
      b22jFrameAct X (b22jFrameAct Y v) =
        b22pAct B (b22pAct C v) := by
    calc
      b22jFrameAct X (b22jFrameAct Y v) =
          b22pAct B (b22jFrameAct Y v) := hB _
      _ = b22pAct B (b22pAct C v) := by rw [hC v]
  have hYC :
      b22jFrameAct Y (b22jFrameAct X v) =
        b22pAct C (b22pAct B v) := by
    calc
      b22jFrameAct Y (b22jFrameAct X v) =
          b22pAct C (b22jFrameAct X v) := hC _
      _ = b22pAct C (b22pAct B v) := by rw [hB v]
  calc
    b22jFrameAct (comm X Y) v =
        Cliff.addV4 (b22jFrameAct X (b22jFrameAct Y v))
          (Cliff.negV4 (b22jFrameAct Y (b22jFrameAct X v))) :=
      b22l_frame_comm X Y hX hY v
    _ = Cliff.addV4 (b22pAct B (b22pAct C v))
          (Cliff.negV4 (b22pAct C (b22pAct B v))) := by
      rw [hXC, hYC]
    _ = b22pAct
          (Cliff.bbrG b21LorentzD1 b21LorentzD2
            b21LorentzD3 b21LorentzD4 B C) v :=
      (b21_lorentz_biv_bracket B C v).symm

theorem b22p_liegen_biv {X : Op four}
    (h : LieGen b22mMixedFam X) : b22pRepresented X := by
  induction h with
  | base hS =>
      rcases hS with ⟨i, hi⟩
      rw [hi]
      exact ⟨b22ResponseBiv i, fun v => b22j_frame_singleton i v⟩
  | zero => exact b22p_rep_zero
  | add hX hY ihX ihY =>
      exact b22p_rep_add _ _
        (b22p_liegen_doubleZero hX) (b22p_liegen_doubleZero hY) ihX ihY
  | smul c hX ihX =>
      exact b22p_rep_smul c _ (b22p_liegen_doubleZero hX) ihX
  | br hX hY ihX ihY =>
      exact b22p_rep_br _ _
        (b22p_liegen_doubleZero hX) (b22p_liegen_doubleZero hY) ihX ihY

theorem b22p_liegen_lorentz {X : Op four}
    (h : LieGen b22mMixedFam X) : b22pLorentzDZ X := by
  rcases b22p_liegen_biv h with ⟨B, hB⟩
  refine ⟨b22p_liegen_doubleZero h,
    b21LorentzBivAction B, b21_lorentz_biv_skew B, ?_⟩
  intro v
  exact hB v

theorem b22p_lorentz_liegen {X : Op four}
    (h : b22pLorentzDZ X) : LieGen b22mMixedFam X := by
  rcases h with ⟨hX, N, hN, hFrame⟩
  rcases b22o_skew_frame_surjective N hN with ⟨Y, hY, hFrameY⟩
  have hEq : X = Y :=
    b22k_frame_faithful hX (b22p_liegen_doubleZero hY)
      (fun v => (hFrame v).trans (hFrameY v).symm)
  rw [hEq]
  exact hY

theorem b22p_liegen_iff_lorentz (X : Op four) :
    LieGen b22mMixedFam X ↔ b22pLorentzDZ X :=
  ⟨b22p_liegen_lorentz, b22p_lorentz_liegen⟩

end PLie
end LocalStar
