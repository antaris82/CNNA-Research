module

public import LocalStar.ResponseGenesisFivepointFrameLinearSpan

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b22n_act_add_cert :
    Cliff.checkV
      (Cliff.actG Cliff.pd1 Cliff.pd2 Cliff.pd3 Cliff.pd4
        (Cliff.addB Cliff.sB Cliff.sC6) Cliff.sYv)
      (Cliff.addV4
        (Cliff.actG Cliff.pd1 Cliff.pd2 Cliff.pd3 Cliff.pd4 Cliff.sB Cliff.sYv)
        (Cliff.actG Cliff.pd1 Cliff.pd2 Cliff.pd3 Cliff.pd4 Cliff.sC6 Cliff.sYv)) = true := by
  decide +kernel

theorem b22n_act_smul_cert :
    Cliff.checkV
      (Cliff.actG Cliff.pd1 Cliff.pd2 Cliff.pd3 Cliff.pd4
        (Cliff.smulB Cliff.pcs Cliff.sB) Cliff.sYv)
      (Cliff.smulV4 Cliff.pcs
        (Cliff.actG Cliff.pd1 Cliff.pd2 Cliff.pd3 Cliff.pd4 Cliff.sB Cliff.sYv)) = true := by
  decide +kernel

theorem b22n_act_add (B C : Cliff.Biv QStar) (v : Cliff.V4 QStar) :
    Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
      (Cliff.addB B C) v =
    Cliff.addV4
      (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B v)
      (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 C v) := by
  have h := Cliff.eqV_of_check (K := QStar)
    (Cliff.valBv B C v b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4 𝟘 (Cliff.zeroB 𝟘))
    b22n_act_add_cert
  change
    Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
      (Cliff.addB B C) v =
    Cliff.addV4
      (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B v)
      (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 C v) at h
  exact h

theorem b22n_act_smul (a : QStar) (B : Cliff.Biv QStar)
    (v : Cliff.V4 QStar) :
    Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
      (Cliff.smulB a B) v =
    Cliff.smulV4 a
      (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B v) := by
  have h := Cliff.eqV_of_check (K := QStar)
    (Cliff.valBv B (Cliff.zeroB 𝟘) v b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4 a (Cliff.zeroB 𝟘))
    b22n_act_smul_cert
  change
    Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
      (Cliff.smulB a B) v =
    Cliff.smulV4 a
      (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B v) at h
  exact h

theorem b22n_actual_six_action (c : Cliff.Biv QStar) (v : Cliff.V4 QStar) :
    b22jFrameAct (b22mActualSixSum c) v =
      Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
        (b22iSixSum c) v := by
  have hk1 : FullLie.DoubleZero (singletonMixed q1) :=
    b13u_mixed_doubleZero q1
  have hk2 : FullLie.DoubleZero (singletonMixed q2) :=
    b13u_mixed_doubleZero q2
  have hk3 : FullLie.DoubleZero (singletonMixed q3) :=
    b13u_mixed_doubleZero q3
  have hr12 : FullLie.DoubleZero (comm (singletonMixed q1) (singletonMixed q2)) :=
    FullLie.doubleZero_comm hk1 hk2
  have hr13 : FullLie.DoubleZero (comm (singletonMixed q1) (singletonMixed q3)) :=
    FullLie.doubleZero_comm hk1 hk3
  have hr23 : FullLie.DoubleZero (comm (singletonMixed q2) (singletonMixed q3)) :=
    FullLie.doubleZero_comm hk2 hk3
  have hs1 := FullLie.doubleZero_smul c.b12 hk1
  have hs2 := FullLie.doubleZero_smul c.b13 hk2
  have hs3 := FullLie.doubleZero_smul c.b23 hk3
  have hs4 := FullLie.doubleZero_smul c.b14 hr12
  have hs5 := FullLie.doubleZero_smul c.b24 hr13
  have hs6 := FullLie.doubleZero_smul c.b34 hr23
  have ha12 := FullLie.doubleZero_add hs1 hs2
  have ha123 := FullLie.doubleZero_add ha12 hs3
  have hb12 := FullLie.doubleZero_add hs4 hs5
  have hb123 := FullLie.doubleZero_add hb12 hs6
  unfold b22mActualSixSum b22iSixSum
  rw [b22m_frame_add _ _ ha123 hb123 v,
    b22m_frame_add _ _ ha12 hs3 v,
    b22m_frame_add _ _ hs1 hs2 v,
    b22m_frame_add _ _ hb12 hs6 v,
    b22m_frame_add _ _ hs4 hs5 v]
  rw [b22m_frame_smul c.b12 _ hk1 v,
    b22m_frame_smul c.b13 _ hk2 v,
    b22m_frame_smul c.b23 _ hk3 v,
    b22m_frame_smul c.b14 _ hr12 v,
    b22m_frame_smul c.b24 _ hr13 v,
    b22m_frame_smul c.b34 _ hr23 v]
  rw [b22j_frame_singleton q1 v,
    b22j_frame_singleton q2 v,
    b22j_frame_singleton q3 v,
    b22l_actual_comm_clifford q1 q2 v,
    b22l_actual_comm_clifford q1 q3 v,
    b22l_actual_comm_clifford q2 q3 v]
  simp only [b22n_act_add, b22n_act_smul]
  rfl

end PLie
end LocalStar
