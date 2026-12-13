import Rootless_Global.G576LocalHistoryAngle
import LocalStar.ResponseGenesisActualBirthTriplet

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace Rootless

open PLie PolyId Zorn Origin

def r160StageUnit (B : Child four → Bool) : Op four :=
  opAdd (b23aaStageQCandidate B) (respP B)

def r160StageReflection (B : Child four → Bool) : Op four :=
  opSub (b23aaStageQCandidate B) (respP B)

def r160StagePQ (B : Child four → Bool) (n : Child four) : Op four :=
  opMul (respP B) (opMul (respR (single n)) (b23aaStageQCandidate B))

def r160StageQP (B : Child four → Bool) (n : Child four) : Op four :=
  opMul (b23aaStageQCandidate B) (opMul (respR (single n)) (respP B))

theorem r160_reflection_cert :
    polyCheck (vv i0 + -vv i1)
      ((PE.one + PE.one) * vv i0 + -(vv i0 + vv i1)) = true := by decide +kernel

theorem r160StageReflection_twice (B : Child four → Bool) :
    r160StageReflection B = opSub (opSmul (𝟙 + 𝟙) (b23aaStageQCandidate B)) (r160StageUnit B) := by
  funext u v
  change b23aaStageQCandidate B u v + -respP B u v =
    (𝟙 + 𝟙) * b23aaStageQCandidate B u v +
      -(b23aaStageQCandidate B u v + respP B u v)
  exact polyCheck_sound (lookup [b23aaStageQCandidate B u v, respP B u v]) r160_reflection_cert

theorem r160StageReflection_square (B : Child four → Bool) :
    opMul (r160StageReflection B) (r160StageReflection B) = r160StageUnit B := by
  funext u v
  unfold r160StageReflection r160StageUnit
  rw [opMul_sub_left, opMul_sub_right, opMul_sub_right,
    b23ac_Q_idempotent, b23ab_QP_zero, b23ab_PQ_zero, b23aa_P_idempotent]
  change (b23aaStageQCandidate B u v + -(𝟘 : QStar)) +
    -((𝟘 : QStar) + -respP B u v) = b23aaStageQCandidate B u v + respP B u v
  rw [neg_zero, add_zero, zero_add, neg_neg]

theorem r160_sigR_single (n : Child four) : sigR (single n) = incVec n := by
  funext u
  cases u with
  | center =>
    change -card (K := QStar) four (single n) = incVec n LV.center
    rw [card_single_one, incVec_center]
  | leaf i =>
    change ind (single n i) = incVec n (LV.leaf i)
    rw [ind_single, incVec_leaf]

theorem r160Stage_inc_split (B : Child four → Bool) (n : Child four)
    (hn : B n = true) (u : LV four) :
    incVec n u = act (respP B) (incVec n) u + act (b23aaStageQCandidate B) (incVec n) u := by
  rw [b23ad_Q_incVec B n hn u, b23aa_long_residual B n u,
    add_comm (act (respP B) (incVec n) u), sub_add_cancel']

theorem r160_wedge_birth_shift_cert :
    polyCheck (vv i0 * (vv i1 + vv i3) + -((vv i0 + vv i2) * vv i1))
      (vv i0 * vv i3 + -(vv i2 * vv i1)) = true := by decide +kernel

theorem r160_mixed_wedge_cert :
    polyCheck (((vv i0 + vv i1) * (vv i4 * vv i3)) +
      -((vv i4 * vv i1) * (vv i2 + vv i3)))
      (vv i4 * (vv i0 * vv i3 + -(vv i1 * vv i2))) = true := by decide +kernel

theorem r160Stage_comm_cross (A B : Child four → Bool) (n : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hBirth : (fun i : Child four => B i && !A i) = single n)
    (hn : B n = true) :
    comm (respR B) (respR A) =
      opSmul (card (K := QStar) four B) (opSub (r160StagePQ B n) (r160StageQP B n)) := by
  funext u v
  rw [comm_respR_wedge_nested hAB u v, hBirth, r160_sigR_single n]
  have hs (w : LV four) : sigR B w = incVec n w + sigR A w := by
    rw [sigR_split hAB w, hBirth, r160_sigR_single n]
  have hw : wedge (incVec n) (sigR B) u v = wedge (incVec n) (sigR A) u v := by
    unfold wedge
    rw [hs u, hs v]
    exact polyCheck_sound (lookup [incVec n u, incVec n v, sigR A u, sigR A v]) r160_wedge_birth_shift_cert
  rw [← hw]
  unfold r160StagePQ r160StageQP
  rw [b23ad_left_outer, b23ad_right_outer]
  change incVec n u * sigR B v + -(sigR B u * incVec n v) =
    card (K := QStar) four B *
      (act (respP B) (incVec n) u * act (b23aaStageQCandidate B) (incVec n) v +
      -(act (b23aaStageQCandidate B) (incVec n) u * act (respP B) (incVec n) v))
  rw [b23ad_sigma_long B n hn u, b23ad_sigma_long B n hn v,
    ← b23ad_Q_incVec B n hn u, ← b23ad_Q_incVec B n hn v,
    r160Stage_inc_split B n hn u, r160Stage_inc_split B n hn v]
  exact polyCheck_sound (lookup [act (respP B) (incVec n) u,
    act (b23aaStageQCandidate B) (incVec n) u,
    act (respP B) (incVec n) v, act (b23aaStageQCandidate B) (incVec n) v,
    card (K := QStar) four B]) r160_mixed_wedge_cert

theorem r160StagePQ_rightQ (B : Child four → Bool) (n : Child four) :
    opMul (r160StagePQ B n) (b23aaStageQCandidate B) = r160StagePQ B n := by
  unfold r160StagePQ
  rw [opMul_assoc, opMul_assoc (respR (single n)), b23ac_Q_idempotent]

theorem r160StagePQ_rightP (B : Child four → Bool) (n : Child four) :
    opMul (r160StagePQ B n) (respP B) = opZero := by
  unfold r160StagePQ
  rw [opMul_assoc, opMul_assoc (respR (single n)), b23ab_QP_zero, opMul_zero_right, opMul_zero_right]

theorem r160StageQP_rightQ (B : Child four → Bool) (n : Child four) :
    opMul (r160StageQP B n) (b23aaStageQCandidate B) = opZero := by
  unfold r160StageQP
  rw [opMul_assoc, opMul_assoc (respR (single n)), b23ab_PQ_zero, opMul_zero_right, opMul_zero_right]

theorem r160StageQP_rightP (B : Child four → Bool) (n : Child four) :
    opMul (r160StageQP B n) (respP B) = r160StageQP B n := by
  unfold r160StageQP
  rw [opMul_assoc, opMul_assoc (respR (single n)), b23aa_P_idempotent]

theorem r160Stage_comm_reflection (A B : Child four → Bool) (n : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hBirth : (fun i : Child four => B i && !A i) = single n)
    (hn : B n = true) :
    opMul (comm (respR B) (respR A)) (r160StageReflection B) =
      opSmul (card (K := QStar) four B) (b23aaStageProjectorMixed B n) := by
  rw [r160Stage_comm_cross A B n hAB hBirth hn]
  funext u v
  unfold r160StageReflection
  rw [opMul_smul_left, opMul_sub_right, opMul_sub_left, opMul_sub_left,
    r160StagePQ_rightQ, r160StagePQ_rightP, r160StageQP_rightQ, r160StageQP_rightP]
  change card (K := QStar) four B * ((r160StagePQ B n u v + -(𝟘 : QStar)) +
    -((𝟘 : QStar) + -r160StageQP B n u v)) =
    card (K := QStar) four B * (r160StagePQ B n u v + r160StageQP B n u v)
  rw [neg_zero, add_zero, zero_add, neg_neg]

theorem r160Stage_comm_reflection12 :
    opMul (comm (respR b15Stage2) (respR b15Stage1)) (r160StageReflection b15Stage2) =
      opSmul (card (K := QStar) four b15Stage2) (b23aaStageProjectorMixed b15Stage2 q2) :=
  r160Stage_comm_reflection _ _ q2 b23x_stage12_subset b23x_stage12_birth rfl

theorem r160Stage_comm_reflection23 :
    opMul (comm (respR b15Stage3) (respR b15Stage2)) (r160StageReflection b15Stage3) =
      opSmul (card (K := QStar) four b15Stage3) (b23aaStageProjectorMixed b15Stage3 q3) :=
  r160Stage_comm_reflection _ _ q3 b23x_stage23_subset b23x_stage23_birth rfl

theorem r160Stage_comm_reflection34 :
    opMul (comm (respR b15Stage4) (respR b15Stage3)) (r160StageReflection b15Stage4) =
      opSmul (card (K := QStar) four b15Stage4) (b23aaStageProjectorMixed b15Stage4 q4) :=
  r160Stage_comm_reflection _ _ q4 b15_stage3_subset b15_last_birth rfl

end Rootless
end LocalStar
