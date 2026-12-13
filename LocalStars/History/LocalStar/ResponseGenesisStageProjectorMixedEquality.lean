module

public import LocalStar.ResponseGenesisStageProjectorMixedVector

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23ad_left_outer (B : Child four → Bool) (n : Child four) :
    opMul (respP B)
      (opMul (respR (single n)) (b23aaStageQCandidate B)) =
    outer (act (respP B) (incVec n))
      (act (b23aaStageQCandidate B) (incVec n)) := by
  rw [FullLie.respR_single n]
  change opMul (respP B)
    (opMul (outer (incVec n) (incVec n)) (b23aaStageQCandidate B)) = _
  rw [a3_mul_outer_right_symm
    (b23aaStageQCandidate B) (b23aa_Q_symmetric B)
    (incVec n) (incVec n)]
  rw [a3_mul_outer_left (respP B) (incVec n)
    (act (b23aaStageQCandidate B) (incVec n))]

theorem b23ad_right_outer (B : Child four → Bool) (n : Child four) :
    opMul (b23aaStageQCandidate B)
      (opMul (respR (single n)) (respP B)) =
    outer (act (b23aaStageQCandidate B) (incVec n))
      (act (respP B) (incVec n)) := by
  rw [FullLie.respR_single n]
  change opMul (b23aaStageQCandidate B)
    (opMul (outer (incVec n) (incVec n)) (respP B)) = _
  rw [a3_mul_outer_right_symm (respP B) (respP_symm B)
    (incVec n) (incVec n)]
  rw [a3_mul_outer_left (b23aaStageQCandidate B) (incVec n)
    (act (respP B) (incVec n))]

theorem b23ad_stage_projector_mixed (B : Child four → Bool)
    (n : Child four) (hBn : B n = true) :
    b23aaStageProjectorMixed B n = b23zStageMixed B n := by
  unfold b23aaStageProjectorMixed b23zStageMixed
  rw [b23ad_left_outer B n, b23ad_right_outer B n]
  funext u
  funext w
  change
    act (respP B) (incVec n) u *
        act (b23aaStageQCandidate B) (incVec n) w +
      act (b23aaStageQCandidate B) (incVec n) u *
        act (respP B) (incVec n) w =
      b23zProjectedInc B n u * b23zStageLong B n w +
        b23zStageLong B n u * b23zProjectedInc B n w
  rw [b23aa_P_incVec B n u, b23aa_P_incVec B n w,
    b23ad_Q_incVec B n hBn u, b23ad_Q_incVec B n hBn w]

theorem b23ad_stage_projector_goal : b23aaStageProjectorGoal := by
  intro B n hBn
  exact b23ad_stage_projector_mixed B n hBn

theorem b23ad_stage12_projector :
    b23aaStageProjectorMixed b15Stage2 q2 =
      b23zStageMixed b15Stage2 q2 :=
  b23ad_stage_projector_mixed _ _ rfl

theorem b23ad_stage23_projector :
    b23aaStageProjectorMixed b15Stage3 q3 =
      b23zStageMixed b15Stage3 q3 :=
  b23ad_stage_projector_mixed _ _ rfl

theorem b23ad_stage34_projector :
    b23aaStageProjectorMixed b15Stage4 q4 =
      b23zStageMixed b15Stage4 q4 :=
  b23ad_stage_projector_mixed _ _ rfl

end PLie
end LocalStar
