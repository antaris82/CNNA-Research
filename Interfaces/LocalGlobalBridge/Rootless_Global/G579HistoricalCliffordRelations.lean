import Rootless_Global.G577HistoricalMixedReflection
import LocalStar.ResponseGenesisLongitudinalLieGeneration
import LocalStar.ResponseGenesisFivepointLieCharacterization

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace Rootless

open PLie Origin Zorn PolyId

theorem r160StagePQ_leftQ (B : Child four → Bool) (n : Child four) :
    opMul (b23aaStageQCandidate B) (r160StagePQ B n) = opZero := by
  unfold r160StagePQ
  rw [← opMul_assoc, b23ab_QP_zero, opMul_zero_left]

theorem r160StagePQ_leftP (B : Child four → Bool) (n : Child four) :
    opMul (respP B) (r160StagePQ B n) = r160StagePQ B n := by
  unfold r160StagePQ
  rw [← opMul_assoc, b23aa_P_idempotent]

theorem r160StageQP_leftQ (B : Child four → Bool) (n : Child four) :
    opMul (b23aaStageQCandidate B) (r160StageQP B n) = r160StageQP B n := by
  unfold r160StageQP
  rw [← opMul_assoc, b23ac_Q_idempotent]

theorem r160StageQP_leftP (B : Child four → Bool) (n : Child four) :
    opMul (respP B) (r160StageQP B n) = opZero := by
  unfold r160StageQP
  rw [← opMul_assoc, b23ab_PQ_zero, opMul_zero_left]

theorem r160Stage_comm_reflection_anticomm (A B : Child four → Bool) (n : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hBirth : (fun i : Child four => B i && !A i) = single n)
    (hn : B n = true) :
    opMul (r160StageReflection B) (comm (respR B) (respR A)) =
      opSmul (-𝟙) (opMul (comm (respR B) (respR A)) (r160StageReflection B)) := by
  rw [r160Stage_comm_reflection A B n hAB hBirth hn,
    r160Stage_comm_cross A B n hAB hBirth hn]
  funext u v
  unfold r160StageReflection
  rw [opMul_smul_right, opMul_sub_left, opMul_sub_right, opMul_sub_right,
    r160StagePQ_leftQ, r160StageQP_leftQ, r160StagePQ_leftP, r160StageQP_leftP]
  change card (K := QStar) four B * ((𝟘 + -r160StageQP B n u v) +
    -(r160StagePQ B n u v + -(𝟘 : QStar))) =
      (-𝟙 : QStar) * (card (K := QStar) four B *
        (r160StagePQ B n u v + r160StageQP B n u v))
  rw [zero_add, neg_zero, add_zero, add_comm (-r160StageQP B n u v),
    ← neg_add, mul_neg, neg_mul, one_mul]

theorem r160StagePQ_nilpotent (B : Child four → Bool) (n : Child four) :
    opMul (r160StagePQ B n) (r160StagePQ B n) = opZero := by
  change opMul (r160StagePQ B n)
    (opMul (respP B) (opMul (respR (single n)) (b23aaStageQCandidate B))) = opZero
  rw [← opMul_assoc, r160StagePQ_rightP, opMul_zero_left]

theorem r160StageQP_nilpotent (B : Child four → Bool) (n : Child four) :
    opMul (r160StageQP B n) (r160StageQP B n) = opZero := by
  change opMul (r160StageQP B n)
    (opMul (b23aaStageQCandidate B) (opMul (respR (single n)) (respP B))) = opZero
  rw [← opMul_assoc, r160StageQP_rightQ, opMul_zero_left]

theorem r160_cross_square_cert :
    polyCheck (PE.zero + -vv i0 + -(vv i1 + -PE.zero))
      (-(PE.zero + vv i0 + (vv i1 + PE.zero))) = true := by decide +kernel

theorem r160Stage_cross_square (B : Child four → Bool) (n : Child four) :
    opMul (opSub (r160StagePQ B n) (r160StageQP B n))
      (opSub (r160StagePQ B n) (r160StageQP B n)) =
      opSmul (-𝟙) (opMul (b23aaStageProjectorMixed B n) (b23aaStageProjectorMixed B n)) := by
  funext u v
  change opMul (opSub (r160StagePQ B n) (r160StageQP B n))
      (opSub (r160StagePQ B n) (r160StageQP B n)) u v =
    (-𝟙 : QStar) * opMul (opAdd (r160StagePQ B n) (r160StageQP B n))
      (opAdd (r160StagePQ B n) (r160StageQP B n)) u v
  rw [opMul_sub_left, opMul_sub_right, opMul_sub_right,
    opMul_add_left, opMul_add_right, opMul_add_right,
    r160StagePQ_nilpotent, r160StageQP_nilpotent, neg_mul, one_mul]
  exact polyCheck_sound (lookup [opMul (r160StagePQ B n) (r160StageQP B n) u v,
    opMul (r160StageQP B n) (r160StagePQ B n) u v]) r160_cross_square_cert

theorem r160Local_mixed_lorentz_not_longLie :
    LieGen b22mMixedFam (singletonMixed q1) ∧
      ¬ LieGen b23aj20LongFam (singletonMixed q1) := by
  refine ⟨b22m_mixed_mem q1, ?_⟩
  intro h
  have hs := (b23aj20_lieGen_iff_skewGauge (singletonMixed q1)).mp h
  have hz := symm_skew_zero (b12e_singletonMixed_symm q1) hs.1
  apply b13u_mixed_q1_ne_zero
  funext u v
  exact hz u v

end Rootless
end LocalStar
