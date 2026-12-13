import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R239_DIHEDRAL_FORMS.R239C_ReflectionNotRotation
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R243_CONCRETE_MODES.R243_ConcreteModes
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R245_BINARY_Q_RANK.R245_BlockSpectrum
import RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix
import RESEARCH_R246_ANCESTOR_MATRIX.R246C_AncestorInvariance
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local instance r247SenaryDecEq : DecidableEq QStar := fun x y => decEqK x y

theorem r247_senary_lambda : r246CLam (TreeN.succ TreeN.one)*r244Lambda r241Q6Parameter = r240LambdaQ6 := by
  let f : QStar := natCast (TreeN.succ r241Q6Parameter)
  have hf : f ≠ 𝟘 := natCast_succ_ne_zero _
  have hL : (natCast (K := QStar) (TreeN.succ r241Q6Parameter))*r246CLam (TreeN.succ TreeN.one) = natCast (TreeN.succ (TreeN.succ r241Q6Parameter)) := by
    decide +kernel
  change f*r246CLam (TreeN.succ TreeN.one) = natCast (TreeN.succ (TreeN.succ r241Q6Parameter)) at hL
  apply mul_left_cancel' hf
  rw [← mul_assoc,hL,r244_lambda_times_den] <;> rfl

theorem r247_senary_cubic (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) r247L4 X = omegaHaarCompletion_zero o := by
  have h := r246C_annihilating_polynomial o [] r96D_c0b [r96D_c0b] r241Q6Parameter X
  change r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
    (TreeR.ofQ (r246CLam (TreeN.succ TreeN.one)*r244Lambda r241Q6Parameter)) X = _ at h
  rw [r247_senary_lambda] at h
  exact h

theorem r247_senary_global_six (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r243SenaryIter o r247Six X = X :=
  r247_period_six_of_cubic o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) (r247_senary_cubic o) X

theorem r247_senary_nested_q (o : OmegaNode TreeN.zero) :
    OmegaHaarAnchorLE (r240SenaryDepthTwoIndex o) (r244Index o r241Q6Parameter) := by
  refine ⟨TreeN.le_refl _,?_⟩
  exact OmegaSelectedWordReach.next _ OmegaSelectedWordReach.origin (Child.first (TreeN.zero_lt_succ _))

theorem r247_senary_other_branch_zero (o : OmegaNode TreeN.zero) :
    r247P o (r240SenaryDepthTwoIndex o) (r227BranchVector o TreeN.one) = omegaHaarCompletion_zero o := by
  have h := omegaHaarCompletion_reminimize_disjoint_zero o (r244Index o r241Q6Parameter)
    (r227BranchIndex o TreeN.one) (r227BranchVector o TreeN.one) (r245_other_branch_disjoint o r241Q6Parameter)
  rw [r227_branch_fixed o TreeN.one] at h
  calc
    _ = r247P o (r240SenaryDepthTwoIndex o) (r247P o (r244Index o r241Q6Parameter) (r227BranchVector o TreeN.one)) :=
      (omegaHaarCompletion_reminimize_nested_down o _ _ (r247_senary_nested_q o) _).symm
    _ = _ := by
      change omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o)
        (omegaHaarCompletion_reminimize o (r244Index o r241Q6Parameter) (r227BranchVector o TreeN.one)) = _
      rw [h,omegaHaarCompletion_reminimize_zero]

theorem r247_senary_minus_mode (o : OmegaNode TreeN.zero) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) 𝟘 (r227BranchVector o TreeN.one) := by
  have h := r227_branch_binary_fixed o TreeN.one (TreeN.lt_succ_self TreeN.one)
  refine ⟨h,?_⟩
  unfold omegaHaarAngle
  rw [h,show omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r227BranchVector o TreeN.one) =
      omegaHaarCompletion_zero o from r247_senary_other_branch_zero o,
    omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]

theorem r247_senary_minus_ne (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_neg o (r227BranchVector o TreeN.one) ≠ r227BranchVector o TreeN.one := by
  intro h
  have he := congrArg (omegaHaarCompletion_pair o (r227BranchVector o TreeN.one)) h
  have hn : omegaHaarCompletion_pair o (r227BranchVector o TreeN.one) (r227BranchVector o TreeN.one) = 𝟙 :=
    r246_ancestor_unit o (omegaStep TreeN.zero o TreeN.one)
  rw [omegaHaarCompletion_pair_neg_right,hn] at he
  exact r239C_neg_one_ne_one he

theorem r247_senary_not_three (o : OmegaNode TreeN.zero) : ¬ (∀ X : R174Vector o, r243SenaryIter o r247Three X = X) := by
  intro h
  exact r247_senary_minus_ne o ((r247_three_zero_mode o _ _ _ (r247_senary_minus_mode o)).symm.trans (h _))

theorem r247_senary_not_one_global (o : OmegaNode TreeN.zero) : ¬ (∀ X : R174Vector o, r243SenaryIter o TreeN.one X = X) := by
  intro h
  exact r243_senary_not_one o (fun x y => h (r243SenaryPlane o x y))

theorem r247_senary_not_two_global (o : OmegaNode TreeN.zero) : ¬ (∀ X : R174Vector o, r243SenaryIter o (TreeN.succ TreeN.one) X = X) := by
  intro h
  exact r243_senary_not_two o (fun x y => h (r243SenaryPlane o x y))

theorem r247_senary_not_four (o : OmegaNode TreeN.zero) :
    ¬ (∀ X : R174Vector o, r243SenaryIter o (TreeN.succ r247Three) X = X) := by
  intro h
  apply r243_senary_not_one o
  intro x y
  have he := h (r243SenaryPlane o x y)
  change r243SenaryIter o TreeN.one (r243SenaryIter o r247Three (r243SenaryPlane o x y)) = _ at he
  have h3 : r243SenaryIter o r247Three (r243SenaryPlane o x y) = r243SenaryPlane o x y := r243_senary_three_steps o x y
  rw [h3] at he
  exact he

theorem r247_senary_not_five (o : OmegaNode TreeN.zero) :
    ¬ (∀ X : R174Vector o, r243SenaryIter o (TreeN.succ (TreeN.succ r247Three)) X = X) := by
  intro h
  let U := r227BranchVector o TreeN.one
  have h1 : r243SenaryIter o TreeN.one U = omegaHaarCompletion_neg o U := r247_step_zero_mode o _ _ _ (r247_senary_minus_mode o)
  have h3 : r243SenaryIter o r247Three U = omegaHaarCompletion_neg o U := r247_three_zero_mode o _ _ _ (r247_senary_minus_mode o)
  have he := h U
  change r243SenaryIter o TreeN.one (r243SenaryIter o TreeN.one (r243SenaryIter o r247Three U)) = U at he
  rw [h3] at he
  have hneg : r243SenaryIter o TreeN.one (omegaHaarCompletion_neg o U) = U := by
    change r247I o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) TreeN.one (omegaHaarCompletion_neg o U) = U
    rw [r247_iter_neg]
    change omegaHaarCompletion_neg o (r243SenaryIter o TreeN.one U) = U
    rw [h1,r247_neg_neg]
  rw [hneg,h1] at he
  exact r247_senary_minus_ne o he

end LocalStar.Rootless
