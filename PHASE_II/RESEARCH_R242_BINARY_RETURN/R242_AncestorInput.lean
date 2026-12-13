import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r242_cert_cancel_const : polyCheck (((PE.var TreeN.zero)+PE.one)+(-(PE.zero+PE.one))) (PE.var TreeN.zero) = true := by decide +kernel
private theorem r242_alg_cancel_const (a : QStar) : ((a+𝟙)+(-(𝟘+𝟙))) = a :=
  polyCheck_sound (ρ := lookup [a]) r242_cert_cancel_const

private theorem r242_cert_forward1 : polyCheck ((PE.one+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))+(-(PE.one+(-(PE.var TreeN.zero))))) ((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r242_alg_forward1 (h e : QStar) : ((𝟙+(-(h*e)))+(-(𝟙+(-h)))) = (h*(𝟙+(-e))) :=
  polyCheck_sound (ρ := lookup [h,e]) r242_cert_forward1

private theorem r242_cert_forward2 : polyCheck ((((PE.var TreeN.zero)*(PE.one+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-(((PE.var TreeN.zero)*(PE.one+(-(PE.var TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-(PE.var (TreeN.succ TreeN.zero)))))))) ((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r242_alg_forward2 (d h e : QStar) : (((d*(𝟙+(-(d*e))))+(h*(𝟙+(-(h*e)))))+(-((d*(𝟙+(-d)))+(h*(𝟙+(-h)))))) = (((d*d)+(h*h))*(𝟙+(-e))) :=
  polyCheck_sound (ρ := lookup [d,h,e]) r242_cert_forward2

abbrev r242HalfQ : QStar := eps (K := QStar) TreeN.one
abbrev r242QuarterQ : QStar := eps (K := QStar) (TreeN.succ TreeN.one)
def r242C6 : QStar := r242QuarterQ*r242QuarterQ+r242HalfQ*r242HalfQ

def r242BinaryMode (o v : OmegaNode TreeN.zero) : QStar :=
  omegaShiftedHaarMode TreeN.one o
    (omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude) v

def r242DepthTwoMode (o v : OmegaNode TreeN.zero) : QStar :=
  r242QuarterQ*r242BinaryMode o v+
    r242HalfQ*r242BinaryMode (omegaStep TreeN.zero o TreeN.zero) v

def r242Scan (w : Word TreeN) : TreeN :=
  (omegaSectorScan (TreeN.succ TreeN.one) w).2

theorem r242_scan_zero_suffix (w : Word TreeN) :
    omegaSectorScan (TreeN.succ TreeN.one) (appL w [TreeN.zero]) =
      ((omegaSectorScan (TreeN.succ TreeN.one) w).1,TreeN.succ (r242Scan w)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change (if (omegaSectorScan (TreeN.succ TreeN.one) (appL w [TreeN.zero])).1 = true ∧ TreeN.PathLT c (TreeN.succ TreeN.one) then
      (true,TreeN.succ (omegaSectorScan (TreeN.succ TreeN.one) (appL w [TreeN.zero])).2)
      else (false,(omegaSectorScan (TreeN.succ TreeN.one) (appL w [TreeN.zero])).2)) = _
    rw [ih]
    by_cases h : (omegaSectorScan (TreeN.succ TreeN.one) w).1 = true ∧ TreeN.PathLT c (TreeN.succ TreeN.one)
    · rw [ite_eq_left h]
      have hs : omegaSectorScan (TreeN.succ TreeN.one) (c::w) = (true,TreeN.succ (r242Scan w)) := by
        change (if (omegaSectorScan (TreeN.succ TreeN.one) w).1 = true ∧ TreeN.PathLT c (TreeN.succ TreeN.one) then
          (true,TreeN.succ (r242Scan w)) else (false,r242Scan w)) = _
        rw [ite_eq_left h]
      change _ = ((omegaSectorScan (TreeN.succ TreeN.one) (c::w)).1,
        TreeN.succ (omegaSectorScan (TreeN.succ TreeN.one) (c::w)).2)
      rw [hs]
    · rw [ite_eq_right h]
      have hs : omegaSectorScan (TreeN.succ TreeN.one) (c::w) = (false,r242Scan w) := by
        change (if (omegaSectorScan (TreeN.succ TreeN.one) w).1 = true ∧ TreeN.PathLT c (TreeN.succ TreeN.one) then
          (true,TreeN.succ (r242Scan w)) else (false,r242Scan w)) = _
        rw [ite_eq_right h]
      change _ = ((omegaSectorScan (TreeN.succ TreeN.one) (c::w)).1,
        TreeN.succ (omegaSectorScan (TreeN.succ TreeN.one) (c::w)).2)
      rw [hs]

theorem r242_first_zero_suffix (w : Word TreeN) : omegaSectorFirst (appL w [TreeN.zero]) = TreeN.zero := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases w with
    | nil => rfl
    | cons d w => exact ih

theorem r242_eps_succ (n : TreeN) : eps (K := QStar) (TreeN.succ n) = r242HalfQ*eps n :=
  eps_add TreeN.one n

theorem r242_eps_two_succ (n : TreeN) : eps (K := QStar) (TreeN.succ (TreeN.succ n)) = r242QuarterQ*eps n :=
  eps_add (TreeN.succ TreeN.one) n

theorem r242_binary_mode_root (o : OmegaNode TreeN.zero) : r242BinaryMode o o = 𝟘 :=
  omegaShiftedHaarMode_root _ _ _

theorem r242_binary_mode_exterior (o v : OmegaNode TreeN.zero) (h : ¬ OmegaInCone TreeN.zero o v) :
    r242BinaryMode o v = 𝟘 := omegaShiftedHaarMode_exterior _ _ _ _ h

theorem r242_witness_pinned (o v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (r229Witness o)).potential v = TreeR.ofQ (r242BinaryMode o v) := by
  change (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarBinarySpectralVector o)).potential v = _
  rw [p55G_binaryVector_pinned,omegaHaarWitnessBinary_formula]
  change TreeR.ofQ (r242BinaryMode o v+𝟙) + -TreeR.ofQ (r242BinaryMode o o+𝟙) = _
  rw [r242_binary_mode_root,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r242_alg_cancel_const _)

theorem r242_branch_pinned (o v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (r227BranchVector o TreeN.zero)).potential v =
      TreeR.ofQ (r242BinaryMode (omegaStep TreeN.zero o TreeN.zero) v) := by
  unfold r227BranchVector
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_potential,r242_witness_pinned,r242_witness_pinned,
    r242_binary_mode_exterior _ o (omega_not_inCone_child_parent TreeN.zero o TreeN.zero),TreeR.ofQ_zero,neg_zero,add_zero]

theorem r242_depth_two_pinned (o v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (r240DepthTwoWitness o)).potential v = TreeR.ofQ (r242DepthTwoMode o v) := by
  unfold r240DepthTwoWitness
  rw [omegaHaarCompletion_add_pinned,omegaPinnedRealAdd_potential,omegaHaarCompletion_scale_pinned,
    omegaHaarCompletion_scale_pinned,omegaPinnedRealScale_potential,omegaPinnedRealScale_potential,
    r242_witness_pinned,r242_branch_pinned,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add] <;> rfl

theorem r242_mode_after_zero (o : OmegaNode TreeN.zero) (w : Word TreeN) :
    r242BinaryMode o (omegaDescend TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w) =
      𝟙 + -eps (K := QStar) (TreeN.succ (r242Scan w)) := by
  have he : omegaDescend TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w =
      omegaDescend TreeN.zero o (appL w [TreeN.zero]) := (omegaDescend_appL_words TreeN.zero o w [TreeN.zero]).symm
  unfold r242BinaryMode
  rw [he,omegaShiftedHaarMode_descend,r242_scan_zero_suffix,r242_first_zero_suffix]
  have ha : omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude TreeN.zero = 𝟙 :=
    (congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.zero omegaHaarWitnessBinaryAmplitude) r96D_c0b).trans (ite_eq_left rfl)
  rw [ha]
  change 𝟙*(𝟙 + -omegaNoteDecay TreeN.one (TreeN.succ (r242Scan w))) = _
  rw [r96D_decay1,one_mul]

theorem r242_mode_after_two_zeros (o : OmegaNode TreeN.zero) (w : Word TreeN) :
    r242BinaryMode o (omegaDescend TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero) w) =
      𝟙 + -eps (K := QStar) (TreeN.succ (TreeN.succ (r242Scan w))) := by
  have he : omegaDescend TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero) w =
      omegaDescend TreeN.zero (omegaStep TreeN.zero o TreeN.zero) (appL w [TreeN.zero]) :=
    (omegaDescend_appL_words TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w [TreeN.zero]).symm
  rw [he,r242_mode_after_zero]
  unfold r242Scan
  rw [r242_scan_zero_suffix] <;> rfl

theorem r242_q4_input_raw (o : OmegaNode TreeN.zero) (w : Word TreeN) :
    r241SectorInput o (r240QuaternaryIndex o) (r229Witness o)
      (omegaDescend TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w) =
    TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan w))) := by
  unfold r241SectorInput
  rw [omegaPinnedRealRebase_potential,r242_witness_pinned,r242_witness_pinned]
  change TreeR.ofQ (r242BinaryMode o (omegaDescend TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w))+
    -TreeR.ofQ (r242BinaryMode o (omegaDescend TreeN.zero (omegaStep TreeN.zero o TreeN.zero) [])) = _
  rw [r242_mode_after_zero o w,r242_mode_after_zero o []]
  change TreeR.ofQ (𝟙 + -eps (K := QStar) (TreeN.succ (r242Scan w))) + -TreeR.ofQ (𝟙 + -r242HalfQ) = _
  rw [r242_eps_succ,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r242_alg_forward1 _ _)

theorem r242_q6_input_raw (o : OmegaNode TreeN.zero) (w : Word TreeN) :
    r241SectorInput o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o)
      (omegaDescend TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero) w) =
    TreeR.ofQ (r242C6*(𝟙 + -eps (K := QStar) (r242Scan w))) := by
  unfold r241SectorInput
  rw [omegaPinnedRealRebase_potential,r242_depth_two_pinned,r242_depth_two_pinned]
  change TreeR.ofQ (r242DepthTwoMode o (omegaDescend TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero) w))+
    -TreeR.ofQ (r242DepthTwoMode o (omegaDescend TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero) [])) = _
  unfold r242DepthTwoMode
  rw [r242_mode_after_two_zeros o w,r242_mode_after_zero (omegaStep TreeN.zero o TreeN.zero) w,
    r242_mode_after_two_zeros o [],r242_mode_after_zero (omegaStep TreeN.zero o TreeN.zero) []]
  change TreeR.ofQ (r242QuarterQ*(𝟙 + -eps (K := QStar) (TreeN.succ (TreeN.succ (r242Scan w))))+
    r242HalfQ*(𝟙 + -eps (K := QStar) (TreeN.succ (r242Scan w))))+
    -TreeR.ofQ (r242QuarterQ*(𝟙 + -r242QuarterQ)+r242HalfQ*(𝟙 + -r242HalfQ)) = _
  rw [r242_eps_two_succ,r242_eps_succ,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r242_alg_forward2 _ _ _)

theorem r242_q4_input (o : OmegaNode TreeN.zero) (w : Word (Child (r228Q TreeN.one))) :
    r241SectorInput o (r240QuaternaryIndex o) (r229Witness o)
      (omegaSelectedWordNode TreeN.zero (r240QuaternaryIndex o).root w) =
    TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w)))) :=
  r242_q4_input_raw o (ArityEmbedding.wordOmega w)

theorem r242_q6_input (o : OmegaNode TreeN.zero) (w : Word (Child (r228Q r241Q6Parameter))) :
    r241SectorInput o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o)
      (omegaSelectedWordNode TreeN.zero (r240SenaryDepthTwoIndex o).root w) =
    TreeR.ofQ (r242C6*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w)))) :=
  r242_q6_input_raw o (ArityEmbedding.wordOmega w)

end LocalStar.Rootless
