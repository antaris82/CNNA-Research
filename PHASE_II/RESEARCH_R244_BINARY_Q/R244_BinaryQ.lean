import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_GaugeReturn
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R242_BINARY_RETURN.R242C_QLift
import RESEARCH_R243_CONCRETE_MODES.R243C_ModeNoncommute

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r244_cert_assoc_ml : polyCheck ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero)))) = true := by decide +kernel
private theorem r244_alg_assoc_ml (m h c n : QStar) : (m*(h*(c*n))) = (n*(h*(c*m))) :=
  polyCheck_sound (ρ := lookup [m,h,c,n]) r244_cert_assoc_ml

private theorem r244_cert_trace : polyCheck ((PE.var TreeN.zero)*((((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero)))+(-PE.one))+(((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero)))+(-PE.one)))) (((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+(((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))+(-((PE.var TreeN.zero)+(PE.var TreeN.zero)))) = true := by decide +kernel
private theorem r244_alg_trace (m l : QStar) : (m*((((𝟙+𝟙)*l)+(-𝟙))+(((𝟙+𝟙)*l)+(-𝟙)))) = ((((m*l)+(m*l))+((m*l)+(m*l)))+(-(m+m))) :=
  polyCheck_sound (ρ := lookup [m,l]) r244_cert_trace

private theorem r244_cert_trace_end : polyCheck ((PE.var TreeN.zero)+(-((PE.one+(PE.var TreeN.zero))+(PE.one+(PE.var TreeN.zero))))) (-(PE.one+(PE.one+(PE.var TreeN.zero)))) = true := by decide +kernel
private theorem r244_alg_trace_end (n : QStar) : (n+(-((𝟙+n)+(𝟙+n)))) = (-(𝟙+(𝟙+n))) :=
  polyCheck_sound (ρ := lookup [n]) r244_cert_trace_end

private theorem r244_cert_bezout : polyCheck (((-(PE.one+(PE.var TreeN.zero)))*(-PE.one))+((PE.var TreeN.zero)*(-PE.one))) PE.one = true := by decide +kernel
private theorem r244_alg_bezout (d : TreeZ) : (((-(𝟙+d))*(-𝟙))+(d*(-𝟙))) = 𝟙 :=
  polyCheck_sound (ρ := lookup [d]) r244_cert_bezout

def r244Index (o : OmegaNode TreeN.zero) (b : TreeN) : OmegaHaarAnchorIndex :=
  ⟨omegaStep TreeN.zero o TreeN.zero, TreeN.succ b⟩

def r244Lambda (b : TreeN) : QStar :=
  r242HalfQ*(r228QConstant b*natCast (TreeN.succ b))

theorem r244_input_raw (o : OmegaNode TreeN.zero) (b : TreeN) (w : Word TreeN) :
    r241SectorInput o (r244Index o b) (r229Witness o)
      (omegaDescend TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w) =
    TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan w))) :=
  r242_q4_input_raw o w

theorem r244_input (o : OmegaNode TreeN.zero) (b : TreeN) (w : Word (Child (r228Q b))) :
    r241SectorInput o (r244Index o b) (r229Witness o)
      (omegaSelectedWordNode TreeN.zero (r244Index o b).root w) =
    TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w)))) :=
  r244_input_raw o b (ArityEmbedding.wordOmega w)

theorem r244_stage (o : OmegaNode TreeN.zero) (b : TreeN) :
    omegaHaarCompletion_sectorStage o (r244Index o b) (r229Witness o) = r242QStage (r244Index o b).root b :=
  r242_q_sectorStage o (r244Index o b).root b (r229Witness o) (r242C_qLiftFormula _ b) (r244_input o b)

theorem r244_projection_pinned (o v : OmegaNode TreeN.zero) (b : TreeN) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r244Index o b) (r229Witness o))).potential v =
      omegaHaarStagePotential (r244Index o b).root (TreeN.succ b) (r242QStage (r244Index o b).root b) v +
        -omegaHaarStagePotential (r244Index o b).root (TreeN.succ b) (r242QStage (r244Index o b).root b) o :=
  r241_sector_pinned_of_stage o (r244Index o b) (r229Witness o) _ (r244_stage o b) v

theorem r244_pure_pinned (o : OmegaNode TreeN.zero) (b : TreeN) (s : Word (Child (TreeN.succ TreeN.one))) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r244Index o b) (r229Witness o))).potential
      (omegaSelectedWordNode TreeN.zero (r244Index o b).root s) =
    TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (Word.depth s))+
      r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth s)+ -r228QConstant b) := by
  have hf := r242C_qLiftFormula (r244Index o b).root b
  rw [r244_projection_pinned,r242_q_stage_binary _ _ s hf,
    hf.2 o (omega_not_inCone_child_parent TreeN.zero o TreeN.zero),← TreeR.ofQ_neg,← TreeR.ofQ_add]

theorem r244_exterior_pinned (o v : OmegaNode TreeN.zero) (b : TreeN)
    (hv : ¬ OmegaInCone TreeN.zero (r244Index o b).root v) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r244Index o b) (r229Witness o))).potential v = 𝟘 := by
  have hf := r242C_qLiftFormula (r244Index o b).root b
  rw [r244_projection_pinned,hf.2 v hv,hf.2 o (omega_not_inCone_child_parent TreeN.zero o TreeN.zero),add_neg_cancel]

def r244Error (o : OmegaNode TreeN.zero) (b : TreeN) (v : OmegaNode TreeN.zero) : TreeR QStar :=
  r241SectorInput o (omegaHaarWitnessBinaryIndex o) (omegaHaarCompletion_reminimize o (r244Index o b) (r229Witness o)) v +
    -(r241SectorInput o (omegaHaarWitnessBinaryIndex o) (omegaHaarCompletion_scale o (TreeR.ofQ (r244Lambda b)) (r229Witness o)) v + TreeR.ofQ (r244Lambda b))

theorem r244_error_pinned (o v : OmegaNode TreeN.zero) (b : TreeN) :
    r244Error o b v = (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r244Index o b) (r229Witness o))).potential v +
      -TreeR.ofQ (r244Lambda b*r242BinaryMode o v+r244Lambda b) := by
  unfold r244Error
  rw [r242_input_scale,r242_binary_input_pinned,r242_binary_input_pinned,r242_witness_pinned,← TreeR.ofQ_mul,← TreeR.ofQ_add]

theorem r244_const_pos (b : TreeN) : (𝟘 : QStar) < r228QConstant b := by
  unfold r228QConstant
  apply inv_pos
  apply TOField.mul_pos
  · have h := TOField.lt_add_of_pos_right (x := (𝟙 : QStar)) TOField.zero_lt_one
    exact TOField.lt_trans TOField.zero_lt_one h
  · exact natCast_pos (TreeN.zero_lt_succ _)

theorem r244_const_balance (b : TreeN) :
    r228QConstant b + r228QConstant b*natCast (TreeN.succ b) = r242HalfQ := by
  have h := r242C_const_half b
  change r228QConstant b*(𝟙+natCast (TreeN.succ b)) = r242HalfQ at h
  rw [left_distrib,mul_one] at h
  exact h

theorem r244_lambda_double (b : TreeN) : r244Lambda b+r244Lambda b = r228QConstant b*natCast (TreeN.succ b) := by
  unfold r244Lambda
  rw [← right_distrib,r242_half_twice,one_mul]

theorem r244_boundary_balance (b : TreeN) : r228QConstant b+(r244Lambda b+r244Lambda b) = r242HalfQ := by
  rw [r244_lambda_double]
  exact r244_const_balance b

theorem r244_lambda_pos (b : TreeN) : (𝟘 : QStar) < r244Lambda b :=
  TOField.mul_pos (eps_pos _) (TOField.mul_pos (r244_const_pos b) (natCast_pos (TreeN.zero_lt_succ _)))

theorem r244_lambda_le_quarter (b : TreeN) : r244Lambda b ≤ r242QuarterQ := by
  have h : r228QConstant b*natCast (TreeN.succ b) ≤ r242HalfQ := by
    rw [← r244_const_balance b,add_comm (r228QConstant b)]
    exact TOField.le_add_of_nonneg_right (TOField.le_of_lt (r244_const_pos b))
  have hh := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) TreeN.one) h
  rw [r242_half_sq] at hh
  exact hh

theorem r244_lambda_factor_pos (b : TreeN) : (𝟘 : QStar) < (𝟙 + -r244Lambda b)*r244Lambda b := by
  have hq : r242QuarterQ < (𝟙 : QStar) := TOField.lt_of_lt_of_le (eps_succ_lt TreeN.one) (eps_le_one _)
  have hl := TOField.lt_of_le_of_lt (r244_lambda_le_quarter b) hq
  have hp := TOField.add_lt_add_right (-r244Lambda b) hl
  rw [add_neg_cancel] at hp
  exact TOField.mul_pos hp (r244_lambda_pos b)

theorem r244_lambda_times_den (b : TreeN) :
    natCast (TreeN.succ (TreeN.succ b))*r244Lambda b = natCast (TreeN.succ b)*r242QuarterQ := by
  unfold r244Lambda
  rw [r244_alg_assoc_ml,r242C_const_half,r242_half_sq]

theorem r244_trace_Q (b : TreeN) :
    natCast (TreeN.succ (TreeN.succ b))*(((𝟙+𝟙)*r244Lambda b + -𝟙)+((𝟙+𝟙)*r244Lambda b + -𝟙)) =
      -(natCast (K := QStar) (r228Q b)) := by
  let a : QStar := natCast (TreeN.succ b)
  have h1 : a*r242QuarterQ+a*r242QuarterQ = a*r242HalfQ := by
    rw [← left_distrib,r242_quarter_twice]
  have h2 : a*r242HalfQ+a*r242HalfQ = a := by
    rw [← left_distrib,r242_half_twice,mul_one]
  rw [r244_alg_trace,r244_lambda_times_den]
  change ((a*r242QuarterQ+a*r242QuarterQ)+(a*r242QuarterQ+a*r242QuarterQ)) +
    -(natCast (K := QStar) (TreeN.succ (TreeN.succ b))+natCast (TreeN.succ (TreeN.succ b))) = _
  rw [h1,h2]
  change natCast (K := QStar) (TreeN.succ b) + -((𝟙+natCast (TreeN.succ b))+(𝟙+natCast (TreeN.succ b))) = _
  exact r244_alg_trace_end _

theorem r244_trace (b : TreeN) (r : TreeR QStar) :
    r235Embed (TreeZ.ofN (TreeN.succ (TreeN.succ b)))*((r240ModeCoord (TreeR.ofQ (r244Lambda b)) r).1+
      (r240ModeCoord (TreeR.ofQ (r244Lambda b)) r).1) = r235Embed (-TreeZ.ofN (r228Q b)) := by
  have h := congrArg (TreeR.ofQ (K := QStar)) (r244_trace_Q b)
  rw [TreeQ.natCast_eq_ofZ (TreeN.succ (TreeN.succ b)),TreeQ.natCast_eq_ofZ (r228Q b)] at h
  simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one] at h
  rw [r235_embed_neg]
  exact h

theorem r244_bezout (b : TreeN) : ∃ u v : TreeZ,
    (-TreeZ.ofN (r228Q b))*u+TreeZ.ofN (TreeN.succ (TreeN.succ b))*v = 𝟙 := by
  refine ⟨-𝟙,-𝟙,?_⟩
  have h : TreeZ.ofN (r228Q b) = 𝟙+TreeZ.ofN (TreeN.succ (TreeN.succ b)) :=
    (TreeZ.ofN_add TreeN.one (TreeN.succ (TreeN.succ b))).trans (congrArg (fun z => z+TreeZ.ofN (TreeN.succ (TreeN.succ b))) TreeZ.ofN_one)
  rw [h]
  exact r244_alg_bezout _

theorem r244_angleMode_of_null (o : OmegaNode TreeN.zero) (b : TreeN)
    (h : OmegaSelectedRealMeanSquareNull o (TreeN.succ TreeN.one) (r244Error o b)) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b)) (r229Witness o) := by
  have hU := (r96E_P55 o).1.1
  have he := r242_reminimize_of_offset_null o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarCompletion_reminimize o (r244Index o b) (r229Witness o))
    (omegaHaarCompletion_scale o (TreeR.ofQ (r244Lambda b)) (r229Witness o)) (r244Lambda b) h
  refine ⟨hU,?_⟩
  unfold omegaHaarAngle
  rw [hU,he,omegaHaarCompletion_reminimize_scale,hU]

theorem r244_no_positive_period_of_mode (o : OmegaNode TreeN.zero) (b n : TreeN)
    (h : OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b)) (r229Witness o)) :
    ¬ (∀ X : R174Vector o, omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o)
      (r244Index o b) (TreeN.succ n) X = X) :=
  r240_mode_no_positive_period o _ _ _ _ _ h (r240_rational_normalizer _ (r244_lambda_factor_pos b))
    (omegaHaarBinarySpectralVector_nonzero o) (-TreeZ.ofN (r228Q b)) b (r244_trace b _) (r244_bezout b) n

theorem r244_noncommute_of_mode (o : OmegaNode TreeN.zero) (b : TreeN)
    (h : OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b)) (r229Witness o)) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (r229Witness o) ≠ omegaHaarCompletion_zero o :=
  r243C_angleMode_noncommute o _ _ _ _ h (LocalStar.ne_zero_of_pos (r244_lambda_factor_pos b)) (r96E_P55 o).2

end LocalStar.Rootless
