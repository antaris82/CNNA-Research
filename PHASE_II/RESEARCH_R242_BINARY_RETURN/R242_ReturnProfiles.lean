import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r242_cert_three_times_two : polyCheck (((PE.one+PE.one)*((PE.one+PE.one)+PE.one))*(PE.var TreeN.zero)) ((PE.one+PE.one)*(((PE.var TreeN.zero)+(PE.var TreeN.zero))+(PE.var TreeN.zero))) = true := by decide +kernel
private theorem r242_alg_three_times_two (l : QStar) : (((𝟙+𝟙)*((𝟙+𝟙)+𝟙))*l) = ((𝟙+𝟙)*((l+l)+l)) :=
  polyCheck_sound (ρ := lookup [l]) r242_cert_three_times_two

private theorem r242_cert_five_square : polyCheck (((((PE.one+PE.one)+PE.one)+PE.one)+PE.one)*((PE.var TreeN.zero)*(PE.var TreeN.zero))) (((PE.var TreeN.zero)*(PE.var TreeN.zero))+(((PE.var TreeN.zero)+(PE.var TreeN.zero))*((PE.var TreeN.zero)+(PE.var TreeN.zero)))) = true := by decide +kernel
private theorem r242_alg_five_square (d : QStar) : (((((𝟙+𝟙)+𝟙)+𝟙)+𝟙)*(d*d)) = ((d*d)+((d+d)*(d+d))) :=
  polyCheck_sound (ρ := lookup [d]) r242_cert_five_square

private theorem r242_cert_double_prod : polyCheck ((PE.one+PE.one)*((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))) (((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))+((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r242_alg_double_prod (a b : QStar) : ((𝟙+𝟙)*(a+b)) = ((a+b)+(a+b)) :=
  polyCheck_sound (ρ := lookup [a,b]) r242_cert_double_prod

private theorem r242_cert_scale_reorder : polyCheck ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) ((PE.var (TreeN.succ TreeN.zero))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r242_alg_scale_reorder (a b c : QStar) : (a*(b*c)) = (b*(a*c)) :=
  polyCheck_sound (ρ := lookup [a,b,c]) r242_cert_scale_reorder

private theorem r242_cert_scaled_sub : polyCheck ((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) ((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem r242_alg_scaled_sub (c h d e : QStar) : (c*((h+d)+(-e))) = (((c*h)+(c*d))+(-(c*e))) :=
  polyCheck_sound (ρ := lookup [c,h,d,e]) r242_cert_scaled_sub

private theorem r242_cert_q4_err : polyCheck (((((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-(PE.var (TreeN.succ TreeN.zero))))+(-(((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))+(PE.var (TreeN.succ TreeN.zero))))) (((PE.var TreeN.zero)+(-(((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ TreeN.zero)))))+((-(((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem r242_alg_q4_err (h l e D : QStar) : ((((h*(𝟙+(-e)))+(l*D))+(-l))+(-((l*(𝟙+(-(h*e))))+l))) = ((h+(-((l+l)+l)))+((-((h*(𝟙+(-l)))*e))+(l*D))) :=
  polyCheck_sound (ρ := lookup [h,l,e,D]) r242_cert_q4_err

private theorem r242_cert_q4_out : polyCheck (PE.zero+(-(((PE.var TreeN.zero)*(-(PE.one+(-(PE.var (TreeN.succ TreeN.zero))))))+(PE.var TreeN.zero)))) (-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r242_alg_q4_out (l e : QStar) : (𝟘+(-((l*(-(𝟙+(-e))))+l))) = (-(l*e)) :=
  polyCheck_sound (ρ := lookup [l,e]) r242_cert_q4_out

private theorem r242_cert_q6_inside : polyCheck (((((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-(PE.var (TreeN.succ TreeN.zero))))+(-(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.one+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.one+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))+(PE.var (TreeN.succ TreeN.zero))))) (((((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-(PE.var (TreeN.succ TreeN.zero))))+(((-((PE.var TreeN.zero)+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by decide +kernel
private theorem r242_alg_q6_inside (C B d h e D : QStar) : ((((C*(𝟙+(-e)))+(B*D))+(-B))+(-((d*((d*(𝟙+(-(d*e))))+(h*(𝟙+(-(h*e))))))+B))) = ((((C+(-B))+(-(d*(d+h))))+(-B))+(((-(C+(-(d*((d*d)+(h*h))))))*e)+(B*D))) :=
  polyCheck_sound (ρ := lookup [C,B,d,h,e,D]) r242_cert_q6_inside

private theorem r242_cert_q6_const : polyCheck ((((((PE.var TreeN.zero)*(PE.var TreeN.zero))+(PE.var TreeN.zero))+(-((PE.var TreeN.zero)*(PE.var TreeN.zero))))+(-((PE.var TreeN.zero)*((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero))))))+(-((PE.var TreeN.zero)*(PE.var TreeN.zero)))) ((PE.var TreeN.zero)*(PE.one+(-(((PE.var TreeN.zero)+(PE.var TreeN.zero))+(PE.var (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r242_alg_q6_const (d h : QStar) : (((((d*d)+d)+(-(d*d)))+(-(d*(d+h))))+(-(d*d))) = (d*(𝟙+(-((d+d)+h)))) :=
  polyCheck_sound (ρ := lookup [d,h]) r242_cert_q6_const

private theorem r242_cert_q6_out1 : polyCheck (PE.zero+(-(((PE.var TreeN.zero)*((PE.var TreeN.zero)*(-(PE.one+(-(PE.var (TreeN.succ TreeN.zero)))))))+((PE.var TreeN.zero)*(PE.var TreeN.zero))))) (-(((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r242_alg_q6_out1 (d e : QStar) : (𝟘+(-((d*(d*(-(𝟙+(-e)))))+(d*d)))) = (-((d*d)*e)) :=
  polyCheck_sound (ρ := lookup [d,e]) r242_cert_q6_out1

private theorem r242_cert_q6_out01 : polyCheck (PE.zero+(-(((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.one+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))+((PE.var (TreeN.succ TreeN.zero))*(-(PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))))))+((PE.var TreeN.zero)*(PE.var TreeN.zero))))) ((-((PE.var TreeN.zero)*(((PE.var TreeN.zero)+(PE.var TreeN.zero))+(-(PE.var (TreeN.succ TreeN.zero))))))+(-(((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))+(-((PE.var TreeN.zero)*(PE.var TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r242_alg_q6_out01 (d h e : QStar) : (𝟘+(-((d*((d*(𝟙+(-(d*e))))+(h*(-(𝟙+(-(h*e)))))))+(d*d)))) = ((-(d*((d+d)+(-h))))+(-((d*((h*h)+(-(d*d))))*e))) :=
  polyCheck_sound (ρ := lookup [d,h,e]) r242_cert_q6_out01

private theorem r242_cert_factor : polyCheck ((PE.var TreeN.zero)+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero)))) ((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r242_alg_factor (a b : QStar) : (a+(-(b*a))) = (a*(𝟙+(-b))) :=
  polyCheck_sound (ρ := lookup [a,b]) r242_cert_factor

private theorem r242_cert_neg_prod : polyCheck ((-(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))) (-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r242_alg_neg_prod (a b : QStar) : ((-a)*b) = (-(a*b)) :=
  polyCheck_sound (ρ := lookup [a,b]) r242_cert_neg_prod

theorem r242_half_twice : r242HalfQ+r242HalfQ = 𝟙 :=
  (eps_succ_add (K := QStar) TreeN.zero).trans eps_zero

theorem r242_quarter_twice : r242QuarterQ+r242QuarterQ = r242HalfQ := eps_succ_add TreeN.one

theorem r242_half_sq : r242HalfQ*r242HalfQ = r242QuarterQ := (eps_add TreeN.one TreeN.one).symm

theorem r242_const4 : r228QConstant TreeN.one = r240LambdaQ4 := by
  unfold r228QConstant r240LambdaQ4
  have h : natCast (K := QStar) (TreeN.succ TreeN.one) = 𝟙+𝟙 := by
    change 𝟙+natCast TreeN.one = _
    rw [TOField.natCast_one]
  rw [← h,← TOField.natCast_mul] <;> rfl

theorem r242_q4_boundary_balance : r242HalfQ = r240LambdaQ4+r240LambdaQ4+r240LambdaQ4 := by
  let l := r240LambdaQ4
  have hl : ((𝟙+𝟙)*(𝟙+𝟙+𝟙))*l = (𝟙 : QStar) := by
    have he : ((𝟙+𝟙)*(𝟙+𝟙+𝟙) : QStar) = natCast r240SixN := by
      rw [← r241_alg_n3]
      have h : natCast (K := QStar) (TreeN.succ TreeN.one) = 𝟙+𝟙 := by
        change 𝟙+natCast TreeN.one = _
        rw [TOField.natCast_one]
      rw [← h,← TOField.natCast_mul] <;> rfl
    rw [he]
    exact mul_inv_cancel' (natCast_succ_ne_zero _)
  rw [r242_alg_three_times_two] at hl
  have h2 : ((𝟙+𝟙):QStar)*r242HalfQ = 𝟙 := by
    simp only [right_distrib,one_mul,r242_half_twice]
  have hpos : (𝟘 : QStar) < 𝟙+𝟙 := TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right (TOField.le_of_lt TOField.zero_lt_one))
  exact mul_left_cancel' (LocalStar.ne_zero_of_pos hpos) (h2.trans hl.symm)

theorem r242_q6_scaled_const : r242K6*r228QConstant r241Q6Parameter = r242QuarterQ*r242QuarterQ := by
  let m : QStar := natCast (TreeN.succ (TreeN.succ r241Q6Parameter))
  let d := r242QuarterQ
  have hm : m = 𝟙+𝟙+𝟙+𝟙+𝟙 := r241_alg_n5
  have hprod : m*(d*d) = d*d+r242HalfQ*r242HalfQ := by
    rw [hm,r242_alg_five_square,r242_quarter_twice]
  have hden : (𝟘 : QStar) < (𝟙+𝟙)*m := TOField.mul_pos
    (TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right (TOField.le_of_lt TOField.zero_lt_one)))
    (natCast_pos (TreeN.zero_lt_succ _))
  have hK : ((𝟙+𝟙)*m)*(d*d) = r242K6 := by
    rw [mul_assoc,hprod,r242_alg_double_prod] <;> rfl
  have hdenne := LocalStar.ne_zero_of_pos hden
  apply mul_left_cancel' hdenne
  change ((𝟙+𝟙)*m)*(r242K6*inv ((𝟙+𝟙)*m)) = _
  rw [r242_alg_scale_reorder,mul_inv_cancel' hdenne,mul_one,hK]

theorem r242_q_word_node (root : OmegaNode TreeN.zero) (b : TreeN) (w : Word (Child (TreeN.succ TreeN.one))) :
    omegaSelectedWordNode TreeN.zero root (r228QWord b w) = omegaSelectedWordNode TreeN.zero root w :=
  omegaSelectedWordNode_embedding TreeN.zero root _ _ (r228QChild b) (fun _ => rfl) w

theorem r242_q_wordOmega (b : TreeN) (w : Word (Child (TreeN.succ TreeN.one))) :
    ArityEmbedding.wordOmega (r228QWord b w) = ArityEmbedding.wordOmega w := by
  induction w with
  | nil => rfl
  | cons c w ih => exact congrArg (List.cons c.idx) ih

theorem r242_q_stage_binary (root : OmegaNode TreeN.zero) (b : TreeN) (w : Word (Child (TreeN.succ TreeN.one)))
    (hf : R242QLiftFormula root b) :
    omegaHaarStagePotential root (TreeN.succ b) (r242QStage root b) (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (Word.depth w))+
        r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth w)) := by
  rw [← r242_q_word_node root b w,hf.1 (r228QWord b w),r242_q_wordOmega,r228_q_word_depth]
  unfold r242Scan
  rw [omegaSectorScan_selected]

theorem r242_binary_mode_suffix (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) :
    r242BinaryMode o (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      (if c.idx = TreeN.zero then 𝟙 else -𝟙)*(𝟙 + -eps (K := QStar) (TreeN.succ (Word.depth s))) := by
  unfold r242BinaryMode
  rw [omegaShiftedHaarMode_selected,omegaSectorFirst_wordOmega_suffix s [] c,r96E_depth_last]
  change omegaNoteSectorProfile TreeN.one (TreeN.succ (Word.depth s))
    (omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude c.idx) = _
  rw [show omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude c.idx = omegaHaarWitnessBinaryAmplitude c from
    congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.zero omegaHaarWitnessBinaryAmplitude) c]
  unfold omegaHaarWitnessBinaryAmplitude omegaNoteSectorProfile
  rw [r96D_decay1]

theorem r242_binary_node_zero (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one))) :
    omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b]) = omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) s := by
  rw [omegaSelectedWordNode_appL] <;> rfl

theorem r242_binary_node_two_zeros (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one))) :
    omegaSelectedWordNode TreeN.zero o (appL (appL s [r96D_c0b]) [r96D_c0b]) =
      omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero) s := by
  rw [r242_binary_node_zero,r242_binary_node_zero]

theorem r242_depth_two_exterior_root (o : OmegaNode TreeN.zero) :
    ¬ OmegaInCone TreeN.zero (r240SenaryDepthTwoIndex o).root o := by
  intro h
  exact omega_not_inCone_child_parent TreeN.zero o TreeN.zero
    (omegaConfluentCone_trans (omegaStep TreeN.zero o TreeN.zero) (r240SenaryDepthTwoIndex o).root o ⟨[TreeN.zero],rfl⟩ h)

theorem r242_binary_input_pinned (o v : OmegaNode TreeN.zero) (X : R174Vector o) :
    r241SectorInput o (omegaHaarWitnessBinaryIndex o) X v = (omegaHaarNamedEnergyCompletion_pinned o X).potential v := by
  unfold r241SectorInput
  change (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned o X) o).potential v = _
  rw [omegaPinnedRealRebase_id]

theorem r242_q4_pure_pinned (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (hf : R242QLiftFormula (r240QuaternaryIndex o).root TreeN.one) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240QuaternaryIndex o) (r229Witness o))).potential
      (omegaSelectedWordNode TreeN.zero (r240QuaternaryIndex o).root s) =
    TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (Word.depth s))+
      r240LambdaQ4*omegaNoteDecay (TreeN.succ (TreeN.succ TreeN.one)) (Word.depth s)+ -r240LambdaQ4) := by
  rw [r242_q4_projection_pinned o _ hf,r242_q_stage_binary _ _ s hf,
    hf.2 o (omega_not_inCone_child_parent TreeN.zero o TreeN.zero),r242_const4,← TreeR.ofQ_neg,← TreeR.ofQ_add]

theorem r242_q4_exterior_pinned (o v : OmegaNode TreeN.zero)
    (hf : R242QLiftFormula (r240QuaternaryIndex o).root TreeN.one)
    (hv : ¬ OmegaInCone TreeN.zero (r240QuaternaryIndex o).root v) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240QuaternaryIndex o) (r229Witness o))).potential v = 𝟘 := by
  rw [r242_q4_projection_pinned o v hf,hf.2 v hv,hf.2 o (omega_not_inCone_child_parent TreeN.zero o TreeN.zero),add_neg_cancel]

theorem r242_q6_pure_pinned (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (hf : R242QLiftFormula (r240SenaryDepthTwoIndex o).root r241Q6Parameter) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o))).potential
      (omegaSelectedWordNode TreeN.zero (r240SenaryDepthTwoIndex o).root s) =
    TreeR.ofQ (r242C6*(𝟙 + -eps (K := QStar) (Word.depth s))+
      (r242QuarterQ*r242QuarterQ)*omegaNoteDecay (TreeN.succ (TreeN.succ r241Q6Parameter)) (Word.depth s)+ -(r242QuarterQ*r242QuarterQ)) := by
  rw [r242_q6_projection_pinned o _ hf,r242_q_stage_binary _ _ s hf,hf.2 o (r242_depth_two_exterior_root o),
    ← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul,r242_alg_scaled_sub,
    ← mul_assoc r242K6 r242HalfQ,← mul_assoc r242K6 (r228QConstant r241Q6Parameter),r242_K6_half,r242_q6_scaled_const]

theorem r242_q6_exterior_pinned (o v : OmegaNode TreeN.zero)
    (hf : R242QLiftFormula (r240SenaryDepthTwoIndex o).root r241Q6Parameter)
    (hv : ¬ OmegaInCone TreeN.zero (r240SenaryDepthTwoIndex o).root v) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o))).potential v = 𝟘 := by
  rw [r242_q6_projection_pinned o v hf,hf.2 v hv,hf.2 o (r242_depth_two_exterior_root o),add_neg_cancel,mul_zero]

def r242Q4Error (o v : OmegaNode TreeN.zero) : TreeR QStar :=
  r241SectorInput o (omegaHaarWitnessBinaryIndex o) (omegaHaarCompletion_reminimize o (r240QuaternaryIndex o) (r229Witness o)) v +
    -(r241SectorInput o (omegaHaarWitnessBinaryIndex o) (omegaHaarCompletion_scale o (TreeR.ofQ r240LambdaQ4) (r229Witness o)) v + TreeR.ofQ r240LambdaQ4)

def r242Q6Error (o v : OmegaNode TreeN.zero) : TreeR QStar :=
  r241SectorInput o (omegaHaarWitnessBinaryIndex o) (omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o)) v +
    -(r241SectorInput o (omegaHaarWitnessBinaryIndex o) (omegaHaarCompletion_scale o (TreeR.ofQ r240LambdaQ6) (r240DepthTwoWitness o)) v + TreeR.ofQ (r242QuarterQ*r242QuarterQ))

theorem r242_q4_error_pinned (o v : OmegaNode TreeN.zero) :
    r242Q4Error o v = (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240QuaternaryIndex o) (r229Witness o))).potential v +
      -TreeR.ofQ (r240LambdaQ4*r242BinaryMode o v+r240LambdaQ4) := by
  unfold r242Q4Error
  rw [r242_input_scale,r242_binary_input_pinned,r242_binary_input_pinned,r242_witness_pinned,← TreeR.ofQ_mul,← TreeR.ofQ_add]

theorem r242_q6_error_pinned (o v : OmegaNode TreeN.zero) :
    r242Q6Error o v = (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o))).potential v +
      -TreeR.ofQ (r242QuarterQ*r242DepthTwoMode o v+r242QuarterQ*r242QuarterQ) := by
  unfold r242Q6Error
  rw [r242_input_scale,r242_binary_input_pinned,r242_binary_input_pinned,r242_depth_two_pinned,← TreeR.ofQ_mul,← TreeR.ofQ_add]

theorem r242_q4_inside_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (hf : R242QLiftFormula (r240QuaternaryIndex o).root TreeN.one) :
    r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b])) =
      TreeR.ofQ (-(r242HalfQ*(𝟙 + -r240LambdaQ4)*eps (K := QStar) (Word.depth s))+
        r240LambdaQ4*omegaNoteDecay (TreeN.succ (TreeN.succ TreeN.one)) (Word.depth s)) := by
  rw [r242_q4_error_pinned,r242_binary_mode_suffix,ite_eq_left (show r96D_c0b.idx = TreeN.zero from rfl),one_mul,r242_eps_succ,r242_binary_node_zero,
    show omegaStep TreeN.zero o TreeN.zero = (r240QuaternaryIndex o).root from rfl,
    r242_q4_pure_pinned o s hf,← TreeR.ofQ_neg,← TreeR.ofQ_add,r242_alg_q4_err]
  have hc : r242HalfQ + -(r240LambdaQ4+r240LambdaQ4+r240LambdaQ4) = 𝟘 := by
    rw [r242_q4_boundary_balance,add_neg_cancel]
  rw [hc,zero_add]

theorem r242_q4_outside_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero)
    (hf : R242QLiftFormula (r240QuaternaryIndex o).root TreeN.one) :
    r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      TreeR.ofQ (-(r240LambdaQ4*eps (K := QStar) (TreeN.succ (Word.depth s)))) := by
  rw [r242_q4_error_pinned,r242_binary_mode_suffix,ite_eq_right hc,r242_alg_neg_prod,one_mul,
    r242_q4_exterior_pinned o _ hf (r96E_node_out o s c hc),← TreeR.ofQ_zero,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r242_alg_q4_out _ _)

theorem r242_depth_two_mode_suffix (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) :
    r242DepthTwoMode o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) [r96D_c0b])) =
      r242QuarterQ*(𝟙 + -(r242QuarterQ*eps (K := QStar) (Word.depth s)))+
      r242HalfQ*((if c.idx = TreeN.zero then 𝟙 else -𝟙)*(𝟙 + -(r242HalfQ*eps (K := QStar) (Word.depth s)))) := by
  unfold r242DepthTwoMode
  rw [r242_binary_mode_suffix o (appL s [c]) r96D_c0b,ite_eq_left (show r96D_c0b.idx = TreeN.zero from rfl),one_mul,r96E_depth_last,r242_eps_two_succ,
    r242_binary_node_zero,r242_binary_mode_suffix,r242_eps_succ]

theorem r242_q6_inside_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (hf : R242QLiftFormula (r240SenaryDepthTwoIndex o).root r241Q6Parameter) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [r96D_c0b]) [r96D_c0b])) =
      TreeR.ofQ (-(r242C6*(𝟙 + -r242QuarterQ)*eps (K := QStar) (Word.depth s))+
        (r242QuarterQ*r242QuarterQ)*omegaNoteDecay (TreeN.succ (TreeN.succ r241Q6Parameter)) (Word.depth s)) := by
  rw [r242_q6_error_pinned,r242_depth_two_mode_suffix,ite_eq_left (show r96D_c0b.idx = TreeN.zero from rfl),one_mul,r242_binary_node_two_zeros,
    show omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero = (r240SenaryDepthTwoIndex o).root from rfl,
    r242_q6_pure_pinned o s hf,
    ← TreeR.ofQ_neg,← TreeR.ofQ_add,r242_alg_q6_inside]
  have hc : r242C6 + -(r242QuarterQ*r242QuarterQ) + -(r242QuarterQ*(r242QuarterQ+r242HalfQ)) + -(r242QuarterQ*r242QuarterQ) = 𝟘 := by
    unfold r242C6
    rw [r242_half_sq,r242_alg_q6_const,r242_quarter_twice,r242_half_twice,add_neg_cancel,mul_zero]
  rw [hc,zero_add]
  change TreeR.ofQ ((-(r242C6 + -(r242QuarterQ*r242C6)))*eps (K := QStar) (Word.depth s) + _) = _
  rw [r242_alg_factor,r242_alg_neg_prod]

theorem r242_q6_outside_first (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    ¬ OmegaInCone TreeN.zero (r240SenaryDepthTwoIndex o).root (omegaSelectedWordNode TreeN.zero o (appL s [c])) := by
  intro h
  exact r96E_node_out o s c hc (omegaConfluentCone_trans (omegaStep TreeN.zero o TreeN.zero)
    (r240SenaryDepthTwoIndex o).root _ ⟨[TreeN.zero],rfl⟩ h)

theorem r242_q6_outside_second (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    ¬ OmegaInCone TreeN.zero (r240SenaryDepthTwoIndex o).root (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) [r96D_c0b])) := by
  rw [r242_binary_node_zero]
  exact r96E_node_out (omegaStep TreeN.zero o TreeN.zero) s c hc

theorem r242_q6_outside_first_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero)
    (hf : R242QLiftFormula (r240SenaryDepthTwoIndex o).root r241Q6Parameter) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      TreeR.ofQ (-(r242QuarterQ*r242QuarterQ*eps (K := QStar) (TreeN.succ (Word.depth s)))) := by
  rw [r242_q6_error_pinned,r242_q6_exterior_pinned o _ hf (r242_q6_outside_first o s c hc)]
  unfold r242DepthTwoMode
  rw [r242_binary_mode_suffix,ite_eq_right hc,r242_alg_neg_prod,one_mul,
    r242_binary_mode_exterior _ _ (r96E_node_out o s c hc),mul_zero,add_zero,← TreeR.ofQ_zero,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r242_alg_q6_out1 _ _)

theorem r242_q6_outside_second_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero)
    (hf : R242QLiftFormula (r240SenaryDepthTwoIndex o).root r241Q6Parameter) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) [r96D_c0b])) =
      TreeR.ofQ (-(r242QuarterQ*(r242HalfQ*r242HalfQ + -(r242QuarterQ*r242QuarterQ))*eps (K := QStar) (Word.depth s))) := by
  rw [r242_q6_error_pinned,r242_q6_exterior_pinned o _ hf (r242_q6_outside_second o s c hc),r242_depth_two_mode_suffix,ite_eq_right hc,
    r242_alg_neg_prod,one_mul,← TreeR.ofQ_zero,← TreeR.ofQ_neg,← TreeR.ofQ_add,r242_alg_q6_out01,r242_quarter_twice,add_neg_cancel,mul_zero,neg_zero,zero_add]

end LocalStar.Rootless
