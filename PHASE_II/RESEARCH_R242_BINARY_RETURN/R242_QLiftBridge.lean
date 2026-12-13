import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R241_Q_STAGE_BRIDGE.R241C_QFormTail
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r242_cert_sub_profile : polyCheck ((PE.var TreeN.zero)+(-((PE.var TreeN.zero)+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) (-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r242_alg_sub_profile (v c d : QStar) : (v+(-(v+(c*d)))) = (-(c*d)) :=
  polyCheck_sound (ρ := lookup [v,c,d]) r242_cert_sub_profile

private theorem r242_cert_scaled_half : polyCheck (((PE.var TreeN.zero)+(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))) ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
theorem r242_alg_scaled_half (c h : QStar) : ((c+c)*h) = (c*(h+h)) :=
  polyCheck_sound (ρ := lookup [c,h]) r242_cert_scaled_half

def r242QStage (root : OmegaNode TreeN.zero) (b : TreeN) : OmegaHaarBalancedStage (TreeN.succ b) :=
  r228QStage root b (r241C_q_formTail b)

def R242QLiftFormula (root : OmegaNode TreeN.zero) (b : TreeN) : Prop :=
  (∀ w : Word (Child (r228Q b)),
    omegaHaarStagePotential root (TreeN.succ b) (r242QStage root b) (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w)))+
        r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth w))) ∧
  (∀ v : OmegaNode TreeN.zero, ¬ OmegaInCone TreeN.zero root v →
    omegaHaarStagePotential root (TreeN.succ b) (r242QStage root b) v = TreeR.ofQ (r228QConstant b))

theorem r242_q_const_bounds (b : TreeN) : (𝟘 : QStar) ≤ r228QConstant b ∧ r228QConstant b ≤ 𝟙 := by
  let m : QStar := natCast (TreeN.succ (TreeN.succ b))
  have hm : (𝟙 : QStar) ≤ m := by
    change (𝟙 : QStar) ≤ 𝟙+natCast (TreeN.succ b)
    exact TOField.le_add_of_nonneg_right (natCast_nonneg _)
  have hmn : (𝟘 : QStar) ≤ m := TOField.le_trans (TOField.le_of_lt TOField.zero_lt_one) hm
  have h : (𝟙 : QStar) ≤ (𝟙+𝟙)*m := by
    simp only [right_distrib,one_mul]
    exact TOField.le_trans hm (TOField.le_add_of_nonneg_right hmn)
  unfold r228QConstant
  constructor
  · exact TOField.le_of_lt (inv_pos (TOField.lt_of_lt_of_le TOField.zero_lt_one h))
  · have he := inv_le_inv (K := QStar) TOField.zero_lt_one h
    rw [inv_one] at he
    exact he

theorem r242_geometric_residual_sq (v c d : QStar) (hc : 𝟘 ≤ c) (hc1 : c ≤ 𝟙) (hd : 𝟘 ≤ d) :
    (TreeR.ofQ v + -TreeR.ofQ (v+c*d))*(TreeR.ofQ v + -TreeR.ofQ (v+c*d)) ≤ TreeR.ofQ d*TreeR.ofQ d := by
  have hcd : c*d ≤ d := by
    have he := TOField.mul_le_mul_of_nonneg_right hd hc1
    rw [one_mul] at he
    exact he
  have hlo : -d ≤ -(c*d) := TOField.neg_le_neg hcd
  have hhi : -(c*d) ≤ 𝟘 := by
    have he := TOField.neg_le_neg (TOField.mul_nonneg hc hd)
    rw [neg_zero] at he
    exact he
  rw [← TreeR.ofQ_neg,← TreeR.ofQ_add,r242_alg_sub_profile,← TreeR.ofQ_mul,← TreeR.ofQ_mul]
  exact TreeR.ofQ_le_ofQ (r96E_sq_le hlo hhi)

theorem r242_q_sectorStage (p root : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector p)
    (hf : R242QLiftFormula root b)
    (hX : ∀ w : Word (Child (r228Q b)), r241SectorInput p ⟨root,TreeN.succ b⟩ X (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w))))) :
    omegaHaarCompletion_sectorStage p ⟨root,TreeN.succ b⟩ X = r242QStage root b := by
  apply r241_sectorStage_of_geometric
  intro w
  dsimp only
  rw [hX w,hf.1 w]
  exact r242_geometric_residual_sq _ _ _ (r242_q_const_bounds b).1 (r242_q_const_bounds b).2 (omegaNoteDecay_nonneg _ _)

theorem r242_input_scale (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : R174Vector p) (c : QStar)
    (v : OmegaNode TreeN.zero) :
    r241SectorInput p a (omegaHaarCompletion_scale p (TreeR.ofQ c) X) v = TreeR.ofQ c*r241SectorInput p a X v := by
  unfold r241SectorInput
  rw [omegaHaarCompletion_scale_pinned,omegaPinnedRealRebase_scale,omegaPinnedRealScale_potential]

theorem r242_q_projection_scaled (p root : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector p) (c : QStar)
    (hc : c ≠ 𝟘) (hf : R242QLiftFormula root b)
    (hX : ∀ w : Word (Child (r228Q b)), r241SectorInput p ⟨root,TreeN.succ b⟩ X (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (c*(r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w))))))
    (v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p ⟨root,TreeN.succ b⟩ X)).potential v =
      TreeR.ofQ c*(omegaHaarStagePotential root (TreeN.succ b) (r242QStage root b) v +
        -omegaHaarStagePotential root (TreeN.succ b) (r242QStage root b) p) := by
  let Y := omegaHaarCompletion_scale p (TreeR.ofQ (inv c)) X
  have hY : ∀ w : Word (Child (r228Q b)), r241SectorInput p ⟨root,TreeN.succ b⟩ Y (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w)))) := by
    intro w
    change r241SectorInput p ⟨root,TreeN.succ b⟩ (omegaHaarCompletion_scale p (TreeR.ofQ (inv c)) X) _ = _
    rw [r242_input_scale,hX w,← TreeR.ofQ_mul,← mul_assoc,inv_mul_cancel' hc,one_mul]
  have hs := r242_q_sectorStage p root b Y hf hY
  have hpin := r241_sector_pinned_of_stage p ⟨root,TreeN.succ b⟩ Y (r242QStage root b) hs v
  have hrec : omegaHaarCompletion_scale p (TreeR.ofQ c) Y = X := by
    change omegaHaarCompletion_scale p (TreeR.ofQ c) (omegaHaarCompletion_scale p (TreeR.ofQ (inv c)) X) = X
    rw [omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul,mul_inv_cancel' hc,TreeR.ofQ_one,omegaHaarCompletion_scale_one]
  have he := congrArg (omegaHaarCompletion_reminimize p ⟨root,TreeN.succ b⟩) hrec
  rw [omegaHaarCompletion_reminimize_scale] at he
  rw [← he,omegaHaarCompletion_scale_pinned,omegaPinnedRealScale_potential,hpin]

def r242K6 : QStar := r242C6+r242C6

theorem r242_K6_half : r242K6*r242HalfQ = r242C6 := by
  unfold r242K6
  rw [r242_alg_scaled_half]
  have h : r242HalfQ+r242HalfQ = 𝟙 := (eps_succ_add (K := QStar) TreeN.zero).trans eps_zero
  rw [h,mul_one]

theorem r242_K6_pos : (𝟘 : QStar) < r242K6 := by
  have hd := eps_pos (K := QStar) (TreeN.succ TreeN.one)
  have hh := eps_pos (K := QStar) TreeN.one
  have hC : (𝟘 : QStar) < r242C6 := by
    unfold r242C6
    exact TOField.lt_of_lt_of_le (TOField.mul_pos hd hd)
      (TOField.le_add_of_nonneg_right (TOField.mul_nonneg (TOField.le_of_lt hh) (TOField.le_of_lt hh)))
  unfold r242K6
  exact TOField.lt_of_lt_of_le hC (TOField.le_add_of_nonneg_right (TOField.le_of_lt hC))

theorem r242_q4_projection_pinned (o v : OmegaNode TreeN.zero)
    (hf : R242QLiftFormula (r240QuaternaryIndex o).root TreeN.one) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240QuaternaryIndex o) (r229Witness o))).potential v =
      omegaHaarStagePotential (r240QuaternaryIndex o).root (TreeN.succ TreeN.one) (r242QStage (r240QuaternaryIndex o).root TreeN.one) v +
        -omegaHaarStagePotential (r240QuaternaryIndex o).root (TreeN.succ TreeN.one) (r242QStage (r240QuaternaryIndex o).root TreeN.one) o := by
  have he := r242_q_projection_scaled o (r240QuaternaryIndex o).root TreeN.one (r229Witness o) 𝟙
    (LocalStar.ne_zero_of_pos (TOField.zero_lt_one (K := QStar))) hf (fun w => by rw [one_mul]; exact r242_q4_input o w) v
  rw [TreeR.ofQ_one,one_mul] at he
  exact he

theorem r242_q6_projection_pinned (o v : OmegaNode TreeN.zero)
    (hf : R242QLiftFormula (r240SenaryDepthTwoIndex o).root r241Q6Parameter) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o))).potential v =
      TreeR.ofQ r242K6*(omegaHaarStagePotential (r240SenaryDepthTwoIndex o).root (TreeN.succ r241Q6Parameter) (r242QStage (r240SenaryDepthTwoIndex o).root r241Q6Parameter) v +
        -omegaHaarStagePotential (r240SenaryDepthTwoIndex o).root (TreeN.succ r241Q6Parameter) (r242QStage (r240SenaryDepthTwoIndex o).root r241Q6Parameter) o) := by
  apply r242_q_projection_scaled o (r240SenaryDepthTwoIndex o).root r241Q6Parameter (r240DepthTwoWitness o) r242K6 (LocalStar.ne_zero_of_pos r242_K6_pos) hf
  intro w
  rw [← mul_assoc,r242_K6_half]
  exact r242_q6_input o w

end LocalStar.Rootless
