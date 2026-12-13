import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix
import RESEARCH_R246_ANCESTOR_MATRIX.R246C_AncestorInvariance

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def r247ProperAncestor (π w : R246BinaryWord) : Prop :=
  ∃ s : R246BinaryWord, ∃ c : Child (TreeN.succ TreeN.one), π = appL (appL s [c]) w

abbrev r247PathIndex (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN) : OmegaHaarAnchorIndex :=
  ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩

abbrev r247PathA (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN) :=
  omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b)

abbrev r247Weight (o : OmegaNode TreeN.zero) (π w : R246BinaryWord) :=
  omegaHaarCompletion_pair o (r246CU o w) (r246CEta o π)

theorem r247_ancestor_action_of (o : OmegaNode TreeN.zero) (π w : R246BinaryWord) (b : TreeN)
    (h : r247ProperAncestor π w) :
    r247PathA o π b (r246CU o w) =
      omegaHaarCompletion_scale o (r247Weight o π w*TreeR.ofQ (r244Lambda b)) (r246CEta o π) := by
  obtain ⟨s,c,hs⟩ := h
  subst π
  exact r246C_ancestor_rank_one o s c w b

theorem r247_scale_ne (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) : r246Scale c s ≠ 𝟘 := by
  intro h
  have he := r242_alg_scaled_half (r246Coeff c s) r242HalfQ
  change r246Scale c s*r242HalfQ = r246Coeff c s*(r242HalfQ+r242HalfQ) at he
  rw [h,zero_mul,r242_half_twice,mul_one] at he
  exact r246_coeff_nonzero c s he.symm

theorem r247_weight_ne (o : OmegaNode TreeN.zero) (π w : R246BinaryWord) (h : r247ProperAncestor π w) :
    r247Weight o π w ≠ 𝟘 := by
  obtain ⟨s,c,hs⟩ := h
  subst π
  intro hz
  have he := r246C_eta_pair_U o s c w
  rw [omegaHaarCompletion_pair_comm] at he
  change r247Weight o (appL (appL s [c]) w) w = _ at he
  rw [hz] at he
  exact r247_scale_ne c s (TreeR.ofQ_injective (he.symm.trans TreeR.ofQ_zero.symm))

theorem r247_ancestor_pair_distinct (o : OmegaNode TreeN.zero) (w v : R246BinaryWord) (h : w ≠ v) :
    omegaHaarCompletion_pair o (r246CU o w) (r246CU o v) = 𝟘 := by
  rw [← r246C_block_witness o v]
  exact r246C_ancestor_block_zero o v w r246CWitAmp r246C_witAmp_balanced (fun he => h he.symm)

def r247Lincomb (o : OmegaNode TreeN.zero) (f : R246BinaryWord → TreeR QStar) : List R246BinaryWord → R174Vector o
  | [] => omegaHaarCompletion_zero o
  | w :: L => omegaHaarCompletion_add o (omegaHaarCompletion_scale o (f w) (r246CU o w)) (r247Lincomb o f L)

theorem r247_ancestor_sum_action (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN)
    (f : R246BinaryWord → TreeR QStar) (L : List R246BinaryWord)
    (h : ∀ w, InL w L → r247ProperAncestor π w) :
    r247PathA o π b (r247Lincomb o f L) = omegaHaarCompletion_scale o
      (omegaHaarCompletion_pair o (r247Lincomb o f L) (r246CEta o π)*TreeR.ofQ (r244Lambda b)) (r246CEta o π) := by
  induction L with
  | nil =>
    change omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b) (omegaHaarCompletion_zero o) = _
    unfold omegaHaarAngle
    simp only [r247Lincomb,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_pair_zero_left,zero_mul,omegaHaarCompletion_scale_zero]
  | cons w L ih =>
    change omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b)
      (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (f w) (r246CU o w)) (r247Lincomb o f L)) = _
    rw [r227_angle_add,r227_angle_scale]
    change omegaHaarCompletion_add o (omegaHaarCompletion_scale o (f w) (r247PathA o π b (r246CU o w)))
      (r247PathA o π b (r247Lincomb o f L)) = _
    rw [r247_ancestor_action_of o π w b (h w (Or.inl rfl)),ih (fun v hv => h v (Or.inr hv)),
      omegaHaarCompletion_scale_mul,← omegaHaarCompletion_scale_add_scalar]
    change omegaHaarCompletion_scale o _ _ = omegaHaarCompletion_scale o
      (omegaHaarCompletion_pair o (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (f w) (r246CU o w))
        (r247Lincomb o f L)) (r246CEta o π)*TreeR.ofQ (r244Lambda b)) _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,right_distrib,mul_assoc]

theorem r247_ancestor_sum_kernel_iff (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (π : R246BinaryWord) (b : TreeN)
    (f : R246BinaryWord → TreeR QStar) (L : List R246BinaryWord)
    (h : ∀ w, InL w L → r247ProperAncestor (x::π) w) :
    r247PathA o (x::π) b (r247Lincomb o f L) = omegaHaarCompletion_zero o ↔
      omegaHaarCompletion_pair o (r247Lincomb o f L) (r246CEta o (x::π)) = 𝟘 := by
  let E := omegaHaarCompletion_pair o (r247Lincomb o f L) (r246CEta o (x::π))
  have ha := r247_ancestor_sum_action o (x::π) b f L h
  change r247PathA o (x::π) b (r247Lincomb o f L) =
    omegaHaarCompletion_scale o (E*TreeR.ofQ (r244Lambda b)) (r246CEta o (x::π)) at ha
  constructor
  · intro hz
    have he : omegaHaarCompletion_scale o (TreeR.ofQ (r244Lambda b))
          (omegaHaarCompletion_scale o E (r246CEta o (x::π))) =
        omegaHaarCompletion_scale o (TreeR.ofQ (r244Lambda b)) (omegaHaarCompletion_zero o) := by
      rw [omegaHaarCompletion_scale_mul,mul_comm (TreeR.ofQ (r244Lambda b)) E,← ha,hz,omegaHaarCompletion_scale_zeroVector]
    have hzero := r246C_scale_cancel o (r244Lambda b) (LocalStar.ne_zero_of_pos (r244_lambda_pos b)) _ _ he
    have hp := congrArg (omegaHaarCompletion_pair o (r246CU o π)) hzero
    have hw : omegaHaarCompletion_pair o (r246CU o π) (r246CEta o (x::π)) = TreeR.ofQ (r246Scale x []) := by
      rw [omegaHaarCompletion_pair_comm]
      exact r246C_eta_pair_U o [] x π
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,hw,mul_comm E] at hp
    exact r246C_real_cancel (r246Scale x []) (r247_scale_ne x []) E hp
  · intro he
    change E = 𝟘 at he
    rw [ha,he,zero_mul,omegaHaarCompletion_scale_zero]

def r247KernelDirection (o : OmegaNode TreeN.zero) (π w v : R246BinaryWord) : R174Vector o :=
  omegaHaarCompletion_difference o (omegaHaarCompletion_scale o (r247Weight o π v) (r246CU o w))
    (omegaHaarCompletion_scale o (r247Weight o π w) (r246CU o v))

theorem r247_kernel_direction (o : OmegaNode TreeN.zero) (π w v : R246BinaryWord) (b : TreeN)
    (hw : r247ProperAncestor π w) (hv : r247ProperAncestor π v) :
    r247PathA o π b (r247KernelDirection o π w v) = omegaHaarCompletion_zero o := by
  unfold r247KernelDirection
  have hd (X Y : R174Vector o) : r247PathA o π b (omegaHaarCompletion_difference o X Y) =
      omegaHaarCompletion_difference o (r247PathA o π b X) (r247PathA o π b Y) := by
    unfold r247PathA omegaHaarAngle
    simp only [omegaHaarCompletion_reminimize_difference]
  rw [hd]
  change omegaHaarCompletion_difference o (omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b)
    (omegaHaarCompletion_scale o (r247Weight o π v) (r246CU o w)))
    (omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b)
    (omegaHaarCompletion_scale o (r247Weight o π w) (r246CU o v))) = _
  rw [r227_angle_scale,r227_angle_scale]
  change omegaHaarCompletion_difference o (omegaHaarCompletion_scale o (r247Weight o π v) (r247PathA o π b (r246CU o w)))
    (omegaHaarCompletion_scale o (r247Weight o π w) (r247PathA o π b (r246CU o v))) = _
  rw [r247_ancestor_action_of o π w b hw,r247_ancestor_action_of o π v b hv,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    ← mul_assoc, mul_comm (r247Weight o π v) (r247Weight o π w),mul_assoc]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem r247_kernel_direction_eval (o : OmegaNode TreeN.zero) (π w v : R246BinaryWord) (h : w ≠ v) :
    omegaHaarCompletion_pair o (r246CU o w) (r247KernelDirection o π w v) = r247Weight o π v := by
  unfold r247KernelDirection
  have hn : omegaHaarCompletion_pair o (r246CU o w) (r246CU o w) = 𝟙 :=
    r246_ancestor_unit o (omegaSelectedWordNode TreeN.zero o w)
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    hn,r247_ancestor_pair_distinct o w v h,mul_one,mul_zero,neg_zero,add_zero]

theorem r247_kernel_direction_nonzero (o : OmegaNode TreeN.zero) (π w v : R246BinaryWord) (h : w ≠ v)
    (hv : r247ProperAncestor π v) : r247KernelDirection o π w v ≠ omegaHaarCompletion_zero o := by
  intro hz
  have he := r247_kernel_direction_eval o π w v h
  rw [hz,omegaHaarCompletion_pair_zero_right] at he
  exact r247_weight_ne o π v hv he.symm

theorem r247_kernel_direction_other_eval (o : OmegaNode TreeN.zero) (π w v u : R246BinaryWord) (hw : u ≠ w) (hv : u ≠ v) :
    omegaHaarCompletion_pair o (r246CU o u) (r247KernelDirection o π w v) = 𝟘 := by
  unfold r247KernelDirection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    r247_ancestor_pair_distinct o u w hw,r247_ancestor_pair_distinct o u v hv]
  simp only [mul_zero,neg_zero,add_zero]

end LocalStar.Rootless
