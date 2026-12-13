import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_RotationBridge
import RESEARCH_R243_CONCRETE_MODES.R243C_ModeNoncommute
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R244_BINARY_Q.R244C_FamilyNull
import RESEARCH_R245_BINARY_Q_RANK.R245_BlockSpectrum

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev r245A (o : OmegaNode TreeN.zero) (b : TreeN) :=
  omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r244Index o b)

abbrev r245L (b : TreeN) : TreeR QStar := TreeR.ofQ (r244Lambda b)

abbrev r245N (b : TreeN) : TreeR QStar :=
  TreeR.ofQ (inv ((𝟙 + -r244Lambda b)*r244Lambda b))

def r245Middle (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_scale o (r245N b)
    (omegaHaarCompletion_difference o (r245A o b X) (r245A o b (r245A o b X)))

theorem r245_middle_fixed_sector (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r245Middle o b X) = r245Middle o b X := by
  unfold r245Middle
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_difference]
  simp only [omegaHaarAngle_fixed_range]

theorem r245_middle_selfAdjoint (o : OmegaNode TreeN.zero) (b : TreeN) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o (r245Middle o b X) Y = omegaHaarCompletion_pair o X (r245Middle o b Y) := by
  unfold r245Middle
  simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,omegaHaarAngle_selfAdjoint]

theorem r245_middle_on_mode (o : OmegaNode TreeN.zero) (b : TreeN) (m : TreeR QStar) (X : R174Vector o)
    (h : r245A o b X = omegaHaarCompletion_scale o m X) :
    r245Middle o b X = omegaHaarCompletion_scale o (r245N b*(m+ -(m*m))) X := by
  have h2 : r245A o b (r245A o b X) = omegaHaarCompletion_scale o (m*m) X := by
    rw [h]
    refine (r227_angle_scale o (omegaHaarWitnessBinaryIndex o) (r244Index o b) X m).trans ?_
    change omegaHaarCompletion_scale o m (r245A o b X) = _
    rw [h,omegaHaarCompletion_scale_mul]
  unfold r245Middle
  rw [h2,h]
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right]
  rw [mul_assoc (r245N b) (m+ -(m*m)),right_distrib m (-(m*m)),neg_mul]

theorem r245_middle_on_zero (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o)
    (h : r245A o b X = omegaHaarCompletion_scale o 𝟘 X) : r245Middle o b X = omegaHaarCompletion_zero o := by
  rw [r245_middle_on_mode o b 𝟘 X h]
  simp only [mul_zero,neg_zero,add_zero,omegaHaarCompletion_scale_zero]

theorem r245_middle_on_one (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o)
    (h : r245A o b X = omegaHaarCompletion_scale o 𝟙 X) : r245Middle o b X = omegaHaarCompletion_zero o := by
  rw [r245_middle_on_mode o b 𝟙 X h]
  simp only [mul_one,add_neg_cancel,mul_zero,omegaHaarCompletion_scale_zero]

theorem r245_normalized_factor (b : TreeN) : r245N b*(r245L b + -(r245L b*r245L b)) = 𝟙 := by
  have h := r243C_alg_factor (r244Lambda b)
  have h' : TreeR.ofQ ((𝟙+(-r244Lambda b))*r244Lambda b) = r245L b + -(r245L b*r245L b) := by
    rw [h,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul]
  have hi : TreeR.ofQ (inv ((𝟙+(-r244Lambda b))*r244Lambda b))*TreeR.ofQ ((𝟙+(-r244Lambda b))*r244Lambda b) = (𝟙 : TreeR QStar) :=
    (TreeR.ofQ_mul _ _).symm.trans ((congrArg TreeR.ofQ (inv_mul_cancel' (LocalStar.ne_zero_of_pos (r244_lambda_factor_pos b)))).trans TreeR.ofQ_one)
  exact (congrArg (fun x : TreeR QStar => r245N b*x) h'.symm).trans hi

theorem r245_middle_on_lambda (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o)
    (h : r245A o b X = omegaHaarCompletion_scale o (r245L b) X) : r245Middle o b X = X := by
  rw [r245_middle_on_mode o b (r245L b) X h,r245_normalized_factor,omegaHaarCompletion_scale_one]

theorem r245_middle_witness (o : OmegaNode TreeN.zero) (b : TreeN) :
    r245Middle o b (r229Witness o) = r229Witness o :=
  r245_middle_on_lambda o b _ (r244C_compression o b)

def r245Residual (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_difference o (r245Middle o b X)
    (omegaHaarCompletion_scale o (omegaHaarCompletion_pair o X (r229Witness o)) (r229Witness o))

theorem r245_residual_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r245Residual o b X) = r245Residual o b X := by
  unfold r245Residual
  rw [omegaHaarCompletion_reminimize_difference,r245_middle_fixed_sector,omegaHaarCompletion_reminimize_scale,
    (r244C_angleMode o b).1]

theorem r245_residual_witness_pair (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o) :
    omegaHaarCompletion_pair o (r245Residual o b X) (r229Witness o) = 𝟘 := by
  unfold r245Residual
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,r245_middle_selfAdjoint,
    r245_middle_witness,r230_W_pair_one,mul_one,add_neg_cancel]

theorem r245_residual_endpoint_pair (o : OmegaNode TreeN.zero) (b : TreeN) (X V : R174Vector o)
    (h : r245Middle o b V = omegaHaarCompletion_zero o) :
    omegaHaarCompletion_pair o (r245Residual o b X) V = 𝟘 := by
  have hw : omegaHaarCompletion_pair o (r229Witness o) V = 𝟘 := by
    calc
      _ = omegaHaarCompletion_pair o (r245Middle o b (r229Witness o)) V := by rw [r245_middle_witness]
      _ = omegaHaarCompletion_pair o (r229Witness o) (r245Middle o b V) := r245_middle_selfAdjoint o b _ _
      _ = 𝟘 := by rw [h,omegaHaarCompletion_pair_zero_right]
  unfold r245Residual
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,r245_middle_selfAdjoint,h,
    omegaHaarCompletion_pair_zero_right,hw,mul_zero,neg_zero,add_zero]

theorem r245_residual_block_pair (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o)
    (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r245Residual o b X) (r228Block o (omegaHaarWitnessBinaryIndex o) w A) = 𝟘 := by
  cases r228_word_empty_or_suffix w with
  | inl h =>
    have hb : r228Block o (omegaHaarWitnessBinaryIndex o) w A =
        omegaHaarCompletion_scale o (TreeR.ofQ (A TreeN.zero)) (omegaHaarBinarySpectralVector o) := by
      subst h
      exact r228_binary_root_scale o A hA
    rw [hb,omegaHaarCompletion_pair_scale_right,r245_residual_witness_pair,mul_zero]
  | inr h =>
    obtain ⟨v,c,hc⟩ := h
    rw [hc]
    cases Child.two_cases c with
    | inl h =>
      rw [h]
      exact r245_residual_endpoint_pair o b X _ (r245_middle_on_one o b _ (r245_block_one o b v A hA).2)
    | inr h =>
      rw [h]
      exact r245_residual_endpoint_pair o b X _ (r245_middle_on_zero o b _ (r245_block_zero o b v A hA).2)

theorem r245_residual_blockSum_pair (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o)
    (A : Word (Child (TreeN.succ TreeN.one)) → TreeN → QStar)
    (L : List (Word (Child (TreeN.succ TreeN.one))))
    (hA : ∀ u, InL u L → FinSum.sumC (TreeN.succ TreeN.one) (fun c => A u c.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r245Residual o b X)
      (r228Finite o (omegaHaarWitnessBinaryIndex o) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
        (r228_blockSum_balanced TreeN.zero A L)) = 𝟘 := by
  induction L with
  | nil =>
    refine (congrArg (omegaHaarCompletion_pair o (r245Residual o b X)) (r228_finite_zero o (omegaHaarWitnessBinaryIndex o))).trans ?_
    exact omegaHaarCompletion_pair_zero_right o (r245Residual o b X)
  | cons u L ih =>
    let a := omegaHaarWitnessBinaryIndex o
    let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
    refine (congrArg (omegaHaarCompletion_pair o (r245Residual o b X))
      (r228_finite_add o a (r228BlockPot TreeN.zero u (A u)) g
        (omegaHaarWordPot_balanced _) (r228_blockSum_balanced TreeN.zero A L))).trans ?_
    rw [omegaHaarCompletion_pair_add_right]
    change omegaHaarCompletion_pair o (r245Residual o b X) (r228Block o a u (A u)) +
      omegaHaarCompletion_pair o (r245Residual o b X) (r228Finite o a g (r228_blockSum_balanced TreeN.zero A L)) = 𝟘
    rw [r245_residual_block_pair o b X u (A u) (hA u (Or.inl rfl)),zero_add]
    exact ih (fun v hv => hA v (Or.inr hv))

theorem r245_residual_finite_pair (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o)
    (f : FinPot (TreeN.succ TreeN.one)) (hf : OmegaHaarFiniteBalanced f) :
    omegaHaarCompletion_pair o (r245Residual o b X) (r228Finite o (omegaHaarWitnessBinaryIndex o) f hf) = 𝟘 := by
  let a := omegaHaarWitnessBinaryIndex o
  let A := omegaHaarCodeAmplitude TreeN.zero f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot TreeN.zero (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced TreeN.zero A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition TreeN.zero f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (omegaHaarCompletion_pair o (r245Residual o b X))
    (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (omegaHaarCompletion_pair o (r245Residual o b X)) (r228_finite_add o a c g hc hg)).trans ?_
  rw [omegaHaarCompletion_pair_add_right]
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have hpair := (congrArg (omegaHaarCompletion_pair o (r245Residual o b X)) hzero).trans (omegaHaarCompletion_pair_zero_right o (r245Residual o b X))
  rw [hpair,zero_add]
  exact r245_residual_blockSum_pair o b X A L (fun u _ => omegaHaarCodeAmplitude_balanced TreeN.zero f hf u)

theorem r245_middle_rank_one (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o) :
    r245Middle o b X = omegaHaarCompletion_scale o (omegaHaarCompletion_pair o X (r229Witness o)) (r229Witness o) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  exact r228_fixed_orthogonal_finite_zero o (omegaHaarWitnessBinaryIndex o) (r245Residual o b X)
    (r245_residual_fixed o b X) (r245_residual_finite_pair o b X)

theorem r245_middle_idem (o : OmegaNode TreeN.zero) (b : TreeN) (X : R174Vector o) :
    r245Middle o b (r245Middle o b X) = r245Middle o b X := by
  rw [r245_middle_rank_one o b (r245Middle o b X)]
  rw [r245_middle_selfAdjoint,r245_middle_witness]
  exact (r245_middle_rank_one o b X).symm

theorem r245_middle_image_iff (o : OmegaNode TreeN.zero) (b : TreeN) (Y : R174Vector o) :
    r245Middle o b Y = Y ↔ ∃ r : TreeR QStar, Y = omegaHaarCompletion_scale o r (r229Witness o) := by
  constructor
  · intro h
    exact ⟨omegaHaarCompletion_pair o Y (r229Witness o),h.symm.trans (r245_middle_rank_one o b Y)⟩
  · intro h
    obtain ⟨r,hr⟩ := h
    rw [hr,r245_middle_rank_one,omegaHaarCompletion_pair_scale_left,r230_W_pair_one,mul_one]

theorem r245_middle_eigenspace_iff (o : OmegaNode TreeN.zero) (b : TreeN) (Y : R174Vector o) :
    r245A o b Y = omegaHaarCompletion_scale o (r245L b) Y ↔
      ∃ r : TreeR QStar, Y = omegaHaarCompletion_scale o r (r229Witness o) := by
  constructor
  · intro h
    exact (r245_middle_image_iff o b Y).mp (r245_middle_on_lambda o b Y h)
  · intro h
    obtain ⟨r,hr⟩ := h
    rw [hr]
    dsimp only [r245A]
    rw [r227_angle_scale,r244C_compression,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
      mul_comm r (r245L b)]


theorem r245_middle_q_independent (o : OmegaNode TreeN.zero) (b d : TreeN) (X : R174Vector o) :
    r245Middle o b X = r245Middle o d X :=
  (r245_middle_rank_one o b X).trans (r245_middle_rank_one o d X).symm

end LocalStar.Rootless
