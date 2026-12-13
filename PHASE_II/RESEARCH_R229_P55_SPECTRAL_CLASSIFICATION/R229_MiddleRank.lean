import ConsolidatedR96.P55Closed
import Rootless_Global.G590HaarConcreteNormalizerBridge
import Rootless_Global.G420IntrinsicShiftedHaarMode
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

abbrev r229Witness (o : OmegaNode TreeN.zero) := omegaHaarBinarySpectralVector o

def r229WitnessEnergyQ : QStar :=
  omegaBalancedAmplitudeNorm TreeN.one
    (omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude) *
    (𝟙 + -inv (omegaNoteArity TreeN.one))

theorem r229_witness_energy_rational (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_energy o (r229Witness o) = TreeR.ofQ r229WitnessEnergyQ := by
  have h := omegaHaarCompletion_energy_exact o (r229Witness o)
  rw [r228_binary_witness_pinned] at h
  exact TreeR.lub_unique h (omegaShiftedHaarMode_global_energy_exact TreeN.zero o
    (omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero))

theorem r229_witness_energyQ_ne_zero (o : OmegaNode TreeN.zero) : r229WitnessEnergyQ ≠ 𝟘 := by
  intro h
  apply omegaHaarBinarySpectralVector_nonzero o
  apply (omegaHaarCompletion_pair_definite o _).mp
  rw [omegaHaarCompletion_pair_self, r229_witness_energy_rational, h, TreeR.ofQ_zero]

theorem r229_witness_energy_inv (o : OmegaNode TreeN.zero) :
    TreeR.ofQ (inv r229WitnessEnergyQ) * omegaHaarCompletion_pair o (r229Witness o) (r229Witness o) = 𝟙 := by
  rw [omegaHaarCompletion_pair_self,r229_witness_energy_rational,← TreeR.ofQ_mul,
    LocalStar.inv_mul_self (r229_witness_energyQ_ne_zero o),TreeR.ofQ_one]

theorem r229_middle_fixed_sector (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r229E_middle o U) = r229E_middle o U := by
  unfold r229E_middle r229Quad
  simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
    omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarAngle_fixed_range]

theorem r229_middle_add (o : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion o) :
    r229E_middle o (omegaHaarCompletion_add o U V) =
      omegaHaarCompletion_add o (r229E_middle o U) (r229E_middle o V) :=
  r229_quad_add o _ _ _ U V

theorem r229_middle_scale (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) (r : TreeR QStar) :
    r229E_middle o (omegaHaarCompletion_scale o r U) = omegaHaarCompletion_scale o r (r229E_middle o U) :=
  r229_quad_scale o _ _ _ r U

theorem r229_middle_witness (o : OmegaNode TreeN.zero) :
    r229E_middle o (r229Witness o) = r229Witness o :=
  r229_E_middle_on_middle o _ (r96E_P55 o).1.2

theorem r229_middle_pair_fixed (o : OmegaNode TreeN.zero) (T V : OmegaHaarNamedEnergyCompletion o)
    (hT : r229E_middle o T = T) :
    omegaHaarCompletion_pair o T V = omegaHaarCompletion_pair o T (r229E_middle o V) := by
  rw [← r229_E_middle_selfAdjoint, hT]

theorem r229_middle_block_orthogonal (o : OmegaNode TreeN.zero) (T : OmegaHaarNamedEnergyCompletion o)
    (hT : r229E_middle o T = T) (hU : omegaHaarCompletion_pair o T (r229Witness o) = 𝟘)
    (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarCompletion_pair o T (r228Block o (omegaHaarWitnessBinaryIndex o) w A) = 𝟘 := by
  cases r228_word_empty_or_suffix w with
  | inl h =>
    subst h
    refine (congrArg (omegaHaarCompletion_pair o T) (r228_binary_root_scale o A hA)).trans ?_
    rw [omegaHaarCompletion_pair_scale_right, hU, mul_zero]
  | inr h =>
    obtain ⟨v,c,hc⟩ := h
    rw [hc]
    cases Child.two_cases c with
    | inl h =>
      rw [h]
      refine (r229_middle_pair_fixed o T _ hT).trans ?_
      refine (congrArg (omegaHaarCompletion_pair o T) (r229_E_middle_on_one o _ (r228_binary_block_one o v A hA).2)).trans ?_
      exact omegaHaarCompletion_pair_zero_right o T
    | inr h =>
      rw [h]
      refine (r229_middle_pair_fixed o T _ hT).trans ?_
      refine (congrArg (omegaHaarCompletion_pair o T) (r229_E_middle_on_zero o _ (r228_binary_block_zero o v A hA).2)).trans ?_
      exact omegaHaarCompletion_pair_zero_right o T

theorem r229_middle_blockSum_orthogonal (o : OmegaNode TreeN.zero) (T : OmegaHaarNamedEnergyCompletion o)
    (hT : r229E_middle o T = T) (hU : omegaHaarCompletion_pair o T (r229Witness o) = 𝟘)
    (A : Word (Child (TreeN.succ TreeN.one)) → TreeN → QStar)
    (L : List (Word (Child (TreeN.succ TreeN.one))))
    (hA : ∀ u, InL u L → FinSum.sumC (TreeN.succ TreeN.one) (fun c => A u c.idx) = 𝟘) :
    omegaHaarCompletion_pair o T
      (r228Finite o (omegaHaarWitnessBinaryIndex o) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
        (r228_blockSum_balanced TreeN.zero A L)) = 𝟘 := by
  induction L with
  | nil =>
    refine (congrArg (omegaHaarCompletion_pair o T) (r228_finite_zero o (omegaHaarWitnessBinaryIndex o))).trans ?_
    exact omegaHaarCompletion_pair_zero_right o T
  | cons u L ih =>
    let a := omegaHaarWitnessBinaryIndex o
    let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
    refine (congrArg (omegaHaarCompletion_pair o T)
      (r228_finite_add o a (r228BlockPot TreeN.zero u (A u)) g
        (omegaHaarWordPot_balanced _) (r228_blockSum_balanced TreeN.zero A L))).trans ?_
    rw [omegaHaarCompletion_pair_add_right]
    change omegaHaarCompletion_pair o T (r228Block o a u (A u)) +
      omegaHaarCompletion_pair o T (r228Finite o a g (r228_blockSum_balanced TreeN.zero A L)) = 𝟘
    rw [r229_middle_block_orthogonal o T hT hU u (A u) (hA u (Or.inl rfl)),zero_add]
    exact ih (fun v hv => hA v (Or.inr hv))

theorem r229_middle_finite_orthogonal (o : OmegaNode TreeN.zero) (T : OmegaHaarNamedEnergyCompletion o)
    (hT : r229E_middle o T = T) (hU : omegaHaarCompletion_pair o T (r229Witness o) = 𝟘)
    (f : FinPot (TreeN.succ TreeN.one)) (hf : OmegaHaarFiniteBalanced f) :
    omegaHaarCompletion_pair o T (r228Finite o (omegaHaarWitnessBinaryIndex o) f hf) = 𝟘 := by
  let a := omegaHaarWitnessBinaryIndex o
  let A := omegaHaarCodeAmplitude TreeN.zero f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot TreeN.zero (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced TreeN.zero A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition TreeN.zero f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (omegaHaarCompletion_pair o T)
    (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (omegaHaarCompletion_pair o T) (r228_finite_add o a c g hc hg)).trans ?_
  rw [omegaHaarCompletion_pair_add_right]
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have hpair := (congrArg (omegaHaarCompletion_pair o T) hzero).trans (omegaHaarCompletion_pair_zero_right o T)
  rw [hpair,zero_add]
  exact r229_middle_blockSum_orthogonal o T hT hU A L (fun u _ => omegaHaarCodeAmplitude_balanced TreeN.zero f hf u)

theorem r229_middle_orthogonal_zero (o : OmegaNode TreeN.zero) (T : OmegaHaarNamedEnergyCompletion o)
    (hT : r229E_middle o T = T) (hU : omegaHaarCompletion_pair o T (r229Witness o) = 𝟘) :
    T = omegaHaarCompletion_zero o := by
  have hfixed : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) T = T :=
    (congrArg (omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o)) hT.symm).trans
      ((r229_middle_fixed_sector o T).trans hT)
  exact r228_fixed_orthogonal_finite_zero o (omegaHaarWitnessBinaryIndex o) T hfixed
    (r229_middle_finite_orthogonal o T hT hU)

def r229MiddleCoefficient (o : OmegaNode TreeN.zero) (V : OmegaHaarNamedEnergyCompletion o) : TreeR QStar :=
  TreeR.ofQ (inv r229WitnessEnergyQ) * omegaHaarCompletion_pair o V (r229Witness o)

theorem r229_middle_coefficient_pair (o : OmegaNode TreeN.zero) (V : OmegaHaarNamedEnergyCompletion o) :
    r229MiddleCoefficient o V * omegaHaarCompletion_pair o (r229Witness o) (r229Witness o) =
      omegaHaarCompletion_pair o V (r229Witness o) := by
  unfold r229MiddleCoefficient
  rw [mul_right_comm, r229_witness_energy_inv,one_mul]

theorem r229_middle_rank_one (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r229E_middle o X = omegaHaarCompletion_scale o (r229MiddleCoefficient o X) (r229Witness o) := by
  let V := r229E_middle o X
  let c := r229MiddleCoefficient o V
  let W := r229Witness o
  let T := omegaHaarCompletion_add o V (omegaHaarCompletion_scale o (-c) W)
  have hT : r229E_middle o T = T := by
    change r229E_middle o (omegaHaarCompletion_add o V (omegaHaarCompletion_scale o (-c) W)) = _
    rw [r229_middle_add,r229_middle_scale,r229_middle_witness]
    exact congrArg (fun v => omegaHaarCompletion_add o v (omegaHaarCompletion_scale o (-c) W)) (r229_E_middle_idem o X)
  have hU : omegaHaarCompletion_pair o T W = 𝟘 := by
    change omegaHaarCompletion_pair o (omegaHaarCompletion_add o V (omegaHaarCompletion_scale o (-c) W)) W = 𝟘
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,neg_mul]
    change omegaHaarCompletion_pair o V W + -(r229MiddleCoefficient o V * omegaHaarCompletion_pair o W W) = 𝟘
    rw [r229_middle_coefficient_pair,add_neg_cancel]
  have hz := r229_middle_orthogonal_zero o T hT hU
  have hc : c = r229MiddleCoefficient o X := by
    change TreeR.ofQ (inv r229WitnessEnergyQ) * omegaHaarCompletion_pair o (r229E_middle o X) W =
      TreeR.ofQ (inv r229WitnessEnergyQ) * omegaHaarCompletion_pair o X W
    rw [r229_E_middle_selfAdjoint,r229_middle_witness]
  apply omegaHaarCompletion_pair_ext o
  intro B
  have h := congrArg (omegaHaarCompletion_pair o B) hz
  change omegaHaarCompletion_pair o B (omegaHaarCompletion_add o V (omegaHaarCompletion_scale o (-c) W)) =
    omegaHaarCompletion_pair o B (omegaHaarCompletion_zero o) at h
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,neg_mul] at h
  have he := congrArg (fun z : TreeR QStar => z + c*omegaHaarCompletion_pair o B W) h
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
  rw [omegaHaarCompletion_pair_scale_right,← hc]
  exact he

theorem r229_middle_coefficient_scale (o : OmegaNode TreeN.zero) (r : TreeR QStar) :
    r229MiddleCoefficient o (omegaHaarCompletion_scale o r (r229Witness o)) = r := by
  unfold r229MiddleCoefficient
  rw [omegaHaarCompletion_pair_scale_left,mul_left_comm,r229_witness_energy_inv,mul_one]

theorem r229_middle_scalar_injective (o : OmegaNode TreeN.zero) (r s : TreeR QStar)
    (h : omegaHaarCompletion_scale o r (r229Witness o) = omegaHaarCompletion_scale o s (r229Witness o)) : r = s := by
  have hc := congrArg (r229MiddleCoefficient o) h
  rw [r229_middle_coefficient_scale,r229_middle_coefficient_scale] at hc
  exact hc

theorem r229_middle_image_iff (o : OmegaNode TreeN.zero) (V : OmegaHaarNamedEnergyCompletion o) :
    r229E_middle o V = V ↔ ∃ r : TreeR QStar, V = omegaHaarCompletion_scale o r (r229Witness o) := by
  constructor
  · intro h
    exact ⟨r229MiddleCoefficient o V, h.symm.trans (r229_middle_rank_one o V)⟩
  · intro h
    obtain ⟨r,hr⟩ := h
    rw [hr,r229_middle_scale,r229_middle_witness]

end LocalStar.Rootless
