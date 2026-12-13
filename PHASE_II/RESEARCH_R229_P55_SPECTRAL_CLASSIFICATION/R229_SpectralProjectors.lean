import ConsolidatedR96.P55Closed
import LocalStar.PolyIdentity
import Rootless_Global.G590HaarConcreteNormalizerBridge
import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R253_CompressionScalarCertificates

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev r229A (o : OmegaNode TreeN.zero) :=
  omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
abbrev r229L := omegaHaarBinarySpectralLambda
abbrev r229N := r162SevenNormalizer * r162SevenNormalizer

def r229Quad (o : OmegaNode TreeN.zero) (c0 c1 c2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_add o (omegaHaarCompletion_scale o c0 U)
    (omegaHaarCompletion_add o (omegaHaarCompletion_scale o c1 (r229A o U))
      (omegaHaarCompletion_scale o c2 (r229A o (r229A o U))))
theorem r229_quad_selfAdjoint (o : OmegaNode TreeN.zero) (c0 c1 c2 : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r229Quad o c0 c1 c2 U) V =
      omegaHaarCompletion_pair o U (r229Quad o c0 c1 c2 V) := by
  unfold r229Quad r229A
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,omegaHaarAngle_selfAdjoint]

theorem r229_quad_add (o : OmegaNode TreeN.zero) (c0 c1 c2 : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    r229Quad o c0 c1 c2 (omegaHaarCompletion_add o U V) =
      omegaHaarCompletion_add o (r229Quad o c0 c1 c2 U) (r229Quad o c0 c1 c2 V) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r229_quad_selfAdjoint o c0 c1 c2 C,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,r229_quad_selfAdjoint,r229_quad_selfAdjoint]

theorem r229_quad_scale (o : OmegaNode TreeN.zero) (c0 c1 c2 r : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r229Quad o c0 c1 c2 (omegaHaarCompletion_scale o r U) =
      omegaHaarCompletion_scale o r (r229Quad o c0 c1 c2 U) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r229_quad_selfAdjoint o c0 c1 c2 C,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,r229_quad_selfAdjoint]

theorem r229_cubic (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o (r229A o (r229A o U)) =
      omegaHaarCompletion_add o (omegaHaarCompletion_scale o (𝟙+r229L) (r229A o (r229A o U)))
        (omegaHaarCompletion_scale o (-r229L) (r229A o U)) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  have h := congrArg (omegaHaarCompletion_pair o C) (r228_P55_annihilating_polynomial o U)
  change omegaHaarCompletion_pair o C (omegaHaarCompletion_add o (r229A o (r229A o (r229A o U)))
    (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (-(𝟙+r229L)) (r229A o (r229A o U)))
      (omegaHaarCompletion_scale o r229L (r229A o U)))) = omegaHaarCompletion_pair o C (omegaHaarCompletion_zero o) at h
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_right] at h
  have he := congrArg (fun v : TreeR QStar => v + -((-(𝟙+r229L))*omegaHaarCompletion_pair o C (r229A o (r229A o U)) +
    r229L*omegaHaarCompletion_pair o C (r229A o U))) h
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at he
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  refine he.trans ?_
  rw [neg_add (-(𝟙+r229L) * omegaHaarCompletion_pair o C (r229A o (r229A o U))), neg_mul, neg_neg, ← neg_mul]

theorem r229_quad_shift (o : OmegaNode TreeN.zero) (c0 c1 c2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o (r229Quad o c0 c1 c2 U) =
      r229Quad o 𝟘 (c0 + -(c2*r229L)) (c1+c2*(𝟙+r229L)) U := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r229Quad
  simp only [r227_angle_add,r227_angle_scale]
  rw [show omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) (r229A o (r229A o U)) =
    r229A o (r229A o (r229A o U)) from rfl, r229_cubic o U]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,zero_mul,zero_add,neg_mul]
  exact r229_alg_shift c0 c1 c2 r229L (omegaHaarCompletion_pair o C U)
    (omegaHaarCompletion_pair o C (r229A o U)) (omegaHaarCompletion_pair o C (r229A o (r229A o U)))

theorem r229_quad_scale_coeff (o : OmegaNode TreeN.zero) (c0 c1 c2 m : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_scale o m (r229Quad o c0 c1 c2 U) = r229Quad o (m*c0) (m*c1) (m*c2) U := by
  unfold r229Quad
  simp only [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]

theorem r229_quad_add_coeff (o : OmegaNode TreeN.zero) (a0 a1 a2 b0 b1 b2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (r229Quad o a0 a1 a2 U) (r229Quad o b0 b1 b2 U) =
      r229Quad o (a0+b0) (a1+b1) (a2+b2) U := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r229Quad
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r229_alg_add a0 a1 a2 b0 b1 b2 (omegaHaarCompletion_pair o C U)
    (omegaHaarCompletion_pair o C (r229A o U)) (omegaHaarCompletion_pair o C (r229A o (r229A o U)))

theorem r229_quad_on_eigen (o : OmegaNode TreeN.zero) (c0 c1 c2 m : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : r229A o U = omegaHaarCompletion_scale o m U) :
    r229Quad o c0 c1 c2 U = omegaHaarCompletion_scale o (c0+(c1*m+c2*(m*m))) U := by
  have h2 : r229A o (r229A o U) = omegaHaarCompletion_scale o (m*m) U := by
    rw [h]
    refine (r227_angle_scale o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) U m).trans ?_
    change omegaHaarCompletion_scale o m (r229A o U) = _
    rw [h,omegaHaarCompletion_scale_mul]
  unfold r229Quad
  rw [h2,h,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    ← omegaHaarCompletion_scale_add_scalar,← omegaHaarCompletion_scale_add_scalar]

theorem r229_quad_congr (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    {a0 a1 a2 b0 b1 b2 : TreeR QStar} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    r229Quad o a0 a1 a2 U = r229Quad o b0 b1 b2 U := by
  cases h0
  cases h1
  cases h2
  rfl

def r229E_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r229Quad o (𝟙) ((-((𝟙+r229L)*(r229N*(𝟙+(-r229L)))))) ((r229N*(𝟙+(-r229L)))) U

theorem r229_E_zero_eigen (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o (r229E_zero o U) = omegaHaarCompletion_scale o 𝟘 (r229E_zero o U) := by
  unfold r229E_zero
  rw [r229_quad_shift,r229_quad_scale_coeff]
  exact r229_quad_congr o U (r229_scalar_zero_eig0 r229L r229N) (r229_scalar_zero_eig1 r229L r229N r163BinaryNormalizer_normalizes) (r229_scalar_zero_eig2 r229L r229N)

theorem r229_E_zero_on_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o 𝟘 U) :
    r229E_zero o U = U := by
  unfold r229E_zero
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_zero_at_zero r229L r229N,omegaHaarCompletion_scale_one]

theorem r229_E_zero_on_middle (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o r229L U) :
    r229E_zero o U = omegaHaarCompletion_zero o := by
  unfold r229E_zero
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_zero_at_middle r229L r229N r163BinaryNormalizer_normalizes,omegaHaarCompletion_scale_zero]

theorem r229_E_zero_on_one (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o 𝟙 U) :
    r229E_zero o U = omegaHaarCompletion_zero o := by
  unfold r229E_zero
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_zero_at_one r229L r229N r163BinaryNormalizer_normalizes,omegaHaarCompletion_scale_zero]

theorem r229_E_zero_selfAdjoint (o : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r229E_zero o U) V = omegaHaarCompletion_pair o U (r229E_zero o V) :=
  r229_quad_selfAdjoint o _ _ _ U V

theorem r229_E_zero_idem (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_zero o (r229E_zero o U) = r229E_zero o U :=
  r229_E_zero_on_zero o _ (r229_E_zero_eigen o U)

def r229E_middle (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r229Quad o (𝟘) (r229N) ((-r229N)) U

theorem r229_E_middle_eigen (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o (r229E_middle o U) = omegaHaarCompletion_scale o r229L (r229E_middle o U) := by
  unfold r229E_middle
  rw [r229_quad_shift,r229_quad_scale_coeff]
  exact r229_quad_congr o U (r229_scalar_middle_eig0 r229L r229N) (r229_scalar_middle_eig1 r229L r229N) (r229_scalar_middle_eig2 r229L r229N)

theorem r229_E_middle_on_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o 𝟘 U) :
    r229E_middle o U = omegaHaarCompletion_zero o := by
  unfold r229E_middle
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_middle_at_zero r229L r229N,omegaHaarCompletion_scale_zero]

theorem r229_E_middle_on_middle (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o r229L U) :
    r229E_middle o U = U := by
  unfold r229E_middle
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_middle_at_middle r229L r229N r163BinaryNormalizer_normalizes,omegaHaarCompletion_scale_one]

theorem r229_E_middle_on_one (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o 𝟙 U) :
    r229E_middle o U = omegaHaarCompletion_zero o := by
  unfold r229E_middle
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_middle_at_one r229L r229N,omegaHaarCompletion_scale_zero]

theorem r229_E_middle_selfAdjoint (o : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r229E_middle o U) V = omegaHaarCompletion_pair o U (r229E_middle o V) :=
  r229_quad_selfAdjoint o _ _ _ U V

theorem r229_E_middle_idem (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_middle o (r229E_middle o U) = r229E_middle o U :=
  r229_E_middle_on_middle o _ (r229_E_middle_eigen o U)

def r229E_one (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r229Quad o (𝟘) ((-((r229N*r229L)*r229L))) ((r229N*r229L)) U

theorem r229_E_one_eigen (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o (r229E_one o U) = omegaHaarCompletion_scale o 𝟙 (r229E_one o U) := by
  unfold r229E_one
  rw [r229_quad_shift,r229_quad_scale_coeff]
  exact r229_quad_congr o U (r229_scalar_one_eig0 r229L r229N) (r229_scalar_one_eig1 r229L r229N) (r229_scalar_one_eig2 r229L r229N)

theorem r229_E_one_on_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o 𝟘 U) :
    r229E_one o U = omegaHaarCompletion_zero o := by
  unfold r229E_one
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_one_at_zero r229L r229N,omegaHaarCompletion_scale_zero]

theorem r229_E_one_on_middle (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o r229L U) :
    r229E_one o U = omegaHaarCompletion_zero o := by
  unfold r229E_one
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_one_at_middle r229L r229N,omegaHaarCompletion_scale_zero]

theorem r229_E_one_on_one (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r229A o U = omegaHaarCompletion_scale o 𝟙 U) :
    r229E_one o U = U := by
  unfold r229E_one
  rw [r229_quad_on_eigen o _ _ _ _ U h,r229_scalar_one_at_one r229L r229N r163BinaryNormalizer_normalizes,omegaHaarCompletion_scale_one]

theorem r229_E_one_selfAdjoint (o : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r229E_one o U) V = omegaHaarCompletion_pair o U (r229E_one o V) :=
  r229_quad_selfAdjoint o _ _ _ U V

theorem r229_E_one_idem (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_one o (r229E_one o U) = r229E_one o U :=
  r229_E_one_on_one o _ (r229_E_one_eigen o U)

theorem r229_E_zero_middle_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_zero o (r229E_middle o U) = omegaHaarCompletion_zero o :=
  r229_E_zero_on_middle o _ (r229_E_middle_eigen o U)

theorem r229_E_zero_middle_orthogonal (o : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r229E_zero o U) (r229E_middle o V) = 𝟘 := by
  rw [r229_E_zero_selfAdjoint,r229_E_zero_middle_zero,omegaHaarCompletion_pair_zero_right]

theorem r229_E_zero_one_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_zero o (r229E_one o U) = omegaHaarCompletion_zero o :=
  r229_E_zero_on_one o _ (r229_E_one_eigen o U)

theorem r229_E_zero_one_orthogonal (o : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r229E_zero o U) (r229E_one o V) = 𝟘 := by
  rw [r229_E_zero_selfAdjoint,r229_E_zero_one_zero,omegaHaarCompletion_pair_zero_right]

theorem r229_E_middle_zero_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_middle o (r229E_zero o U) = omegaHaarCompletion_zero o :=
  r229_E_middle_on_zero o _ (r229_E_zero_eigen o U)

theorem r229_E_middle_one_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_middle o (r229E_one o U) = omegaHaarCompletion_zero o :=
  r229_E_middle_on_one o _ (r229_E_one_eigen o U)

theorem r229_E_middle_one_orthogonal (o : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r229E_middle o U) (r229E_one o V) = 𝟘 := by
  rw [r229_E_middle_selfAdjoint,r229_E_middle_one_zero,omegaHaarCompletion_pair_zero_right]

theorem r229_E_one_zero_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_one o (r229E_zero o U) = omegaHaarCompletion_zero o :=
  r229_E_one_on_zero o _ (r229_E_zero_eigen o U)

theorem r229_E_one_middle_zero (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229E_one o (r229E_middle o U) = omegaHaarCompletion_zero o :=
  r229_E_one_on_middle o _ (r229_E_middle_eigen o U)

theorem r229_E_sum (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (r229E_zero o U) (omegaHaarCompletion_add o (r229E_middle o U) (r229E_one o U)) = U := by
  unfold r229E_zero r229E_middle r229E_one
  rw [r229_quad_add_coeff,r229_quad_add_coeff]
  refine (r229_quad_congr o U (r229_scalar_sum0 r229L r229N) (r229_scalar_sum1 r229L r229N)
    (r229_scalar_sum2 r229L r229N)).trans ?_
  unfold r229Quad
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero]

theorem r229_A_reconstruct (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (omegaHaarCompletion_scale o r229L (r229E_middle o U)) (r229E_one o U) = r229A o U := by
  unfold r229E_middle r229E_one
  rw [r229_quad_scale_coeff,r229_quad_add_coeff]
  refine (r229_quad_congr o U (r229_scalar_recon0 r229L r229N)
    (r229_scalar_recon1 r229L r229N r163BinaryNormalizer_normalizes) (r229_scalar_recon2 r229L r229N)).trans ?_
  unfold r229Quad
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]

theorem r229_E_zero_nonzero (o : OmegaNode TreeN.zero) :
    r229E_zero o (r227BranchVector o TreeN.one) ≠ omegaHaarCompletion_zero o := by
  rw [r229_E_zero_on_zero o _ (r227_angle_mode_zero o).1.2]
  exact (r227_angle_mode_zero o).2

theorem r229_E_middle_nonzero (o : OmegaNode TreeN.zero) :
    r229E_middle o (omegaHaarBinarySpectralVector o) ≠ omegaHaarCompletion_zero o := by
  rw [r229_E_middle_on_middle o _ (r96E_P55 o).1.2]
  exact (r96E_P55 o).2

theorem r229_E_one_nonzero (o : OmegaNode TreeN.zero) :
    r229E_one o (r227BranchVector o TreeN.zero) ≠ omegaHaarCompletion_zero o := by
  rw [r229_E_one_on_one o _ (r227_angle_mode_one o).1.2]
  exact (r227_angle_mode_one o).2

end LocalStar.Rootless
