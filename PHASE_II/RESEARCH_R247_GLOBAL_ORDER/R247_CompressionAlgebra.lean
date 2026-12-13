import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R253_CompressionScalarCertificates

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

def r247Quad (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_add o (omegaHaarCompletion_scale o c0 U)
    (omegaHaarCompletion_add o (omegaHaarCompletion_scale o c1 (omegaHaarAngle o a d U))
      (omegaHaarCompletion_scale o c2 (omegaHaarAngle o a d (omegaHaarAngle o a d U))))

theorem r247_quad_selfAdjoint (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r247Quad o a d c0 c1 c2 U) V =
      omegaHaarCompletion_pair o U (r247Quad o a d c0 c1 c2 V) := by
  unfold r247Quad
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,omegaHaarAngle_selfAdjoint]

theorem r247_quad_add (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    r247Quad o a d c0 c1 c2 (omegaHaarCompletion_add o U V) =
      omegaHaarCompletion_add o (r247Quad o a d c0 c1 c2 U) (r247Quad o a d c0 c1 c2 V) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r247_quad_selfAdjoint o a d c0 c1 c2 C,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,r247_quad_selfAdjoint,r247_quad_selfAdjoint]

theorem r247_quad_scale (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 r : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247Quad o a d c0 c1 c2 (omegaHaarCompletion_scale o r U) =
      omegaHaarCompletion_scale o r (r247Quad o a d c0 c1 c2 U) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r247_quad_selfAdjoint o a d c0 c1 c2 C,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,r247_quad_selfAdjoint]

theorem r247_cubic (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d (omegaHaarAngle o a d (omegaHaarAngle o a d U)) =
      omegaHaarCompletion_add o (omegaHaarCompletion_scale o (𝟙+l) (omegaHaarAngle o a d (omegaHaarAngle o a d U)))
        (omegaHaarCompletion_scale o (-l) (omegaHaarAngle o a d U)) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  have h := congrArg (omegaHaarCompletion_pair o C) (hp U)
  change omegaHaarCompletion_pair o C (omegaHaarCompletion_add o (omegaHaarAngle o a d (omegaHaarAngle o a d (omegaHaarAngle o a d U)))
    (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (-(𝟙+l)) (omegaHaarAngle o a d (omegaHaarAngle o a d U)))
      (omegaHaarCompletion_scale o (l) (omegaHaarAngle o a d U)))) = omegaHaarCompletion_pair o C (omegaHaarCompletion_zero o) at h
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_right] at h
  have he := congrArg (fun v : TreeR QStar => v + -((-(𝟙+l))*omegaHaarCompletion_pair o C (omegaHaarAngle o a d (omegaHaarAngle o a d U)) +
    l*omegaHaarCompletion_pair o C (omegaHaarAngle o a d U))) h
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at he
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  refine he.trans ?_
  rw [neg_add (-(𝟙+l) * omegaHaarCompletion_pair o C (omegaHaarAngle o a d (omegaHaarAngle o a d U))), neg_mul, neg_neg, ← neg_mul]

theorem r247_quad_shift (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (c0 c1 c2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d (r247Quad o a d c0 c1 c2 U) =
      r247Quad o a d 𝟘 (c0 + -(c2*(l))) (c1+c2*(𝟙+(l))) U := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r247Quad
  simp only [r227_angle_add,r227_angle_scale]
  rw [r247_cubic o a d l hp U]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,zero_mul,zero_add,neg_mul]
  exact r229_alg_shift c0 c1 c2 (l) (omegaHaarCompletion_pair o C U)
    (omegaHaarCompletion_pair o C (omegaHaarAngle o a d U)) (omegaHaarCompletion_pair o C (omegaHaarAngle o a d (omegaHaarAngle o a d U)))

theorem r247_quad_scale_coeff (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 m : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_scale o m (r247Quad o a d c0 c1 c2 U) = r247Quad o a d (m*c0) (m*c1) (m*c2) U := by
  unfold r247Quad
  simp only [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]

theorem r247_quad_add_coeff (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (a0 a1 a2 b0 b1 b2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (r247Quad o a d a0 a1 a2 U) (r247Quad o a d b0 b1 b2 U) =
      r247Quad o a d (a0+b0) (a1+b1) (a2+b2) U := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r247Quad
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r229_alg_add a0 a1 a2 b0 b1 b2 (omegaHaarCompletion_pair o C U)
    (omegaHaarCompletion_pair o C (omegaHaarAngle o a d U)) (omegaHaarCompletion_pair o C (omegaHaarAngle o a d (omegaHaarAngle o a d U)))

theorem r247_quad_on_eigen (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 m : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o m U) :
    r247Quad o a d c0 c1 c2 U = omegaHaarCompletion_scale o (c0+(c1*m+c2*(m*m))) U := by
  have h2 : omegaHaarAngle o a d (omegaHaarAngle o a d U) = omegaHaarCompletion_scale o (m*m) U := by
    rw [h]
    refine (r227_angle_scale o (a) (d) U m).trans ?_
    change omegaHaarCompletion_scale o m (omegaHaarAngle o a d U) = _
    rw [h,omegaHaarCompletion_scale_mul]
  unfold r247Quad
  rw [h2,h,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    ← omegaHaarCompletion_scale_add_scalar,← omegaHaarCompletion_scale_add_scalar]

theorem r247_quad_congr (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion o)
    {a0 a1 a2 b0 b1 b2 : TreeR QStar} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    r247Quad o a d a0 a1 a2 U = r247Quad o a d b0 b1 b2 U := by
  cases h0
  cases h1
  cases h2
  rfl

def r247E0 (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r247Quad o a d (𝟙) ((-((𝟙+(l))*((n)*(𝟙+(-(l))))))) (((n)*(𝟙+(-(l))))) U

theorem r247_E_zero_eigen (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d (r247E0 o a d l n U) = omegaHaarCompletion_scale o 𝟘 (r247E0 o a d l n U) := by
  unfold r247E0
  rw [r247_quad_shift o a d l hp,r247_quad_scale_coeff]
  exact r247_quad_congr o a d U (r229_scalar_zero_eig0 (l) (n)) (r229_scalar_zero_eig1 (l) (n) hn) (r229_scalar_zero_eig2 (l) (n))

def r247Emid (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (_l n : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r247Quad o a d (𝟘) ((n)) ((-(n))) U

theorem r247_E_middle_eigen (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d (r247Emid o a d l n U) = omegaHaarCompletion_scale o (l) (r247Emid o a d l n U) := by
  unfold r247Emid
  rw [r247_quad_shift o a d l hp,r247_quad_scale_coeff]
  exact r247_quad_congr o a d U (r229_scalar_middle_eig0 (l) (n)) (r229_scalar_middle_eig1 (l) (n)) (r229_scalar_middle_eig2 (l) (n))

def r247E1 (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r247Quad o a d (𝟘) ((-(((n)*(l))*(l)))) (((n)*(l))) U

theorem r247_E_one_eigen (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d (r247E1 o a d l n U) = omegaHaarCompletion_scale o 𝟙 (r247E1 o a d l n U) := by
  unfold r247E1
  rw [r247_quad_shift o a d l hp,r247_quad_scale_coeff]
  exact r247_quad_congr o a d U (r229_scalar_one_eig0 (l) (n)) (r229_scalar_one_eig1 (l) (n)) (r229_scalar_one_eig2 (l) (n))

theorem r247_E_sum (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (r247E0 o a d l n U) (omegaHaarCompletion_add o (r247Emid o a d l n U) (r247E1 o a d l n U)) = U := by
  unfold r247E0 r247Emid r247E1
  rw [r247_quad_add_coeff,r247_quad_add_coeff]
  refine (r247_quad_congr o a d U (r229_scalar_sum0 (l) (n)) (r229_scalar_sum1 (l) (n))
    (r229_scalar_sum2 (l) (n))).trans ?_
  unfold r247Quad
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero]

theorem r247_A_reconstruct (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar) (hn : n*((𝟙 + -l)*l) = 𝟙) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (omegaHaarCompletion_scale o (l) (r247Emid o a d l n U)) (r247E1 o a d l n U) = omegaHaarAngle o a d U := by
  unfold r247Emid r247E1
  rw [r247_quad_scale_coeff,r247_quad_add_coeff]
  refine (r247_quad_congr o a d U (r229_scalar_recon0 (l) (n))
    (r229_scalar_recon1 (l) (n) hn) (r229_scalar_recon2 (l) (n))).trans ?_
  unfold r247Quad
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]



end LocalStar.Rootless
