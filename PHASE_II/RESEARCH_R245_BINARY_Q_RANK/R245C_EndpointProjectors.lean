import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R253_CompressionScalarCertificates
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R242_BINARY_RETURN.R242C_QLift
import RESEARCH_R243_CONCRETE_MODES.R243C_ModeNoncommute
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R244_BINARY_Q.R244C_FamilyNull
import RESEARCH_R245_BINARY_Q_RANK.R245_BlockSpectrum
import RESEARCH_R245_BINARY_Q_RANK.R245_MiddleRank

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R245C – Vollständige Projektorzerlegung der binär–q-Familie (relative Tiefe eins)

Für jedes `b` (q = b+3), `A = r245A o b`, `λ = r245L b`, `N = r245N b = 1/(λ(1−λ))`:
* `E₀ = (A−I)(A−λ)/λ`, `E_λ = N(A−A²)`, `E₁ = A(A−λ)/(1−λ)` (Lagrange-Polynome, R229 q-parametrisch);
* Eigenwirkung, Selbstadjungiertheit, Idempotenz, paarweise Orthogonalität, `E₀+E_λ+E₁ = I`, `A = λE_λ + E₁`;
* `E_λ = r245Middle` (R245), `E₁ = A − λ E_λ`, `E₀ = I − E_λ − E₁`;
* Eigenraum-Äquivalenzen und Nichtnullheit;
* **q-Unabhängigkeit von E₁ und E₀** über Blockklassifikation und Dichtheit (`r228_fixed_orthogonal_finite_zero`).
Nur vorhandene Modulgesetze und die (verketteten) R229-Skalarzertifikate. -/

def r245CQuad (o : OmegaNode TreeN.zero) (b : TreeN) (c0 c1 c2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_add o (omegaHaarCompletion_scale o c0 U)
    (omegaHaarCompletion_add o (omegaHaarCompletion_scale o c1 (r245A o b U))
      (omegaHaarCompletion_scale o c2 (r245A o b (r245A o b U))))

theorem r245C_normalizes (b : TreeN) : r245N b*((𝟙 + -r245L b)*r245L b) = 𝟙 := by
  have hf : (𝟙 + -r245L b)*r245L b = r245L b + -(r245L b*r245L b) :=
    polyCheck_sound (ρ := lookup [r245L b]) r243C_cert_factor
  rw [hf]
  exact r245_normalized_factor b

theorem r245C_quad_selfAdjoint (o : OmegaNode TreeN.zero) (b : TreeN) (c0 c1 c2 : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r245CQuad o b c0 c1 c2 U) V =
      omegaHaarCompletion_pair o U (r245CQuad o b c0 c1 c2 V) := by
  unfold r245CQuad
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,omegaHaarAngle_selfAdjoint]

theorem r245C_quad_add (o : OmegaNode TreeN.zero) (b : TreeN) (c0 c1 c2 : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    r245CQuad o b c0 c1 c2 (omegaHaarCompletion_add o U V) =
      omegaHaarCompletion_add o (r245CQuad o b c0 c1 c2 U) (r245CQuad o b c0 c1 c2 V) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r245C_quad_selfAdjoint o b c0 c1 c2 C,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,r245C_quad_selfAdjoint,r245C_quad_selfAdjoint]

theorem r245C_quad_scale (o : OmegaNode TreeN.zero) (b : TreeN) (c0 c1 c2 r : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r245CQuad o b c0 c1 c2 (omegaHaarCompletion_scale o r U) =
      omegaHaarCompletion_scale o r (r245CQuad o b c0 c1 c2 U) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r245C_quad_selfAdjoint o b c0 c1 c2 C,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,r245C_quad_selfAdjoint]

theorem r245C_cubic (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b (r245A o b (r245A o b U)) =
      omegaHaarCompletion_add o (omegaHaarCompletion_scale o (𝟙+r245L b) (r245A o b (r245A o b U)))
        (omegaHaarCompletion_scale o (-r245L b) (r245A o b U)) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  have h := congrArg (omegaHaarCompletion_pair o C) (r245_annihilating_polynomial o b U)
  change omegaHaarCompletion_pair o C (omegaHaarCompletion_add o (r245A o b (r245A o b (r245A o b U)))
    (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (-(𝟙+r245L b)) (r245A o b (r245A o b U)))
      (omegaHaarCompletion_scale o (r245L b) (r245A o b U)))) = omegaHaarCompletion_pair o C (omegaHaarCompletion_zero o) at h
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_right] at h
  have he := congrArg (fun v : TreeR QStar => v + -((-(𝟙+r245L b))*omegaHaarCompletion_pair o C (r245A o b (r245A o b U)) +
    r245L b*omegaHaarCompletion_pair o C (r245A o b U))) h
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at he
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  refine he.trans ?_
  rw [neg_add (-(𝟙+r245L b) * omegaHaarCompletion_pair o C (r245A o b (r245A o b U))), neg_mul, neg_neg, ← neg_mul]

theorem r245C_quad_shift (o : OmegaNode TreeN.zero) (b : TreeN) (c0 c1 c2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b (r245CQuad o b c0 c1 c2 U) =
      r245CQuad o b 𝟘 (c0 + -(c2*(r245L b))) (c1+c2*(𝟙+(r245L b))) U := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r245CQuad
  simp only [r227_angle_add,r227_angle_scale]
  rw [show omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (r245A o b (r245A o b U)) =
    r245A o b (r245A o b (r245A o b U)) from rfl, r245C_cubic o b U]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,zero_mul,zero_add,neg_mul]
  exact r229_alg_shift c0 c1 c2 (r245L b) (omegaHaarCompletion_pair o C U)
    (omegaHaarCompletion_pair o C (r245A o b U)) (omegaHaarCompletion_pair o C (r245A o b (r245A o b U)))

theorem r245C_quad_scale_coeff (o : OmegaNode TreeN.zero) (b : TreeN) (c0 c1 c2 m : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_scale o m (r245CQuad o b c0 c1 c2 U) = r245CQuad o b (m*c0) (m*c1) (m*c2) U := by
  unfold r245CQuad
  simp only [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]

theorem r245C_quad_add_coeff (o : OmegaNode TreeN.zero) (b : TreeN) (a0 a1 a2 b0 b1 b2 : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (r245CQuad o b a0 a1 a2 U) (r245CQuad o b b0 b1 b2 U) =
      r245CQuad o b (a0+b0) (a1+b1) (a2+b2) U := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r245CQuad
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r229_alg_add a0 a1 a2 b0 b1 b2 (omegaHaarCompletion_pair o C U)
    (omegaHaarCompletion_pair o C (r245A o b U)) (omegaHaarCompletion_pair o C (r245A o b (r245A o b U)))

theorem r245C_quad_on_eigen (o : OmegaNode TreeN.zero) (b : TreeN) (c0 c1 c2 m : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : r245A o b U = omegaHaarCompletion_scale o m U) :
    r245CQuad o b c0 c1 c2 U = omegaHaarCompletion_scale o (c0+(c1*m+c2*(m*m))) U := by
  have h2 : r245A o b (r245A o b U) = omegaHaarCompletion_scale o (m*m) U := by
    rw [h]
    refine (r227_angle_scale o (omegaHaarWitnessBinaryIndex o) (r244Index o b) U m).trans ?_
    change omegaHaarCompletion_scale o m (r245A o b U) = _
    rw [h,omegaHaarCompletion_scale_mul]
  unfold r245CQuad
  rw [h2,h,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    ← omegaHaarCompletion_scale_add_scalar,← omegaHaarCompletion_scale_add_scalar]

theorem r245C_quad_congr (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    {a0 a1 a2 b0 b1 b2 : TreeR QStar} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    r245CQuad o b a0 a1 a2 U = r245CQuad o b b0 b1 b2 U := by
  cases h0
  cases h1
  cases h2
  rfl

def r245CE0 (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r245CQuad o b (𝟙) ((-((𝟙+(r245L b))*((r245N b)*(𝟙+(-(r245L b))))))) (((r245N b)*(𝟙+(-(r245L b))))) U

theorem r245C_E_zero_eigen (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b (r245CE0 o b U) = omegaHaarCompletion_scale o 𝟘 (r245CE0 o b U) := by
  unfold r245CE0
  rw [r245C_quad_shift,r245C_quad_scale_coeff]
  exact r245C_quad_congr o b U (r229_scalar_zero_eig0 (r245L b) (r245N b)) (r229_scalar_zero_eig1 (r245L b) (r245N b) (r245C_normalizes b)) (r229_scalar_zero_eig2 (r245L b) (r245N b))

theorem r245C_E_zero_on_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o 𝟘 U) :
    r245CE0 o b U = U := by
  unfold r245CE0
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_zero_at_zero (r245L b) (r245N b),omegaHaarCompletion_scale_one]

theorem r245C_E_zero_on_middle (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o (r245L b) U) :
    r245CE0 o b U = omegaHaarCompletion_zero o := by
  unfold r245CE0
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_zero_at_middle (r245L b) (r245N b) (r245C_normalizes b),omegaHaarCompletion_scale_zero]

theorem r245C_E_zero_on_one (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o 𝟙 U) :
    r245CE0 o b U = omegaHaarCompletion_zero o := by
  unfold r245CE0
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_zero_at_one (r245L b) (r245N b) (r245C_normalizes b),omegaHaarCompletion_scale_zero]

theorem r245C_E_zero_selfAdjoint (o : OmegaNode TreeN.zero) (b : TreeN) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r245CE0 o b U) V = omegaHaarCompletion_pair o U (r245CE0 o b V) :=
  r245C_quad_selfAdjoint o b _ _ _ U V

theorem r245C_E_zero_idem (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE0 o b (r245CE0 o b U) = r245CE0 o b U :=
  r245C_E_zero_on_zero o b _ (r245C_E_zero_eigen o b U)

def r245CEmid (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r245CQuad o b (𝟘) ((r245N b)) ((-(r245N b))) U

theorem r245C_E_middle_eigen (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b (r245CEmid o b U) = omegaHaarCompletion_scale o (r245L b) (r245CEmid o b U) := by
  unfold r245CEmid
  rw [r245C_quad_shift,r245C_quad_scale_coeff]
  exact r245C_quad_congr o b U (r229_scalar_middle_eig0 (r245L b) (r245N b)) (r229_scalar_middle_eig1 (r245L b) (r245N b)) (r229_scalar_middle_eig2 (r245L b) (r245N b))

theorem r245C_E_middle_on_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o 𝟘 U) :
    r245CEmid o b U = omegaHaarCompletion_zero o := by
  unfold r245CEmid
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_middle_at_zero (r245L b) (r245N b),omegaHaarCompletion_scale_zero]

theorem r245C_E_middle_on_middle (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o (r245L b) U) :
    r245CEmid o b U = U := by
  unfold r245CEmid
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_middle_at_middle (r245L b) (r245N b) (r245C_normalizes b),omegaHaarCompletion_scale_one]

theorem r245C_E_middle_on_one (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o 𝟙 U) :
    r245CEmid o b U = omegaHaarCompletion_zero o := by
  unfold r245CEmid
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_middle_at_one (r245L b) (r245N b),omegaHaarCompletion_scale_zero]

theorem r245C_E_middle_selfAdjoint (o : OmegaNode TreeN.zero) (b : TreeN) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r245CEmid o b U) V = omegaHaarCompletion_pair o U (r245CEmid o b V) :=
  r245C_quad_selfAdjoint o b _ _ _ U V

theorem r245C_E_middle_idem (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CEmid o b (r245CEmid o b U) = r245CEmid o b U :=
  r245C_E_middle_on_middle o b _ (r245C_E_middle_eigen o b U)

def r245CE1 (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r245CQuad o b (𝟘) ((-(((r245N b)*(r245L b))*(r245L b)))) (((r245N b)*(r245L b))) U

theorem r245C_E_one_eigen (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b (r245CE1 o b U) = omegaHaarCompletion_scale o 𝟙 (r245CE1 o b U) := by
  unfold r245CE1
  rw [r245C_quad_shift,r245C_quad_scale_coeff]
  exact r245C_quad_congr o b U (r229_scalar_one_eig0 (r245L b) (r245N b)) (r229_scalar_one_eig1 (r245L b) (r245N b)) (r229_scalar_one_eig2 (r245L b) (r245N b))

theorem r245C_E_one_on_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o 𝟘 U) :
    r245CE1 o b U = omegaHaarCompletion_zero o := by
  unfold r245CE1
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_one_at_zero (r245L b) (r245N b),omegaHaarCompletion_scale_zero]

theorem r245C_E_one_on_middle (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o (r245L b) U) :
    r245CE1 o b U = omegaHaarCompletion_zero o := by
  unfold r245CE1
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_one_at_middle (r245L b) (r245N b),omegaHaarCompletion_scale_zero]

theorem r245C_E_one_on_one (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o)
    (h : r245A o b U = omegaHaarCompletion_scale o 𝟙 U) :
    r245CE1 o b U = U := by
  unfold r245CE1
  rw [r245C_quad_on_eigen o b _ _ _ _ U h,r229_scalar_one_at_one (r245L b) (r245N b) (r245C_normalizes b),omegaHaarCompletion_scale_one]

theorem r245C_E_one_selfAdjoint (o : OmegaNode TreeN.zero) (b : TreeN) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r245CE1 o b U) V = omegaHaarCompletion_pair o U (r245CE1 o b V) :=
  r245C_quad_selfAdjoint o b _ _ _ U V

theorem r245C_E_one_idem (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE1 o b (r245CE1 o b U) = r245CE1 o b U :=
  r245C_E_one_on_one o b _ (r245C_E_one_eigen o b U)

theorem r245C_E_zero_middle_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE0 o b (r245CEmid o b U) = omegaHaarCompletion_zero o :=
  r245C_E_zero_on_middle o b _ (r245C_E_middle_eigen o b U)

theorem r245C_E_zero_middle_orthogonal (o : OmegaNode TreeN.zero) (b : TreeN) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r245CE0 o b U) (r245CEmid o b V) = 𝟘 := by
  rw [r245C_E_zero_selfAdjoint,r245C_E_zero_middle_zero,omegaHaarCompletion_pair_zero_right]

theorem r245C_E_zero_one_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE0 o b (r245CE1 o b U) = omegaHaarCompletion_zero o :=
  r245C_E_zero_on_one o b _ (r245C_E_one_eigen o b U)

theorem r245C_E_zero_one_orthogonal (o : OmegaNode TreeN.zero) (b : TreeN) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r245CE0 o b U) (r245CE1 o b V) = 𝟘 := by
  rw [r245C_E_zero_selfAdjoint,r245C_E_zero_one_zero,omegaHaarCompletion_pair_zero_right]

theorem r245C_E_middle_zero_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CEmid o b (r245CE0 o b U) = omegaHaarCompletion_zero o :=
  r245C_E_middle_on_zero o b _ (r245C_E_zero_eigen o b U)

theorem r245C_E_middle_one_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CEmid o b (r245CE1 o b U) = omegaHaarCompletion_zero o :=
  r245C_E_middle_on_one o b _ (r245C_E_one_eigen o b U)

theorem r245C_E_middle_one_orthogonal (o : OmegaNode TreeN.zero) (b : TreeN) (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r245CEmid o b U) (r245CE1 o b V) = 𝟘 := by
  rw [r245C_E_middle_selfAdjoint,r245C_E_middle_one_zero,omegaHaarCompletion_pair_zero_right]

theorem r245C_E_one_zero_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE1 o b (r245CE0 o b U) = omegaHaarCompletion_zero o :=
  r245C_E_one_on_zero o b _ (r245C_E_zero_eigen o b U)

theorem r245C_E_one_middle_zero (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE1 o b (r245CEmid o b U) = omegaHaarCompletion_zero o :=
  r245C_E_one_on_middle o b _ (r245C_E_middle_eigen o b U)

theorem r245C_E_sum (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (r245CE0 o b U) (omegaHaarCompletion_add o (r245CEmid o b U) (r245CE1 o b U)) = U := by
  unfold r245CE0 r245CEmid r245CE1
  rw [r245C_quad_add_coeff,r245C_quad_add_coeff]
  refine (r245C_quad_congr o b U (r229_scalar_sum0 (r245L b) (r245N b)) (r229_scalar_sum1 (r245L b) (r245N b))
    (r229_scalar_sum2 (r245L b) (r245N b))).trans ?_
  unfold r245CQuad
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero]

theorem r245C_A_reconstruct (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_add o (omegaHaarCompletion_scale o (r245L b) (r245CEmid o b U)) (r245CE1 o b U) = r245A o b U := by
  unfold r245CEmid r245CE1
  rw [r245C_quad_scale_coeff,r245C_quad_add_coeff]
  refine (r245C_quad_congr o b U (r229_scalar_recon0 (r245L b) (r245N b))
    (r229_scalar_recon1 (r245L b) (r245N b) (r245C_normalizes b)) (r229_scalar_recon2 (r245L b) (r245N b))).trans ?_
  unfold r245CQuad
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]


/-! ## Nichtnullheit -/

theorem r245C_E_zero_nonzero (o : OmegaNode TreeN.zero) (b : TreeN) :
    r245CE0 o b (r227BranchVector o TreeN.one) ≠ omegaHaarCompletion_zero o := by
  rw [r245C_E_zero_on_zero o b _ (r245_endpoint_zero o b).1.2]
  exact (r245_endpoint_zero o b).2

theorem r245C_E_middle_nonzero (o : OmegaNode TreeN.zero) (b : TreeN) :
    r245CEmid o b (r229Witness o) ≠ omegaHaarCompletion_zero o := by
  rw [r245C_E_middle_on_middle o b _ (r244C_compression o b)]
  exact (r96E_P55 o).2

theorem r245C_E_one_nonzero (o : OmegaNode TreeN.zero) (b : TreeN) :
    r245CE1 o b (r227BranchVector o TreeN.zero) ≠ omegaHaarCompletion_zero o := by
  rw [r245C_E_one_on_one o b _ (r245_endpoint_one o b).1.2]
  exact (r245_endpoint_one o b).2

/-! ## Eigenraum-Äquivalenzen -/

theorem r245C_eigen_zero_iff (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b U = omegaHaarCompletion_scale o 𝟘 U ↔ r245CE0 o b U = U := by
  constructor
  · exact r245C_E_zero_on_zero o b U
  · intro h
    have e := r245C_E_zero_eigen o b U
    rw [h] at e
    exact e

theorem r245C_eigen_middle_iff (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b U = omegaHaarCompletion_scale o (r245L b) U ↔ r245CEmid o b U = U := by
  constructor
  · exact r245C_E_middle_on_middle o b U
  · intro h
    have e := r245C_E_middle_eigen o b U
    rw [h] at e
    exact e

theorem r245C_eigen_one_iff (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b U = omegaHaarCompletion_scale o 𝟙 U ↔ r245CE1 o b U = U := by
  constructor
  · exact r245C_E_one_on_one o b U
  · intro h
    have e := r245C_E_one_eigen o b U
    rw [h] at e
    exact e

/-! ## Identifikation mit R245 und den geforderten Formen -/

private theorem r245C_cert_mid : polyCheck
    ((PE.zero*(PE.var TreeN.zero))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+
      ((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by
  decide +kernel

/-- Der mittlere Lagrange-Projektor ist genau der R245-Projektor `r245Middle`. -/
theorem r245C_E_middle_eq (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CEmid o b U = r245Middle o b U := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r245CEmid r245CQuad r245Middle
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (ρ := lookup [omegaHaarCompletion_pair o C U,r245N b,omegaHaarCompletion_pair o C (r245A o b U),
    omegaHaarCompletion_pair o C (r245A o b (r245A o b U))]) r245C_cert_mid

/-- Rang eins des mittleren Projektors in Lagrange-Form. -/
theorem r245C_E_middle_rank_one (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CEmid o b U = omegaHaarCompletion_scale o (omegaHaarCompletion_pair o U (r229Witness o)) (r229Witness o) :=
  (r245C_E_middle_eq o b U).trans (r245_middle_rank_one o b U)

-- x, N, L, y, z
private theorem r245C_cert_E1 : polyCheck
    ((PE.zero*(PE.var TreeN.zero))+(((-(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+
      (((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var r242C_i4))))
    (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*
      ((PE.zero*(PE.var TreeN.zero))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+
        ((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var r242C_i4)))))))+
      ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ TreeN.zero))*((PE.one+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-PE.one)))) = true := by
  decide +kernel

private theorem r245C_E_one_pair (o : OmegaNode TreeN.zero) (b : TreeN) (U C : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o C (r245CE1 o b U) =
      omegaHaarCompletion_pair o C (r245A o b U) + -(r245L b*omegaHaarCompletion_pair o C (r245CEmid o b U)) := by
  unfold r245CE1 r245CEmid r245CQuad
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  have hn := r245C_normalizes b
  generalize omegaHaarCompletion_pair o C U = x
  generalize omegaHaarCompletion_pair o C (r245A o b (r245A o b U)) = z
  generalize omegaHaarCompletion_pair o C (r245A o b U) = y
  generalize r245N b = N at hn ⊢
  generalize r245L b = L at hn ⊢
  calc _ = (y+(-(L*((𝟘*x)+((N*y)+((-N)*z))))))+(y*((N*((𝟙+(-L))*L))+(-𝟙))) :=
        polyCheck_sound (ρ := lookup [x,N,L,y,z]) r245C_cert_E1
    _ = _ := by rw [hn,add_neg_cancel,mul_zero,add_zero]

/-- `E₁ = A − λ E_λ`. -/
theorem r245C_E_one_form (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE1 o b U = omegaHaarCompletion_difference o (r245A o b U)
      (omegaHaarCompletion_scale o (r245L b) (r245CEmid o b U)) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [r245C_E_one_pair,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

-- x, m, e
private theorem r245C_cert_E0 : polyCheck
    ((((PE.var TreeN.zero)+((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.var (TreeN.succ TreeN.zero))))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))
    (PE.var TreeN.zero) = true := by decide +kernel

/-- `E₀ = I − E_λ − E₁`. -/
theorem r245C_E_zero_form (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE0 o b U = omegaHaarCompletion_difference o (omegaHaarCompletion_difference o U (r245CEmid o b U))
      (r245CE1 o b U) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  have h := congrArg (omegaHaarCompletion_pair o C) (r245C_E_sum o b U)
  simp only [omegaHaarCompletion_pair_add_right] at h
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,← h]
  exact (polyCheck_sound (ρ := lookup [omegaHaarCompletion_pair o C (r245CE0 o b U),
    omegaHaarCompletion_pair o C (r245CEmid o b U),omegaHaarCompletion_pair o C (r245CE1 o b U)]) r245C_cert_E0).symm

/-! ## Dichtheitskriterium und q-Unabhängigkeit der Endprojektoren -/

/-- Ein P-fixierter Vektor, der zu allen balancierten binären Haar-Blöcken orthogonal ist, verschwindet. -/
theorem r245C_zero_of_block_orth (o : OmegaNode TreeN.zero) (R : OmegaHaarNamedEnergyCompletion o)
    (hR : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) R = R)
    (hb : ∀ (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar),
      FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘 →
      omegaHaarCompletion_pair o R (r228Block o (omegaHaarWitnessBinaryIndex o) w A) = 𝟘) :
    R = omegaHaarCompletion_zero o := by
  have hsum : ∀ (A : Word (Child (TreeN.succ TreeN.one)) → TreeN → QStar)
      (L : List (Word (Child (TreeN.succ TreeN.one))))
      (hA : ∀ u, InL u L → FinSum.sumC (TreeN.succ TreeN.one) (fun c => A u c.idx) = 𝟘),
      omegaHaarCompletion_pair o R
        (r228Finite o (omegaHaarWitnessBinaryIndex o) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
          (r228_blockSum_balanced TreeN.zero A L)) = 𝟘 := by
    intro A L
    induction L with
    | nil =>
      intro _
      refine (congrArg (omegaHaarCompletion_pair o R) (r228_finite_zero o (omegaHaarWitnessBinaryIndex o))).trans ?_
      exact omegaHaarCompletion_pair_zero_right o R
    | cons u L ih =>
      intro hA
      let a := omegaHaarWitnessBinaryIndex o
      let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
      refine (congrArg (omegaHaarCompletion_pair o R)
        (r228_finite_add o a (r228BlockPot TreeN.zero u (A u)) g
          (omegaHaarWordPot_balanced _) (r228_blockSum_balanced TreeN.zero A L))).trans ?_
      rw [omegaHaarCompletion_pair_add_right]
      change omegaHaarCompletion_pair o R (r228Block o a u (A u)) +
        omegaHaarCompletion_pair o R (r228Finite o a g (r228_blockSum_balanced TreeN.zero A L)) = 𝟘
      rw [hb u (A u) (hA u (Or.inl rfl)),zero_add]
      exact ih (fun v hv => hA v (Or.inr hv))
  apply r228_fixed_orthogonal_finite_zero o (omegaHaarWitnessBinaryIndex o) R hR
  intro f hf
  let a := omegaHaarWitnessBinaryIndex o
  let A := omegaHaarCodeAmplitude TreeN.zero f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot TreeN.zero (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced TreeN.zero A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition TreeN.zero f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (omegaHaarCompletion_pair o R)
    (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (omegaHaarCompletion_pair o R) (r228_finite_add o a c g hc hg)).trans ?_
  rw [omegaHaarCompletion_pair_add_right]
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have hpair := (congrArg (omegaHaarCompletion_pair o R) hzero).trans (omegaHaarCompletion_pair_zero_right o R)
  rw [hpair,zero_add]
  exact hsum A L (fun u _ => omegaHaarCodeAmplitude_balanced TreeN.zero f hf u)

/-- Das Bild von `E₁` ist P-fixiert. -/
theorem r245C_E_one_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r245CE1 o b U) = r245CE1 o b U := by
  have e := r245C_E_one_eigen o b U
  rw [omegaHaarCompletion_scale_one] at e
  rw [← e]
  exact omegaHaarAngle_fixed_range o _ _ _

/-- Auf jedem balancierten binären Haar-Block stimmen `E₁` für verschiedene Aritäten überein. -/
theorem r245C_E_one_block_q (o : OmegaNode TreeN.zero) (b d : TreeN)
    (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r245CE1 o b (r228Block o (omegaHaarWitnessBinaryIndex o) w A) =
      r245CE1 o d (r228Block o (omegaHaarWitnessBinaryIndex o) w A) := by
  cases r228_word_empty_or_suffix w with
  | inl h =>
    subst h
    exact (r245C_E_one_on_middle o b _ (r245_root_angle o b A hA).2).trans
      (r245C_E_one_on_middle o d _ (r245_root_angle o d A hA).2).symm
  | inr h =>
    obtain ⟨v,c,hc⟩ := h
    subst hc
    cases Child.two_cases c with
    | inl h =>
      rw [h]
      exact (r245C_E_one_on_one o b _ (r245_block_one o b v A hA).2).trans
        (r245C_E_one_on_one o d _ (r245_block_one o d v A hA).2).symm
    | inr h =>
      rw [h]
      exact (r245C_E_one_on_zero o b _ (r245_block_zero o b v A hA).2).trans
        (r245C_E_one_on_zero o d _ (r245_block_zero o d v A hA).2).symm

/-- **q-Unabhängigkeit von E₁.** -/
theorem r245C_E_one_q_independent (o : OmegaNode TreeN.zero) (b d : TreeN) (X : OmegaHaarNamedEnergyCompletion o) :
    r245CE1 o b X = r245CE1 o d X := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply r245C_zero_of_block_orth o
  · rw [omegaHaarCompletion_reminimize_difference,r245C_E_one_fixed,r245C_E_one_fixed]
  · intro w A hA
    rw [omegaHaarCompletion_pair_difference_left,r245C_E_one_selfAdjoint,r245C_E_one_selfAdjoint o d,
      r245C_E_one_block_q o b d w A hA,add_neg_cancel]

/-- **q-Unabhängigkeit von E_λ** (Lagrange-Form). -/
theorem r245C_E_middle_q_independent (o : OmegaNode TreeN.zero) (b d : TreeN) (X : OmegaHaarNamedEnergyCompletion o) :
    r245CEmid o b X = r245CEmid o d X := by
  rw [r245C_E_middle_eq,r245C_E_middle_eq]
  exact r245_middle_q_independent o b d X

/-- **q-Unabhängigkeit von E₀.** -/
theorem r245C_E_zero_q_independent (o : OmegaNode TreeN.zero) (b d : TreeN) (X : OmegaHaarNamedEnergyCompletion o) :
    r245CE0 o b X = r245CE0 o d X := by
  rw [r245C_E_zero_form,r245C_E_zero_form o d,r245C_E_middle_q_independent o b d,r245C_E_one_q_independent o b d]

/-- Fixraum und Kern der Kompression hängen nicht von der Arität ab. -/
theorem r245C_fix_q_independent (o : OmegaNode TreeN.zero) (b d : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b U = omegaHaarCompletion_scale o 𝟙 U ↔ r245A o d U = omegaHaarCompletion_scale o 𝟙 U := by
  rw [r245C_eigen_one_iff,r245C_eigen_one_iff,r245C_E_one_q_independent o b d]

theorem r245C_kernel_q_independent (o : OmegaNode TreeN.zero) (b d : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245A o b U = omegaHaarCompletion_scale o 𝟘 U ↔ r245A o d U = omegaHaarCompletion_scale o 𝟘 U := by
  rw [r245C_eigen_zero_iff,r245C_eigen_zero_iff,r245C_E_zero_q_independent o b d]

/-- Zusammenfassung: gemeinsame orthogonale Zerlegung der Tiefe-eins-Familie; nur der mittlere Eigenwert hängt von q ab. -/
theorem r245C_common_decomposition (o : OmegaNode TreeN.zero) (b d : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r245CE0 o b U = r245CE0 o d U ∧ r245CEmid o b U = r245CEmid o d U ∧ r245CE1 o b U = r245CE1 o d U ∧
    r245A o b U = omegaHaarCompletion_add o (omegaHaarCompletion_scale o (r245L b) (r245CEmid o b U)) (r245CE1 o b U) :=
  ⟨r245C_E_zero_q_independent o b d U,r245C_E_middle_q_independent o b d U,r245C_E_one_q_independent o b d U,
    (r245C_A_reconstruct o b U).symm⟩

end LocalStar.Rootless
