import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R253_CompressionScalarCertificates
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R245_BINARY_Q_RANK.R245C_EndpointProjectors
import RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix
import RESEARCH_R246_ANCESTOR_MATRIX.R246C_AncestorInvariance
import RESEARCH_R247_GLOBAL_ORDER.R247_CompressionAlgebra
import RESEARCH_R247_GLOBAL_ORDER.R247_AncestorKernel

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R247C – Projektorzerlegung für beliebige nichtleere binäre Pfade

Generischer Teil (beliebige Anker `a d`, Parameter `l n` mit Kubik `hp` bzw. Normierung `hn`):
Wirkung der drei Lagrange-Projektoren `r247E0/r247Emid/r247E1` auf die drei Eigenräume,
Selbstadjungiertheit, Idempotenz, wechselseitiges Verschwinden, Orthogonalität, Eigenraum-Äquivalenzen,
`E₀ = I − E_mid − E₁`, sowie die Wirkung auf Vektoren, die `A` in eine `l`-Eigenmode schickt.

Pfadteil (`π = x :: ρ`, Anker `d = ⟨node π, succ b⟩`, `l = Λ_k λ_b`, `n = 1/((1−l)l)`, `k = |π|`):
* Positivität `0 < l < 1` (genauer `l ≤ 2·(1/4)`), Normierung `n(1−l)l = 1`, `κ Λ_k = 1` mit `κ = Λ_k⁻¹`;
* Blockwirkung über die konstruktive R246C-Trichotomie;
* **Rang-eins-Mittelform** `E_mid X = Λ_k⁻¹ E(X,η_π) η_π` auf dem ganzen Träger (R245C-Dichtheit);
* Spektralform `A X = λ_b E(X,η_π) η_π + E₁ X`;
* q-Unabhängigkeit von `E_mid`, `E₁`, `E₀` bei festem Pfad;
* Nichtnullheit aller drei Projektoren (η_π, U_π, Geschwistermode).
Keine Wahl, kein `by_cases` auf nicht entscheidbaren Aussagen. -/

/-! ## Generische Projektorlemmata -/

theorem r247C_E0_on_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟘 U) :
    r247E0 o a d l n U = U := by
  unfold r247E0
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_zero_at_zero l n,omegaHaarCompletion_scale_one]

theorem r247C_E0_on_middle (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hn : n*((𝟙 + -l)*l) = 𝟙) (U : OmegaHaarNamedEnergyCompletion o)
    (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o l U) :
    r247E0 o a d l n U = omegaHaarCompletion_zero o := by
  unfold r247E0
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_zero_at_middle l n hn,omegaHaarCompletion_scale_zero]

theorem r247C_E0_on_one (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hn : n*((𝟙 + -l)*l) = 𝟙) (U : OmegaHaarNamedEnergyCompletion o)
    (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟙 U) :
    r247E0 o a d l n U = omegaHaarCompletion_zero o := by
  unfold r247E0
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_zero_at_one l n hn,omegaHaarCompletion_scale_zero]

theorem r247C_Emid_on_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟘 U) :
    r247Emid o a d l n U = omegaHaarCompletion_zero o := by
  unfold r247Emid
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_middle_at_zero l n,omegaHaarCompletion_scale_zero]

theorem r247C_Emid_on_middle (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hn : n*((𝟙 + -l)*l) = 𝟙) (U : OmegaHaarNamedEnergyCompletion o)
    (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o l U) :
    r247Emid o a d l n U = U := by
  unfold r247Emid
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_middle_at_middle l n hn,omegaHaarCompletion_scale_one]

theorem r247C_Emid_on_one (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟙 U) :
    r247Emid o a d l n U = omegaHaarCompletion_zero o := by
  unfold r247Emid
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_middle_at_one l n,omegaHaarCompletion_scale_zero]

theorem r247C_E1_on_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟘 U) :
    r247E1 o a d l n U = omegaHaarCompletion_zero o := by
  unfold r247E1
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_one_at_zero l n,omegaHaarCompletion_scale_zero]

theorem r247C_E1_on_middle (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o l U) :
    r247E1 o a d l n U = omegaHaarCompletion_zero o := by
  unfold r247E1
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_one_at_middle l n,omegaHaarCompletion_scale_zero]

theorem r247C_E1_on_one (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hn : n*((𝟙 + -l)*l) = 𝟙) (U : OmegaHaarNamedEnergyCompletion o)
    (h : omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟙 U) :
    r247E1 o a d l n U = U := by
  unfold r247E1
  rw [r247_quad_on_eigen o a d _ _ _ _ U h,r229_scalar_one_at_one l n hn,omegaHaarCompletion_scale_one]

theorem r247C_E0_selfAdjoint (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r247E0 o a d l n U) V = omegaHaarCompletion_pair o U (r247E0 o a d l n V) :=
  r247_quad_selfAdjoint o a d _ _ _ U V

theorem r247C_Emid_selfAdjoint (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r247Emid o a d l n U) V = omegaHaarCompletion_pair o U (r247Emid o a d l n V) :=
  r247_quad_selfAdjoint o a d _ _ _ U V

theorem r247C_E1_selfAdjoint (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r247E1 o a d l n U) V = omegaHaarCompletion_pair o U (r247E1 o a d l n V) :=
  r247_quad_selfAdjoint o a d _ _ _ U V

theorem r247C_E0_idem (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247E0 o a d l n (r247E0 o a d l n U) = r247E0 o a d l n U :=
  r247C_E0_on_zero o a d l n _ (r247_E_zero_eigen o a d l n hp hn U)

theorem r247C_Emid_idem (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247Emid o a d l n (r247Emid o a d l n U) = r247Emid o a d l n U :=
  r247C_Emid_on_middle o a d l n hn _ (r247_E_middle_eigen o a d l n hp U)

theorem r247C_E1_idem (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247E1 o a d l n (r247E1 o a d l n U) = r247E1 o a d l n U :=
  r247C_E1_on_one o a d l n hn _ (r247_E_one_eigen o a d l n hp U)

theorem r247C_E0_Emid_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247E0 o a d l n (r247Emid o a d l n U) = omegaHaarCompletion_zero o :=
  r247C_E0_on_middle o a d l n hn _ (r247_E_middle_eigen o a d l n hp U)

theorem r247C_E0_E1_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247E0 o a d l n (r247E1 o a d l n U) = omegaHaarCompletion_zero o :=
  r247C_E0_on_one o a d l n hn _ (r247_E_one_eigen o a d l n hp U)

theorem r247C_Emid_E0_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247Emid o a d l n (r247E0 o a d l n U) = omegaHaarCompletion_zero o :=
  r247C_Emid_on_zero o a d l n _ (r247_E_zero_eigen o a d l n hp hn U)

theorem r247C_Emid_E1_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247Emid o a d l n (r247E1 o a d l n U) = omegaHaarCompletion_zero o :=
  r247C_Emid_on_one o a d l n _ (r247_E_one_eigen o a d l n hp U)

theorem r247C_E1_E0_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247E1 o a d l n (r247E0 o a d l n U) = omegaHaarCompletion_zero o :=
  r247C_E1_on_zero o a d l n _ (r247_E_zero_eigen o a d l n hp hn U)

theorem r247C_E1_Emid_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247E1 o a d l n (r247Emid o a d l n U) = omegaHaarCompletion_zero o :=
  r247C_E1_on_middle o a d l n _ (r247_E_middle_eigen o a d l n hp U)

theorem r247C_E0_Emid_orthogonal (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r247E0 o a d l n U) (r247Emid o a d l n V) = 𝟘 := by
  rw [r247C_E0_selfAdjoint,r247C_E0_Emid_zero o a d l n hp hn,omegaHaarCompletion_pair_zero_right]

theorem r247C_E0_E1_orthogonal (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r247E0 o a d l n U) (r247E1 o a d l n V) = 𝟘 := by
  rw [r247C_E0_selfAdjoint,r247C_E0_E1_zero o a d l n hp hn,omegaHaarCompletion_pair_zero_right]

theorem r247C_Emid_E1_orthogonal (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o)
    (U V : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r247Emid o a d l n U) (r247E1 o a d l n V) = 𝟘 := by
  rw [r247C_Emid_selfAdjoint,r247C_Emid_E1_zero o a d l n hp,omegaHaarCompletion_pair_zero_right]

theorem r247C_eigen_zero_iff (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟘 U ↔ r247E0 o a d l n U = U := by
  constructor
  · exact r247C_E0_on_zero o a d l n U
  · intro h
    have e := r247_E_zero_eigen o a d l n hp hn U
    rw [h] at e
    exact e

theorem r247C_eigen_middle_iff (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d U = omegaHaarCompletion_scale o l U ↔ r247Emid o a d l n U = U := by
  constructor
  · exact r247C_Emid_on_middle o a d l n hn U
  · intro h
    have e := r247_E_middle_eigen o a d l n hp U
    rw [h] at e
    exact e

theorem r247C_eigen_one_iff (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟙 U ↔ r247E1 o a d l n U = U := by
  constructor
  · exact r247C_E1_on_one o a d l n hn U
  · intro h
    have e := r247_E_one_eigen o a d l n hp U
    rw [h] at e
    exact e

/-- Die Bilder von `E_mid` und `E₁` liegen im Fixsektor des ersten Ankers. -/
theorem r247C_Emid_fixed (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_reminimize o a (r247Emid o a d l n U) = r247Emid o a d l n U := by
  unfold r247Emid r247Quad
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarAngle_fixed_range,
    omegaHaarCompletion_scale_zero,omegaHaarCompletion_reminimize_zero]

theorem r247C_E1_fixed (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_reminimize o a (r247E1 o a d l n U) = r247E1 o a d l n U := by
  unfold r247E1 r247Quad
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarAngle_fixed_range,
    omegaHaarCompletion_scale_zero,omegaHaarCompletion_reminimize_zero]

-- x,m,e
private theorem r247C_cert_e0 : polyCheck
    ((((PE.var TreeN.zero)+((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.var (TreeN.succ TreeN.zero))))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))
    (PE.var TreeN.zero) = true := by
  decide +kernel

/-- `E₀ = I − E_mid − E₁`. -/
theorem r247C_E0_form (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion o) :
    r247E0 o a d l n U = omegaHaarCompletion_difference o
      (omegaHaarCompletion_difference o U (r247Emid o a d l n U)) (r247E1 o a d l n U) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  have h := congrArg (omegaHaarCompletion_pair o C) (r247_E_sum o a d l n U)
  simp only [omegaHaarCompletion_pair_add_right] at h
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,← h]
  exact (polyCheck_sound (ρ := lookup [omegaHaarCompletion_pair o C (r247E0 o a d l n U),
    omegaHaarCompletion_pair o C (r247Emid o a d l n U),omegaHaarCompletion_pair o C (r247E1 o a d l n U)]) r247C_cert_e0).symm

/-! ## Wirkung auf Vektoren, die `A` auf eine `l`-Eigenmode abbildet -/

-- x,n,a,l,e
private theorem r247C_cert_mid1 : polyCheck
    ((PE.zero*(PE.var TreeN.zero))+(((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((-(PE.var (TreeN.succ TreeN.zero)))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))
    (((PE.var (TreeN.succ TreeN.zero))*((PE.one+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by
  decide +kernel

theorem r247C_Emid_on_feed (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n α : TreeR QStar)
    (V η : OmegaHaarNamedEnergyCompletion o)
    (h : omegaHaarAngle o a d V = omegaHaarCompletion_scale o α η)
    (he : omegaHaarAngle o a d η = omegaHaarCompletion_scale o l η) :
    r247Emid o a d l n V = omegaHaarCompletion_scale o (n*((𝟙 + -l)*α)) η := by
  have h2 : omegaHaarAngle o a d (omegaHaarAngle o a d V) = omegaHaarCompletion_scale o (α*l) η := by
    rw [h,r227_angle_scale,he,omegaHaarCompletion_scale_mul]
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r247Emid r247Quad
  rw [h2,h]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact polyCheck_sound (ρ := lookup [omegaHaarCompletion_pair o C V,n,α,l,omegaHaarCompletion_pair o C η]) r247C_cert_mid1

-- x,n,a,l,e
private theorem r247C_cert_one1 : polyCheck
    ((PE.zero*(PE.var TreeN.zero))+(((-(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))
    PE.zero = true := by
  decide +kernel

theorem r247C_E1_on_feed (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l n α : TreeR QStar)
    (V η : OmegaHaarNamedEnergyCompletion o)
    (h : omegaHaarAngle o a d V = omegaHaarCompletion_scale o α η)
    (he : omegaHaarAngle o a d η = omegaHaarCompletion_scale o l η) :
    r247E1 o a d l n V = omegaHaarCompletion_zero o := by
  have h2 : omegaHaarAngle o a d (omegaHaarAngle o a d V) = omegaHaarCompletion_scale o (α*l) η := by
    rw [h,r227_angle_scale,he,omegaHaarCompletion_scale_mul]
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r247E1 r247Quad
  rw [h2,h]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right]
  exact polyCheck_sound (ρ := lookup [omegaHaarCompletion_pair o C V,n,α,l,omegaHaarCompletion_pair o C η]) r247C_cert_one1

/-! ## Pfadparameter, Positivität und Normierung -/

abbrev r247CLamQ (π : R246BinaryWord) (b : TreeN) : QStar := r246CLam (Word.depth π)*r244Lambda b
abbrev r247CL (π : R246BinaryWord) (b : TreeN) : TreeR QStar := TreeR.ofQ (r247CLamQ π b)
abbrev r247CN (π : R246BinaryWord) (b : TreeN) : TreeR QStar :=
  TreeR.ofQ (inv ((𝟙 + -r247CLamQ π b)*r247CLamQ π b))
/-- `κ_π = Λ_{|π|}⁻¹`. -/
abbrev r247CK (π : R246BinaryWord) : TreeR QStar := TreeR.ofQ (inv (r246CLam (Word.depth π)))

theorem r247C_quarter_nonneg : (𝟘 : QStar) ≤ r242QuarterQ := by decide +kernel

theorem r247C_lam_nonneg (k : TreeN) : (𝟘 : QStar) ≤ r246CLam k := by
  induction k with
  | nil => exact TOField.le_refl _
  | cons u k ih =>
    cases u
    change (𝟘 : QStar) ≤ r242QuarterQ*r246CLam k + 𝟙
    exact TOField.le_trans (TOField.mul_nonneg r247C_quarter_nonneg ih)
      (TOField.le_add_of_nonneg_right TOField.zero_le_one)

theorem r247C_lam_succ_ge_one (k : TreeN) : (𝟙 : QStar) ≤ r246CLam (TreeN.succ k) := by
  change (𝟙 : QStar) ≤ r242QuarterQ*r246CLam k + 𝟙
  have h := TOField.le_add_of_nonneg_right (x := (𝟙 : QStar)) (TOField.mul_nonneg r247C_quarter_nonneg (r247C_lam_nonneg k))
  rw [add_comm] at h
  exact h

theorem r247C_lam_le_two (k : TreeN) : r246CLam k ≤ (𝟙+𝟙 : QStar) := by
  induction k with
  | nil =>
    change (𝟘 : QStar) ≤ 𝟙+𝟙
    decide +kernel
  | cons u k ih =>
    cases u
    change r242QuarterQ*r246CLam k + 𝟙 ≤ (𝟙+𝟙 : QStar)
    have h2 : r242QuarterQ*(𝟙+𝟙) + 𝟙 ≤ (𝟙+𝟙 : QStar) := by decide +kernel
    exact TOField.le_trans (TOField.add_le_add_right 𝟙 (TOField.mul_le_mul_of_nonneg_left r247C_quarter_nonneg ih)) h2

theorem r247C_path_Lam_pos (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) :
    (𝟘 : QStar) < r246CLam (Word.depth (x :: ρ)) :=
  TOField.lt_of_lt_of_le TOField.zero_lt_one (r247C_lam_succ_ge_one (Word.depth ρ))

/-- `0 < λ_π` für nichtleere Pfade. -/
theorem r247C_path_lam_pos (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) (b : TreeN) :
    (𝟘 : QStar) < r247CLamQ (x :: ρ) b :=
  TOField.mul_pos (r247C_path_Lam_pos x ρ) (r244_lambda_pos b)

/-- `λ_π ≤ 2·(1/4) < 1` für jeden Pfad. -/
theorem r247C_lam_le_half (π : R246BinaryWord) (b : TreeN) : r247CLamQ π b ≤ (𝟙+𝟙)*r242QuarterQ :=
  TOField.mul_le_mul (r247C_lam_nonneg _) (r247C_lam_le_two _) (TOField.le_of_lt (r244_lambda_pos b))
    (r244_lambda_le_quarter b)

theorem r247C_lam_lt_one (π : R246BinaryWord) (b : TreeN) : r247CLamQ π b < 𝟙 := by
  have h : (𝟙+𝟙)*r242QuarterQ < (𝟙 : QStar) := by decide +kernel
  exact TOField.lt_of_le_of_lt (r247C_lam_le_half π b) h

theorem r247C_path_factor_pos (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) (b : TreeN) :
    (𝟘 : QStar) < (𝟙 + -r247CLamQ (x :: ρ) b)*r247CLamQ (x :: ρ) b := by
  have hp := TOField.add_lt_add_right (-r247CLamQ (x :: ρ) b) (r247C_lam_lt_one (x :: ρ) b)
  rw [add_neg_cancel] at hp
  exact TOField.mul_pos hp (r247C_path_lam_pos x ρ b)

/-- Normierung `n(1−l)l = 1`. -/
theorem r247C_path_normalizes (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) (b : TreeN) :
    r247CN (x :: ρ) b*((𝟙 + -r247CL (x :: ρ) b)*r247CL (x :: ρ) b) = 𝟙 := by
  have hf : (𝟙 + -r247CL (x :: ρ) b)*r247CL (x :: ρ) b =
      TreeR.ofQ ((𝟙 + -r247CLamQ (x :: ρ) b)*r247CLamQ (x :: ρ) b) := by
    rw [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one]
  rw [hf]
  change TreeR.ofQ (inv ((𝟙 + -r247CLamQ (x :: ρ) b)*r247CLamQ (x :: ρ) b))*
    TreeR.ofQ ((𝟙 + -r247CLamQ (x :: ρ) b)*r247CLamQ (x :: ρ) b) = 𝟙
  rw [← TreeR.ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos (r247C_path_factor_pos x ρ b)),TreeR.ofQ_one]

/-- `κ_π Λ_{|π|} = 1`. -/
theorem r247C_path_kappa (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) :
    r247CK (x :: ρ)*TreeR.ofQ (r246CLam (Word.depth (x :: ρ))) = 𝟙 := by
  change TreeR.ofQ (inv (r246CLam (Word.depth (x :: ρ))))*TreeR.ofQ (r246CLam (Word.depth (x :: ρ))) = 𝟙
  rw [← TreeR.ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos (r247C_path_Lam_pos x ρ)),TreeR.ofQ_one]

/-- Globales kubisches Polynom am Pfadanker (R246C, `π = x :: ρ`). -/
theorem r247C_path_poly (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) (b : TreeN) :
    ∀ X : R174Vector o, r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b)
      (r247CL (x :: ρ) b) X = omegaHaarCompletion_zero o :=
  fun X => r246C_annihilating_polynomial o [] x ρ b X

/-! ## Blockwirkung relativ zum Pfad -/

theorem r247C_block_below (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN) (u : R246BinaryWord)
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b) (r246CV o (appL u π) A) =
        omegaHaarCompletion_scale o 𝟙 (r246CV o (appL u π) A) ∧
      omegaHaarCompletion_pair o (r246CV o (appL u π) A) (r246CEta o π) = 𝟘 := by
  have hP : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r246CV o (appL u π) A) =
      r246CV o (appL u π) A := r228_block_fixed o (omegaHaarWitnessBinaryIndex o) (appL u π) A
  constructor
  · unfold omegaHaarAngle
    rw [hP,r246C_block_below_Qfixed o π b u A hA,hP,omegaHaarCompletion_scale_one]
  · rw [omegaHaarCompletion_pair_comm]
    exact r246C_eta_pair_off o π (appL u π) A hA (fun ⟨s,c,h⟩ => r246C_ne_ext π s c u h.symm)

theorem r247C_block_disjoint (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN) (wb : R246BinaryWord)
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘)
    (hd : ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) v) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b) (r246CV o wb A) =
        omegaHaarCompletion_scale o 𝟘 (r246CV o wb A) ∧
      omegaHaarCompletion_pair o (r246CV o wb A) (r246CEta o π) = 𝟘 := by
  have hP : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r246CV o wb A) = r246CV o wb A :=
    r228_block_fixed o (omegaHaarWitnessBinaryIndex o) wb A
  constructor
  · unfold omegaHaarAngle
    rw [hP,r246C_block_disjoint_zero o π b wb A hA hd,omegaHaarCompletion_reminimize_zero,
      omegaHaarCompletion_scale_zero]
  · rw [omegaHaarCompletion_pair_comm]
    refine r246C_eta_pair_off o π wb A hA ?_
    intro ⟨s,c,h⟩
    exact hd (omegaSelectedWordNode TreeN.zero o π)
      ((omegaSelectedCone_iff_suffix TreeN.zero o π π).mpr ⟨[],rfl⟩)
      ((omegaSelectedCone_iff_suffix TreeN.zero o wb π).mpr ⟨appL s [c],h⟩)

theorem r247C_block_ancestor (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (wb : R246BinaryWord) (b : TreeN)
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (appL (appL s [c]) wb) b) (r246CV o wb A) =
        omegaHaarCompletion_scale o (TreeR.ofQ (A TreeN.zero)*(TreeR.ofQ (r246Scale c s)*TreeR.ofQ (r244Lambda b)))
          (r246CEta o (appL (appL s [c]) wb)) ∧
      omegaHaarCompletion_pair o (r246CV o wb A) (r246CEta o (appL (appL s [c]) wb)) =
        TreeR.ofQ (A TreeN.zero)*TreeR.ofQ (r246Scale c s) := by
  constructor
  · rw [r246C_root_scale o wb A hA,r227_angle_scale,r246C_ancestor_action,omegaHaarCompletion_scale_mul]
  · rw [omegaHaarCompletion_pair_comm]
    exact r246C_eta_pair_anc o s c wb A hA

-- N,L,m,K,a,s
private theorem r247C_cert_anc : polyCheck
    ((PE.var TreeN.zero)*((PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(((PE.var TreeN.zero)*((PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.one+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero)))))))+((((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var TreeN.zero)*((PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+(-PE.one)))) = true := by
  decide +kernel

theorem r247C_anc_scalar (N l L m K a s : TreeR QStar) (hl : l = L*m) (h1 : N*((𝟙 + -l)*l) = 𝟙) (h2 : K*L = 𝟙) :
    N*((𝟙 + -l)*(a*(s*m))) = K*(a*s) := by
  subst hl
  calc _ = K*(a*s)+(N*((𝟙+-(L*m))*(a*(s*m))))*(𝟙+-(K*L))+((a*s)*K)*(N*((𝟙+-(L*m))*(L*m))+-𝟙) :=
        polyCheck_sound (ρ := lookup [N,L,m,K,a,s]) r247C_cert_anc
    _ = _ := by simp only [h1,h2,add_neg_cancel,mul_zero,add_zero]

/-- Rang-eins-Form des mittleren Projektors auf jedem balancierten binären Haar-Block. -/
theorem r247C_Emid_block (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN)
    (hn : r247CN π b*((𝟙 + -r247CL π b)*r247CL π b) = 𝟙)
    (hk : r247CK π*TreeR.ofQ (r246CLam (Word.depth π)) = 𝟙)
    (wb : R246BinaryWord) (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r247Emid o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b) (r247CL π b) (r247CN π b) (r246CV o wb A) =
      omegaHaarCompletion_scale o (r247CK π*omegaHaarCompletion_pair o (r246CV o wb A) (r246CEta o π)) (r246CEta o π) := by
  rcases r246C_trichotomy o π wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
  · subst hu
    obtain ⟨h1,h2⟩ := r247C_block_below o π b u A hA
    rw [r247C_Emid_on_one o _ _ _ _ _ h1,h2,mul_zero,omegaHaarCompletion_scale_zero]
  · subst hs
    obtain ⟨h1,h2⟩ := r247C_block_ancestor o s c wb b A hA
    rw [r247C_Emid_on_feed o _ _ _ _ _ _ _ h1 (r246C_eta_eigen o b _),h2]
    exact congrArg (fun r => omegaHaarCompletion_scale o r (r246CEta o (appL (appL s [c]) wb)))
      (r247C_anc_scalar _ _ _ _ _ _ _ (TreeR.ofQ_mul _ _) hn hk)
  · obtain ⟨h1,h2⟩ := r247C_block_disjoint o π b wb A hA hd
    rw [r247C_Emid_on_zero o _ _ _ _ _ h1,h2,mul_zero,omegaHaarCompletion_scale_zero]

-- K,v,x
private theorem r247C_cert_orth : polyCheck
    ((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero)))))
    PE.zero = true := by
  decide +kernel

/-- **Rang-eins-Mittelform** auf dem ganzen Träger: `E_mid X = Λ_k⁻¹ E(X,η_π) η_π`. -/
theorem r247C_Emid_rank_one (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN)
    (hn : r247CN π b*((𝟙 + -r247CL π b)*r247CL π b) = 𝟙)
    (hk : r247CK π*TreeR.ofQ (r246CLam (Word.depth π)) = 𝟙) (X : R174Vector o) :
    r247Emid o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b) (r247CL π b) (r247CN π b) X =
      omegaHaarCompletion_scale o (r247CK π*omegaHaarCompletion_pair o X (r246CEta o π)) (r246CEta o π) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply r245C_zero_of_block_orth o
  · rw [omegaHaarCompletion_reminimize_difference,r247C_Emid_fixed,omegaHaarCompletion_reminimize_scale,
      r246C_eta_fixed]
  · intro w A hA
    rw [omegaHaarCompletion_pair_difference_left,r247C_Emid_selfAdjoint]
    change omegaHaarCompletion_pair o X (r247Emid o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b) (r247CL π b)
        (r247CN π b) (r246CV o w A)) +
      -omegaHaarCompletion_pair o (omegaHaarCompletion_scale o (r247CK π*omegaHaarCompletion_pair o X (r246CEta o π))
        (r246CEta o π)) (r246CV o w A) = 𝟘
    rw [r247C_Emid_block o π b hn hk w A hA,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_comm o (r246CEta o π) (r246CV o w A)]
    exact polyCheck_sound (ρ := lookup [r247CK π,omegaHaarCompletion_pair o (r246CV o w A) (r246CEta o π),
      omegaHaarCompletion_pair o X (r246CEta o π)]) r247C_cert_orth

/-! ## Pfadinstanz: vollständige Zerlegung für `π = x :: ρ` -/

theorem r247C_path_rank_one (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b : TreeN) (X : R174Vector o) :
    r247Emid o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b) X =
      omegaHaarCompletion_scale o (r247CK (x :: ρ)*omegaHaarCompletion_pair o X (r246CEta o (x :: ρ))) (r246CEta o (x :: ρ)) :=
  r247C_Emid_rank_one o (x :: ρ) b (r247C_path_normalizes x ρ b) (r247C_path_kappa x ρ) X

/-- Sammelsatz: Eigenwirkung, Zerlegung der Eins, Rekonstruktion, Idempotenz, Selbstadjungiertheit, Orthogonalität. -/
theorem r247C_path_decomposition (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b : TreeN) (U V : R174Vector o) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := r247PathIndex o (x :: ρ) b
    let l := r247CL (x :: ρ) b
    let n := r247CN (x :: ρ) b
    omegaHaarAngle o a d (r247E0 o a d l n U) = omegaHaarCompletion_scale o 𝟘 (r247E0 o a d l n U) ∧
    omegaHaarAngle o a d (r247Emid o a d l n U) = omegaHaarCompletion_scale o l (r247Emid o a d l n U) ∧
    omegaHaarAngle o a d (r247E1 o a d l n U) = omegaHaarCompletion_scale o 𝟙 (r247E1 o a d l n U) ∧
    omegaHaarCompletion_add o (r247E0 o a d l n U) (omegaHaarCompletion_add o (r247Emid o a d l n U) (r247E1 o a d l n U)) = U ∧
    omegaHaarCompletion_add o (omegaHaarCompletion_scale o l (r247Emid o a d l n U)) (r247E1 o a d l n U) =
      omegaHaarAngle o a d U ∧
    r247E0 o a d l n (r247E0 o a d l n U) = r247E0 o a d l n U ∧
    r247Emid o a d l n (r247Emid o a d l n U) = r247Emid o a d l n U ∧
    r247E1 o a d l n (r247E1 o a d l n U) = r247E1 o a d l n U ∧
    omegaHaarCompletion_pair o (r247E0 o a d l n U) V = omegaHaarCompletion_pair o U (r247E0 o a d l n V) ∧
    omegaHaarCompletion_pair o (r247Emid o a d l n U) V = omegaHaarCompletion_pair o U (r247Emid o a d l n V) ∧
    omegaHaarCompletion_pair o (r247E1 o a d l n U) V = omegaHaarCompletion_pair o U (r247E1 o a d l n V) ∧
    omegaHaarCompletion_pair o (r247E0 o a d l n U) (r247Emid o a d l n V) = 𝟘 ∧
    omegaHaarCompletion_pair o (r247E0 o a d l n U) (r247E1 o a d l n V) = 𝟘 ∧
    omegaHaarCompletion_pair o (r247Emid o a d l n U) (r247E1 o a d l n V) = 𝟘 := by
  intro a d l n
  have hp := r247C_path_poly o x ρ b
  have hn := r247C_path_normalizes x ρ b
  exact ⟨r247_E_zero_eigen o a d l n hp hn U,r247_E_middle_eigen o a d l n hp U,r247_E_one_eigen o a d l n hp U,
    r247_E_sum o a d l n U,r247_A_reconstruct o a d l n hn U,
    r247C_E0_idem o a d l n hp hn U,r247C_Emid_idem o a d l n hp hn U,r247C_E1_idem o a d l n hp hn U,
    r247C_E0_selfAdjoint o a d l n U V,r247C_Emid_selfAdjoint o a d l n U V,r247C_E1_selfAdjoint o a d l n U V,
    r247C_E0_Emid_orthogonal o a d l n hp hn U V,r247C_E0_E1_orthogonal o a d l n hp hn U V,
    r247C_Emid_E1_orthogonal o a d l n hp U V⟩

/-- Eigenraum-Äquivalenzen am Pfadanker. -/
theorem r247C_path_eigen_iff (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b : TreeN) (U : R174Vector o) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := r247PathIndex o (x :: ρ) b
    let l := r247CL (x :: ρ) b
    let n := r247CN (x :: ρ) b
    (omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟘 U ↔ r247E0 o a d l n U = U) ∧
    (omegaHaarAngle o a d U = omegaHaarCompletion_scale o l U ↔ r247Emid o a d l n U = U) ∧
    (omegaHaarAngle o a d U = omegaHaarCompletion_scale o 𝟙 U ↔ r247E1 o a d l n U = U) := by
  intro a d l n
  have hp := r247C_path_poly o x ρ b
  have hn := r247C_path_normalizes x ρ b
  exact ⟨r247C_eigen_zero_iff o a d l n hp hn U,r247C_eigen_middle_iff o a d l n hp hn U,
    r247C_eigen_one_iff o a d l n hp hn U⟩

-- L,m,K,e
private theorem r247C_cert_spec : polyCheck
    (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
    (((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero))+(-PE.one)))) = true := by
  decide +kernel

/-- Spektralform: `A X = λ_b E(X,η_π) η_π + E₁ X`. -/
theorem r247C_path_spectral (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b : TreeN) (X : R174Vector o) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) X =
      omegaHaarCompletion_add o
        (omegaHaarCompletion_scale o (TreeR.ofQ (r244Lambda b)*omegaHaarCompletion_pair o X (r246CEta o (x :: ρ)))
          (r246CEta o (x :: ρ)))
        (r247E1 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b) X) := by
  rw [← r247_A_reconstruct o _ _ _ _ (r247C_path_normalizes x ρ b) X,r247C_path_rank_one,omegaHaarCompletion_scale_mul]
  have hk := r247C_path_kappa x ρ
  have hs : r247CL (x :: ρ) b*(r247CK (x :: ρ)*omegaHaarCompletion_pair o X (r246CEta o (x :: ρ))) =
      TreeR.ofQ (r244Lambda b)*omegaHaarCompletion_pair o X (r246CEta o (x :: ρ)) := by
    change TreeR.ofQ (r246CLam (Word.depth (x :: ρ))*r244Lambda b)*(r247CK (x :: ρ)*omegaHaarCompletion_pair o X (r246CEta o (x :: ρ))) = _
    rw [TreeR.ofQ_mul]
    calc _ = TreeR.ofQ (r244Lambda b)*omegaHaarCompletion_pair o X (r246CEta o (x :: ρ)) +
          (TreeR.ofQ (r244Lambda b)*omegaHaarCompletion_pair o X (r246CEta o (x :: ρ)))*
            (r247CK (x :: ρ)*TreeR.ofQ (r246CLam (Word.depth (x :: ρ))) + -𝟙) :=
          polyCheck_sound (ρ := lookup [TreeR.ofQ (r246CLam (Word.depth (x :: ρ))),TreeR.ofQ (r244Lambda b),r247CK (x :: ρ),
            omegaHaarCompletion_pair o X (r246CEta o (x :: ρ))]) r247C_cert_spec
      _ = _ := by rw [hk,add_neg_cancel,mul_zero,add_zero]
  rw [hs]

/-! ## q-Unabhängigkeit bei festem Pfad -/

/-- `E_mid` hängt bei festem Pfad nicht von `b` ab. -/
theorem r247C_Emid_q_independent (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b b' : TreeN) (X : R174Vector o) :
    r247Emid o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b) X =
      r247Emid o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b') (r247CL (x :: ρ) b') (r247CN (x :: ρ) b') X := by
  rw [r247C_path_rank_one,r247C_path_rank_one]

theorem r247C_E1_block_q (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b b' : TreeN)
    (hn : r247CN π b*((𝟙 + -r247CL π b)*r247CL π b) = 𝟙)
    (hn' : r247CN π b'*((𝟙 + -r247CL π b')*r247CL π b') = 𝟙)
    (wb : R246BinaryWord) (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r247E1 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b) (r247CL π b) (r247CN π b) (r246CV o wb A) =
      r247E1 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o π b') (r247CL π b') (r247CN π b') (r246CV o wb A) := by
  rcases r246C_trichotomy o π wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
  · subst hu
    exact (r247C_E1_on_one o _ _ _ _ hn _ (r247C_block_below o π b u A hA).1).trans
      (r247C_E1_on_one o _ _ _ _ hn' _ (r247C_block_below o π b' u A hA).1).symm
  · subst hs
    exact (r247C_E1_on_feed o _ _ _ _ _ _ _ (r247C_block_ancestor o s c wb b A hA).1 (r246C_eta_eigen o b _)).trans
      (r247C_E1_on_feed o _ _ _ _ _ _ _ (r247C_block_ancestor o s c wb b' A hA).1 (r246C_eta_eigen o b' _)).symm
  · exact (r247C_E1_on_zero o _ _ _ _ _ (r247C_block_disjoint o π b wb A hA hd).1).trans
      (r247C_E1_on_zero o _ _ _ _ _ (r247C_block_disjoint o π b' wb A hA hd).1).symm

/-- `E₁` hängt bei festem Pfad nicht von `b` ab. -/
theorem r247C_E1_q_independent (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b b' : TreeN) (X : R174Vector o) :
    r247E1 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b) X =
      r247E1 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b') (r247CL (x :: ρ) b') (r247CN (x :: ρ) b') X := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply r245C_zero_of_block_orth o
  · rw [omegaHaarCompletion_reminimize_difference,r247C_E1_fixed,r247C_E1_fixed]
  · intro w A hA
    rw [omegaHaarCompletion_pair_difference_left,r247C_E1_selfAdjoint,r247C_E1_selfAdjoint o _ (r247PathIndex o (x :: ρ) b')]
    change omegaHaarCompletion_pair o X (r247E1 o _ (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b) (r246CV o w A)) +
      -omegaHaarCompletion_pair o X (r247E1 o _ (r247PathIndex o (x :: ρ) b') (r247CL (x :: ρ) b') (r247CN (x :: ρ) b') (r246CV o w A)) = 𝟘
    rw [r247C_E1_block_q o (x :: ρ) b b' (r247C_path_normalizes x ρ b) (r247C_path_normalizes x ρ b') w A hA,add_neg_cancel]

/-- `E₀` hängt bei festem Pfad nicht von `b` ab. -/
theorem r247C_E0_q_independent (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b b' : TreeN) (X : R174Vector o) :
    r247E0 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b) X =
      r247E0 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b') (r247CL (x :: ρ) b') (r247CN (x :: ρ) b') X := by
  rw [r247C_E0_form,r247C_E0_form o _ (r247PathIndex o (x :: ρ) b'),r247C_Emid_q_independent o x ρ b b',
    r247C_E1_q_independent o x ρ b b']

/-! ## Nichtnullheit der drei Projektoren -/

theorem r247C_eta_ne_zero (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) :
    r246CEta o (x :: ρ) ≠ omegaHaarCompletion_zero o := by
  intro h
  have e := r246C_eta_norm o (x :: ρ)
  rw [h,omegaHaarCompletion_pair_zero_left] at e
  exact LocalStar.ne_zero_of_pos (r247C_path_Lam_pos x ρ) (TreeR.ofQ_injective e.symm)

theorem r247C_U_ne_zero (o : OmegaNode TreeN.zero) (w : R246BinaryWord) :
    r246CU o w ≠ omegaHaarCompletion_zero o := by
  intro h
  have e := r246_ancestor_unit o (omegaSelectedWordNode TreeN.zero o w)
  change omegaHaarCompletion_pair o (r246CU o w) (r246CU o w) = 𝟙 at e
  rw [h,omegaHaarCompletion_pair_zero_left] at e
  exact TreeR.zero_ne_one e

theorem r247C_Emid_nonzero (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) (b : TreeN) :
    r247Emid o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b)
      (r246CEta o (x :: ρ)) ≠ omegaHaarCompletion_zero o := by
  rw [r247C_Emid_on_middle o _ _ _ _ (r247C_path_normalizes x ρ b) _ (r246C_eta_eigen o b (x :: ρ))]
  exact r247C_eta_ne_zero o x ρ

theorem r247C_E1_nonzero (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) (b : TreeN) :
    r247E1 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b)
      (r246CU o (x :: ρ)) ≠ omegaHaarCompletion_zero o := by
  have h1 := (r247C_block_below o (x :: ρ) b [] r246CWitAmp r246C_witAmp_balanced).1
  change omegaHaarAngle o _ _ (r246CV o (x :: ρ) r246CWitAmp) = omegaHaarCompletion_scale o 𝟙 (r246CV o (x :: ρ) r246CWitAmp) at h1
  rw [r246C_block_witness] at h1
  rw [r247C_E1_on_one o _ _ _ _ (r247C_path_normalizes x ρ b) _ h1]
  exact r247C_U_ne_zero o (x :: ρ)

/-- Geschwisterkegel sind disjunkt. -/
theorem r247C_sibling_disjoint (o : OmegaNode TreeN.zero) (x y : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (hxy : x ≠ y) :
    ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (x :: ρ)) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (y :: ρ)) v := by
  intro v hx hy
  rcases omegaSelectedCone_overlap_comparable TreeN.zero o (x :: ρ) (y :: ρ) v hx hy with ⟨t,ht⟩ | ⟨t,ht⟩
  · have h2 : appL [x] ρ = appL (appL t [y]) ρ := by rw [appL_assoc]; exact ht
    have h3 := WordAlg.appL_right_cancel h2
    cases t with
    | nil => injection h3 with h4; exact hxy h4
    | cons z t =>
      injection h3 with _ h5
      cases t with
      | nil => cases h5
      | cons _ _ => cases h5
  · have h2 : appL [y] ρ = appL (appL t [x]) ρ := by rw [appL_assoc]; exact ht
    have h3 := WordAlg.appL_right_cancel h2
    cases t with
    | nil => injection h3 with h4; exact hxy h4.symm
    | cons z t =>
      injection h3 with _ h5
      cases t with
      | nil => cases h5
      | cons _ _ => cases h5

/-- `E₀` ist nicht null: die Geschwistermode `U_{y::ρ}` liegt im Kern von `A`. -/
theorem r247C_E0_nonzero_sibling (o : OmegaNode TreeN.zero) (x y : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord)
    (b : TreeN) (hxy : x ≠ y) :
    r247E0 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b)
      (r246CU o (y :: ρ)) ≠ omegaHaarCompletion_zero o := by
  have h1 := (r247C_block_disjoint o (x :: ρ) b (y :: ρ) r246CWitAmp r246C_witAmp_balanced
    (r247C_sibling_disjoint o x y ρ hxy)).1
  rw [r246C_block_witness] at h1
  rw [r247C_E0_on_zero o _ _ _ _ _ h1]
  exact r247C_U_ne_zero o (y :: ρ)

theorem r247C_E0_nonzero (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) (b : TreeN) :
    ∃ V : R174Vector o,
      r247E0 o (omegaHaarWitnessBinaryIndex o) (r247PathIndex o (x :: ρ) b) (r247CL (x :: ρ) b) (r247CN (x :: ρ) b) V ≠
        omegaHaarCompletion_zero o := by
  cases Child.two_cases x with
  | inl h =>
    refine ⟨r246CU o (Child.second (TreeN.lt_succ_self TreeN.one) :: ρ),r247C_E0_nonzero_sibling o x _ ρ b ?_⟩
    rw [h]
    exact Child.first_ne_second _ _
  | inr h =>
    refine ⟨r246CU o (Child.first (TreeN.zero_lt_succ TreeN.one) :: ρ),r247C_E0_nonzero_sibling o x _ ρ b ?_⟩
    rw [h]
    exact fun e => Child.first_ne_second _ _ e.symm

end LocalStar.Rootless
