import Kinematics.CompatibilityImports
import Kinematics.Task20ShellCurve

/-!
# Task 20, §§5–6 : the induced covariant derivative of the unit future shell

The ambient carrier `𝒮` is a finite-dimensional real vector space, so it carries a
canonical derivative (`fderiv ℝ`) and no further geometric input is needed.  A vector
field along the shell is modelled here by an ambient map `Y : 𝒮 → 𝒮` which is tangent at
every shell point (`Task20.IsTangentField`); this is the smallest amount of structure
which lets the *ambient* derivative be taken and then projected.

Definition (§5):

`(∇_X Y)(x) := P_x (D Y(x) · X)`.

Proved here:

* `covD_add_field`, `covD_smul_field` — ℝ-linearity in the field;
* `covD_add_dir`, `covD_smul_dir` — pointwise linearity in the direction (hence
  `C^∞(𝓗)`-linearity, since the coefficient enters as the scalar `f x`);
* `covD_leibniz` — the Leibniz rule `∇_X (f Y) = (X f) Y + f ∇_X Y`;
* `covD_mem_tangent` — tangent-valuedness;
* `covD_metric_compat` (§6) — metric compatibility, obtained directly from the constancy
  of the ambient form `B`;
* `covD_torsion_free` (§6) — vanishing torsion, obtained from the intrinsic fact that a
  function vanishing on the shell has vanishing derivative in tangent directions
  (`fderiv_eq_zero_of_vanishing_on_shell`, proved with the explicit shell curve of
  `Task20ShellCurve`, i.e. with no extra manifold machinery).

Consequently the induced connection is a torsion-free metric connection for
`g = -B|_{T𝓗}`; status `LEVI_CIVITA_DERIVED` in the sense recorded in
`Task20.shell_induced_connection_is_levi_civita`.
-/

noncomputable section

namespace Task20

open Task9 Task10 Task11

/-! ## `B` as a continuous bilinear form and its product rule -/

/-- `B` as a linear map into the dual, the second slot already being continuous. -/
def BSlm₂ : Spin →ₗ[ℝ] (Spin →L[ℝ] ℝ) where
  toFun x := BSclm x
  map_add' x y := ContinuousLinearMap.ext fun z => by
    simp only [BSclm_apply, add_apply, BS_add_left]
  map_smul' r x := ContinuousLinearMap.ext fun z => by
    simp only [BSclm_apply, smul_apply, BS_smul_left, RingHom.id_apply,
      smul_eq_mul]

/-- `B` as a continuous bilinear form on the finite-dimensional carrier. -/
def BSclm₂ : Spin →L[ℝ] (Spin →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap BSlm₂

@[simp] theorem BSclm₂_apply (x y : Spin) : BSclm₂ x y = BS x y := rfl

/-- **Product rule for the constant form `B`.** -/
theorem hasFDerivAt_BSpair {Y Z : Spin → Spin} {Y' Z' : Spin →L[ℝ] Spin} {x : Spin}
    (hY : HasFDerivAt Y Y' x) (hZ : HasFDerivAt Z Z' x) :
    HasFDerivAt (fun y => BS (Y y) (Z y))
      ((BSclm₂ (Y x)).comp Z' + (BSclm₂.comp Y').flip (Z x)) x := by
  have h : HasFDerivAt (fun y => BSclm₂ (Y y)) (BSclm₂.comp Y') x :=
    (BSclm₂.hasFDerivAt).comp x hY
  exact h.clm_apply hZ

/-- The directional form of the product rule. -/
theorem fderiv_BSpair_apply {Y Z : Spin → Spin} {x : Spin}
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) (X : Spin) :
    fderiv ℝ (fun y => BS (Y y) (Z y)) x X
      = BS (fderiv ℝ Y x X) (Z x) + BS (Y x) (fderiv ℝ Z x X) := by
  have h := hasFDerivAt_BSpair hY.hasFDerivAt hZ.hasFDerivAt
  rw [h.fderiv]
  simp [ContinuousLinearMap.flip_apply, add_comm]

/-! ## §5 : the induced covariant derivative -/

/-- **§5 (definition).**  The induced covariant derivative: ambient differentiation
followed by the canonical tangential projection. -/
def covD (Y : Spin → Spin) (x X : Spin) : Spin := Pr x (fderiv ℝ Y x X)

/-- A vector field along the shell: an ambient map which is tangent at each shell point. -/
def IsTangentField (Y : Spin → Spin) : Prop := ∀ y ∈ Shell, Y y ∈ TangentAt y

/-- **§5 (tangent-valuedness).** -/
theorem covD_mem_tangent {x : Spin} (hx : x ∈ Shell) (Y : Spin → Spin) (X : Spin) :
    covD Y x X ∈ TangentAt x := Pr_mem_tangent hx _

/-- **§5 (ℝ-linearity in the field, additivity).** -/
theorem covD_add_field {Y Z : Spin → Spin} {x : Spin} (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (X : Spin) :
    covD (fun y => Y y + Z y) x X = covD Y x X + covD Z x X := by
  have h : HasFDerivAt (fun y => Y y + Z y) (fderiv ℝ Y x + fderiv ℝ Z x) x :=
    hY.hasFDerivAt.add hZ.hasFDerivAt
  rw [covD, covD, covD, h.fderiv, add_apply, Pr_add]

/-- **§5 (ℝ-linearity in the field, scalars).** -/
theorem covD_smul_field {Y : Spin → Spin} {x : Spin} (hY : DifferentiableAt ℝ Y x) (r : ℝ)
    (X : Spin) :
    covD (fun y => r • Y y) x X = r • covD Y x X := by
  have h : HasFDerivAt (fun y => r • Y y) (r • fderiv ℝ Y x) x :=
    hY.hasFDerivAt.const_smul r
  rw [covD, covD, h.fderiv, smul_apply, Pr_smul]

/-- **§5 (additivity in the direction).** -/
theorem covD_add_dir (Y : Spin → Spin) (x X₁ X₂ : Spin) :
    covD Y x (X₁ + X₂) = covD Y x X₁ + covD Y x X₂ := by
  rw [covD, covD, covD, map_add, Pr_add]

/-- **§5 (homogeneity in the direction; this is the `C^∞`-linearity of a connection, the
coefficient entering as the value `f x` of a function). -/
theorem covD_smul_dir (Y : Spin → Spin) (x : Spin) (r : ℝ) (X : Spin) :
    covD Y x (r • X) = r • covD Y x X := by
  rw [covD, covD, map_smul, Pr_smul]

/-- **§5 (Leibniz rule).**  `∇_X (f Y) = (X f) · Y + f · ∇_X Y` at a shell point, for a
field `Y` tangent at `x`. -/
theorem covD_leibniz {f : Spin → ℝ} {Y : Spin → Spin} {x : Spin}
    (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) (hYt : Y x ∈ TangentAt x)
    (X : Spin) :
    covD (fun y => f y • Y y) x X = (fderiv ℝ f x X) • Y x + f x • covD Y x X := by
  have h : HasFDerivAt (fun y => f y • Y y)
      (f x • fderiv ℝ Y x + (fderiv ℝ f x).smulRight (Y x)) x :=
    hf.hasFDerivAt.smul hY.hasFDerivAt
  rw [covD, covD, h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pr_add, Pr_smul]
  rw [Pr_of_mem_tangent hYt]
  abel

/-! ## §6 : metric compatibility -/

/-- **§6 (metric compatibility).**  `X[g(Y,Z)] = g(∇_X Y, Z) + g(Y, ∇_X Z)` at a shell
point, for fields tangent there.  It follows *only* from the constancy of the ambient
bilinear form `B` and from the fact that the projection is `B`-orthogonal. -/
theorem covD_metric_compat {Y Z : Spin → Spin} {x : Spin}
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (hYt : Y x ∈ TangentAt x) (hZt : Z x ∈ TangentAt x) (X : Spin) :
    fderiv ℝ (fun y => gMetric (Y y) (Z y)) x X
      = gMetric (covD Y x X) (Z x) + gMetric (Y x) (covD Z x X) := by
  have hB := hasFDerivAt_BSpair hY.hasFDerivAt hZ.hasFDerivAt
  have hg : HasFDerivAt (fun y => gMetric (Y y) (Z y))
      (-((BSclm₂ (Y x)).comp (fderiv ℝ Z x)
        + (BSclm₂.comp (fderiv ℝ Y x)).flip (Z x))) x := hB.neg
  rw [hg.fderiv]
  simp only [neg_apply, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply,
    BSclm₂_apply]
  have h1 : gMetric (covD Y x X) (Z x) = -BS (fderiv ℝ Y x X) (Z x) := by
    rw [gMetric, covD, BS_Pr_left hZt]
  have h2 : gMetric (Y x) (covD Z x X) = -BS (Y x) (fderiv ℝ Z x X) := by
    rw [gMetric, BS_symm, covD, BS_Pr_left hYt, BS_symm]
  rw [h1, h2]
  ring

/-! ## §6 : torsion -/

/-- **Intrinsic vanishing lemma.**  A function vanishing on the shell has vanishing
derivative in every tangent direction.  The proof uses the explicit shell curve of
`Task20ShellCurve` as the required tangent test curve; no chart is used. -/
theorem fderiv_eq_zero_of_vanishing_on_shell {f : Spin → ℝ} {x : Spin} (hx : x ∈ Shell)
    (hf : ∀ y ∈ Shell, f y = 0) (hdiff : DifferentiableAt ℝ f x) {v : Spin}
    (hv : v ∈ TangentAt x) : fderiv ℝ f x v = 0 := by
  have hcurve : HasDerivAt (shellGeo x v) v 0 := by
    have := hasDerivAt_shellGeo hx hv 0
    rwa [shellGeoVel_zero] at this
  have hfx : HasFDerivAt f (fderiv ℝ f x) (shellGeo x v 0) := by
    rw [shellGeo_zero]
    exact hdiff.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ shellGeo x v) (fderiv ℝ f x v) 0 :=
    hfx.comp_hasDerivAt 0 hcurve
  have hzero : HasDerivAt (f ∘ shellGeo x v) 0 0 := by
    have hconst : (f ∘ shellGeo x v) = fun _ : ℝ => (0 : ℝ) := by
      funext t
      exact hf _ (shellGeo_mem_shell hx hv t)
    rw [hconst]
    exact hasDerivAt_const 0 0
  exact hcomp.unique hzero

/-- The normal component of the ambient derivative of a tangent field:
`B(x, DY(x)·w) = -B(w, Y x)` for tangent `w`.  This is the intrinsic second fundamental
form identity, derived by differentiating the constraint `B(y,Y y) = 0` along the shell. -/
theorem BS_normal_of_tangentField {Y : Spin → Spin} {x : Spin} (hx : x ∈ Shell)
    (hY : Differentiable ℝ Y) (hYt : IsTangentField Y) {w : Spin} (hw : w ∈ TangentAt x) :
    BS x (fderiv ℝ Y x w) = -BS w (Y x) := by
  have hid : DifferentiableAt ℝ (fun z : Spin => z) x := differentiableAt_id
  have hpair : ∀ y ∈ Shell, (fun z : Spin => BS z (Y z)) y = 0 := fun y hy => hYt y hy
  have hdiff : DifferentiableAt ℝ (fun z : Spin => BS z (Y z)) x :=
    (hasFDerivAt_BSpair hid.hasFDerivAt (hY x).hasFDerivAt).differentiableAt
  have hzero := fderiv_eq_zero_of_vanishing_on_shell hx hpair hdiff hw
  rw [fderiv_BSpair_apply (Y := fun z : Spin => z) (Z := Y) hid (hY x) w] at hzero
  simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq] at hzero
  linarith

/-- The ambient Lie bracket of two ambient vector fields. -/
def ambBracket (X Y : Spin → Spin) (x : Spin) : Spin :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

/-- The torsion of the induced connection. -/
def torsion (X Y : Spin → Spin) (x : Spin) : Spin :=
  covD Y x (X x) - covD X x (Y x) - ambBracket X Y x

/-- **§6 (torsion-freeness).**  The induced connection is torsion free on the shell. -/
theorem covD_torsion_free {X Y : Spin → Spin} {x : Spin} (hx : x ∈ Shell)
    (hX : Differentiable ℝ X) (hY : Differentiable ℝ Y)
    (hXt : IsTangentField X) (hYt : IsTangentField Y) :
    torsion X Y x = 0 := by
  have hXx : X x ∈ TangentAt x := hXt x hx
  have hYx : Y x ∈ TangentAt x := hYt x hx
  have h1 : BS x (fderiv ℝ Y x (X x)) = -BS (X x) (Y x) :=
    BS_normal_of_tangentField hx hY hYt hXx
  have h2 : BS x (fderiv ℝ X x (Y x)) = -BS (Y x) (X x) :=
    BS_normal_of_tangentField hx hX hXt hYx
  have hcoef : BS x (fderiv ℝ Y x (X x)) - BS x (fderiv ℝ X x (Y x)) = 0 := by
    rw [h1, h2, BS_symm (X x) (Y x)]
    ring
  rw [torsion, covD, covD, ambBracket, Pr, Pr]
  rw [show (fderiv ℝ Y x (X x) - BS x (fderiv ℝ Y x (X x)) • x)
      - (fderiv ℝ X x (Y x) - BS x (fderiv ℝ X x (Y x)) • x)
      - (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x))
      = -((BS x (fderiv ℝ Y x (X x)) - BS x (fderiv ℝ X x (Y x))) • x) from by
    rw [sub_smul]; abel]
  rw [hcoef, zero_smul, neg_zero]

/-- **§6 (status `LEVI_CIVITA_DERIVED`).**  The induced connection is a torsion-free
metric connection for the induced metric `g = -B|_{T𝓗}`; by the uniqueness clause of the
fundamental lemma of Riemannian geometry this characterises it as the Levi-Civita
connection of `(𝓗,g)`.  Only the two defining properties are asserted here. -/
theorem shell_induced_connection_is_levi_civita :
    (∀ {Y Z : Spin → Spin} {x : Spin}, DifferentiableAt ℝ Y x → DifferentiableAt ℝ Z x →
        Y x ∈ TangentAt x → Z x ∈ TangentAt x → ∀ X : Spin,
        fderiv ℝ (fun y => gMetric (Y y) (Z y)) x X
          = gMetric (covD Y x X) (Z x) + gMetric (Y x) (covD Z x X)) ∧
    (∀ {X Y : Spin → Spin} {x : Spin}, x ∈ Shell → Differentiable ℝ X → Differentiable ℝ Y →
        IsTangentField X → IsTangentField Y → torsion X Y x = 0) :=
  ⟨fun hY hZ hYt hZt X => covD_metric_compat hY hZ hYt hZt X,
    fun hx hX hY hXt hYt => covD_torsion_free hx hX hY hXt hYt⟩

/-! ## The covariant derivative along a curve -/

/-- **§5 (along a curve).**  The covariant derivative of a vector field `W` along a curve
`c` in the shell: ambient differentiation in `t`, followed by the projection at `c t`. -/
def covDAlong (c W : ℝ → Spin) (t : ℝ) : Spin := Pr (c t) (deriv W t)

/-- Consistency: for `W = Y ∘ c` the two covariant derivatives agree. -/
theorem covDAlong_comp {c : ℝ → Spin} {c' : Spin} {Y : Spin → Spin} {t : ℝ}
    (hc : HasDerivAt c c' t) (hY : DifferentiableAt ℝ Y (c t)) :
    covDAlong c (fun s => Y (c s)) t = covD Y (c t) c' := by
  have h : HasDerivAt (fun s => Y (c s)) (fderiv ℝ Y (c t) c') t :=
    hY.hasFDerivAt.comp_hasDerivAt t hc
  rw [covDAlong, h.deriv, covD]

end Task20
