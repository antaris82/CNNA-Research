import Kinematics.CompatibilityImports

/-!
# Split-complex (paracomplex) algebra and `1+1` Lorentz kinematics

This file formalises, over `ℝ`, the structure described in the task:

* the split-complex algebra `A = ℝ[ε]/(ε² - 1)`, realised as the `ℝ`-module `ℝ × ℝ`
  with basis `1, ε` and multiplication induced by `ε² = 1` (`Split` below);
* the two complementary idempotents `e₊ = (1+ε)/2`, `e₋ = (1-ε)/2`;
* the null coordinates `u, v` and the split norm `X * conj X = u v`;
* the one-parameter boost family `Bη : u ↦ e^η u, v ↦ e^{-η} v`;
* the Minkowski invariant and the standard `1+1` Lorentz transformation;
* two reciprocal dual coefficients `kp, km` giving boost-invariant phase pairings.

Everything here is a statement about the algebra `A` and about real numbers.  No physical
interpretation is asserted anywhere.
-/

noncomputable section

open Real

/-- The split-complex numbers `ℝ[ε]/(ε² - 1)`, written `a + b ε` with `re = a`, `im = b`. -/
@[ext]
structure Split where
  re : ℝ
  im : ℝ

namespace Split

instance : Zero Split := ⟨⟨0, 0⟩⟩
instance : One Split := ⟨⟨1, 0⟩⟩
instance : Add Split := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg Split := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub Split := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
/-- Multiplication induced by `ε² = 1`. -/
instance : Mul Split := ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : SMul ℝ Split := ⟨fun r x => ⟨r * x.re, r * x.im⟩⟩

@[simp] lemma zero_re : (0 : Split).re = 0 := rfl
@[simp] lemma zero_im : (0 : Split).im = 0 := rfl
@[simp] lemma one_re : (1 : Split).re = 1 := rfl
@[simp] lemma one_im : (1 : Split).im = 0 := rfl
@[simp] lemma add_re (x y : Split) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Split) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Split) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Split) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : Split) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Split) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : Split) : (x * y).re = x.re * y.re + x.im * y.im := rfl
@[simp] lemma mul_im (x y : Split) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma smul_re (r : ℝ) (x : Split) : (r • x).re = r * x.re := rfl
@[simp] lemma smul_im (r : ℝ) (x : Split) : (r • x).im = r * x.im := rfl

instance : CommRing Split where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intros; ext <;> simp <;> ring
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp <;> ring
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp
  mul_assoc := by intros; ext <;> simp <;> ring
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  neg_add_cancel := by intros; ext <;> simp
  mul_comm := by intros; ext <;> simp <;> ring
  sub_eq_add_neg := by intros; ext <;> simp <;> ring

instance : Module ℝ Split where
  one_smul := by intros; ext <;> simp
  mul_smul := by intros; ext <;> simp <;> ring
  smul_zero := by intros; ext <;> simp
  zero_smul := by intros; ext <;> simp
  smul_add := by intros; ext <;> simp <;> ring
  add_smul := by intros; ext <;> simp <;> ring

/-- The generator `ε`, with `ε² = 1`. -/
def eps : Split := ⟨0, 1⟩

@[simp] lemma eps_re : eps.re = 0 := rfl
@[simp] lemma eps_im : eps.im = 1 := rfl

/-- Every element is `a + b ε`. -/
lemma mk_eq (a b : ℝ) : (⟨a, b⟩ : Split) = a • (1 : Split) + b • eps := by
  ext <;> simp

theorem eps_sq : eps * eps = 1 := by ext <;> simp

/-- The idempotent `e₊ = (1 + ε)/2`. -/
def ePlus : Split := (2 : ℝ)⁻¹ • (1 + eps)

/-- The idempotent `e₋ = (1 - ε)/2`. -/
def eMinus : Split := (2 : ℝ)⁻¹ • (1 - eps)

@[simp] lemma ePlus_re : ePlus.re = 1 / 2 := by simp [ePlus]
@[simp] lemma ePlus_im : ePlus.im = 1 / 2 := by simp [ePlus]
@[simp] lemma eMinus_re : eMinus.re = 1 / 2 := by simp [eMinus]
@[simp] lemma eMinus_im : eMinus.im = -(1 / 2) := by simp [eMinus]

/-- Null coordinate `u` of `X`: the `e₊`-component. -/
def uCoord (X : Split) : ℝ := X.re + X.im

/-- Null coordinate `v` of `X`: the `e₋`-component. -/
def vCoord (X : Split) : ℝ := X.re - X.im

/-- Two elements agreeing in both null coordinates are equal. -/
lemma ext_of_coords {X Y : Split} (hu : uCoord X = uCoord Y) (hv : vCoord X = vCoord Y) :
    X = Y := by
  simp only [uCoord, vCoord] at hu hv
  ext <;> linarith

/-- Split-complex conjugation `a + b ε ↦ a - b ε`. -/
def conj (X : Split) : Split := ⟨X.re, -X.im⟩

@[simp] lemma conj_re (X : Split) : (conj X).re = X.re := rfl
@[simp] lemma conj_im (X : Split) : (conj X).im = -X.im := rfl

end Split

/-! ## 1. Idempotent decomposition -/

namespace Split

theorem ePlus_sq : ePlus * ePlus = ePlus := by ext <;> simp <;> ring

theorem eMinus_sq : eMinus * eMinus = eMinus := by ext <;> simp <;> ring

theorem ePlus_mul_eMinus : ePlus * eMinus = 0 := by ext <;> simp

theorem ePlus_add_eMinus : ePlus + eMinus = 1 := by ext <;> simp; ring

theorem ePlus_ne_zero : ePlus ≠ 0 := by
  intro h
  have : ePlus.re = (0 : Split).re := by rw [h]
  simp at this

theorem eMinus_ne_zero : eMinus ≠ 0 := by
  intro h
  have : eMinus.re = (0 : Split).re := by rw [h]
  simp at this

/-- The coordinates of a combination `u • e₊ + v • e₋`. -/
@[simp] lemma uCoord_smul_ePlus_add_smul_eMinus (u v : ℝ) :
    uCoord (u • ePlus + v • eMinus) = u := by
  simp [uCoord]; ring

@[simp] lemma vCoord_smul_ePlus_add_smul_eMinus (u v : ℝ) :
    vCoord (u • ePlus + v • eMinus) = v := by
  simp [vCoord]; ring

/-- Every element of the algebra is its own `e₊`/`e₋` decomposition. -/
theorem eq_uCoord_smul_ePlus_add_vCoord_smul_eMinus (X : Split) :
    X = uCoord X • ePlus + vCoord X • eMinus := by
  ext <;> simp [uCoord, vCoord] <;> ring

/-- **Existence and uniqueness of the idempotent decomposition.**
Every element `a + b ε` of the algebra can be written as `u e₊ + v e₋` for a unique pair
`(u, v)` of reals, namely `u = a + b`, `v = a - b`. -/
theorem existsUnique_idempotent_decomposition (a b : ℝ) :
    ∃! p : ℝ × ℝ, a • (1 : Split) + b • eps = p.1 • ePlus + p.2 • eMinus := by
  refine ⟨(a + b, a - b), ?_, ?_⟩
  · ext <;> simp <;> ring
  · rintro ⟨u, v⟩ h
    have hu : uCoord (a • (1 : Split) + b • eps) = u := by rw [h]; simp
    have hv : vCoord (a • (1 : Split) + b • eps) = v := by rw [h]; simp
    simp [uCoord, vCoord] at hu hv
    exact Prod.ext (by simpa using hu.symm) (by simpa using hv.symm)

/-! ## 2. Split norm / Minkowski quadratic form -/

/-- The split norm of `X = u e₊ + v e₋` is `u v` (as a real multiple of `1`). -/
theorem mul_conj_eq (u v : ℝ) :
    (u • ePlus + v • eMinus) * conj (u • ePlus + v • eMinus) = (u * v) • (1 : Split) := by
  ext <;> simp [conj] <;> ring

/-- Equivalently, in terms of the coordinates of an arbitrary element. -/
theorem mul_conj_eq' (X : Split) : X * conj X = (uCoord X * vCoord X) • (1 : Split) := by
  ext <;> simp [conj, uCoord, vCoord] <;> ring

/-- With the null coordinates `u = c t + x`, `v = c t - x`, the split norm is the
`1+1`-dimensional Minkowski quadratic form `c²t² - x²`. -/
theorem null_coords_product (c t x : ℝ) :
    (c * t + x) * (c * t - x) = (c * t) ^ 2 - x ^ 2 := by ring

/-- Combination of the two previous statements: the split norm of the element with null
coordinates `u = ct + x`, `v = ct - x` is `(c t)² - x²` times `1`. -/
theorem mul_conj_minkowski (c t x : ℝ) :
    ((c * t + x) • ePlus + (c * t - x) • eMinus) *
        conj ((c * t + x) • ePlus + (c * t - x) • eMinus)
      = ((c * t) ^ 2 - x ^ 2) • (1 : Split) := by
  rw [mul_conj_eq, null_coords_product]

/-! ## 3. Reciprocal-sector boost -/

/-- The boost `B η`, acting on null coordinates by `u ↦ e^η u`, `v ↦ e^{-η} v`. -/
def boost (η : ℝ) (X : Split) : Split :=
  (exp η * uCoord X) • ePlus + (exp (-η) * vCoord X) • eMinus

@[simp] theorem uCoord_boost (η : ℝ) (X : Split) :
    uCoord (boost η X) = exp η * uCoord X := by simp [boost]

@[simp] theorem vCoord_boost (η : ℝ) (X : Split) :
    vCoord (boost η X) = exp (-η) * vCoord X := by simp [boost]

/-- The boost acts on the sectors reciprocally: `u' = e^η u`, `v' = e^{-η} v`. -/
theorem boost_sectors (η u v : ℝ) :
    boost η (u • ePlus + v • eMinus) = (exp η * u) • ePlus + (exp (-η) * v) • eMinus := by
  simp [boost]

theorem boost_zero : boost 0 = id := by
  funext X
  simp [boost]
  exact (eq_uCoord_smul_ePlus_add_vCoord_smul_eMinus X).symm

theorem boost_boost (η₁ η₂ : ℝ) (X : Split) : boost η₁ (boost η₂ X) = boost (η₁ + η₂) X := by
  refine ext_of_coords ?_ ?_ <;>
    simp [uCoord_boost, vCoord_boost, Real.exp_add, mul_assoc]; ring

theorem boost_comp (η₁ η₂ : ℝ) : boost η₁ ∘ boost η₂ = boost (η₁ + η₂) :=
  funext fun X => boost_boost η₁ η₂ X

/-- The boost family is a one-parameter group of bijections; `B η` is inverted by `B (-η)`. -/
def boostEquiv (η : ℝ) : Split ≃ Split where
  toFun := boost η
  invFun := boost (-η)
  left_inv X := by rw [boost_boost]; simp [boost_zero]
  right_inv X := by rw [boost_boost]; simp [boost_zero]

@[simp] lemma boostEquiv_apply (η : ℝ) (X : Split) : boostEquiv η X = boost η X := rfl

theorem boostEquiv_zero : boostEquiv 0 = Equiv.refl Split :=
  Equiv.ext fun X => by
    show boost 0 X = X
    rw [boost_zero]; rfl

theorem boostEquiv_trans (η₁ η₂ : ℝ) :
    (boostEquiv η₁).trans (boostEquiv η₂) = boostEquiv (η₁ + η₂) :=
  Equiv.ext fun X => by
    show boost η₂ (boost η₁ X) = boost (η₁ + η₂) X
    rw [boost_boost, add_comm]

theorem boostEquiv_symm (η : ℝ) : (boostEquiv η).symm = boostEquiv (-η) :=
  Equiv.ext fun _ => rfl

theorem boost_bijective (η : ℝ) : Function.Bijective (boost η) := (boostEquiv η).bijective

/-! ## 4. Lorentz invariant and the standard `1+1` Lorentz transformation -/

/-- The product of the null coordinates is boost invariant. -/
theorem uCoord_vCoord_boost_invariant (η : ℝ) (X : Split) :
    uCoord (boost η X) * vCoord (boost η X) = uCoord X * vCoord X := by
  rw [uCoord_boost, vCoord_boost]
  have h : exp η * exp (-η) = 1 := by
    rw [← Real.exp_add]; simp
  calc exp η * uCoord X * (exp (-η) * vCoord X)
      = (exp η * exp (-η)) * (uCoord X * vCoord X) := by ring
    _ = uCoord X * vCoord X := by rw [h, one_mul]

/-- The split norm is boost invariant. -/
theorem norm_boost_invariant (η : ℝ) (X : Split) :
    boost η X * conj (boost η X) = X * conj X := by
  rw [mul_conj_eq', mul_conj_eq', uCoord_vCoord_boost_invariant]

/-- Boosted time coordinate: `c t' = (u' + v')/2 = cosh η · c t + sinh η · x`. -/
theorem boost_ct (η ct x : ℝ) :
    (exp η * (ct + x) + exp (-η) * (ct - x)) / 2 = cosh η * ct + sinh η * x := by
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- Boosted space coordinate: `x' = (u' - v')/2 = sinh η · c t + cosh η · x`. -/
theorem boost_x (η ct x : ℝ) :
    (exp η * (ct + x) - exp (-η) * (ct - x)) / 2 = sinh η * ct + cosh η * x := by
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- **Sign convention.** Running the same boost with the opposite sign of the rapidity,
i.e. `u ↦ e^{-η} u`, `v ↦ e^{η} v` (equivalently: swapping the roles of `e₊` and `e₋`, or
replacing `x` by `-x`), produces the boost with the opposite off-diagonal signs. -/
theorem boost_ct_opposite_sign (η ct x : ℝ) :
    (exp (-η) * (ct + x) + exp η * (ct - x)) / 2 = cosh η * ct - sinh η * x := by
  rw [Real.cosh_eq, Real.sinh_eq]; ring

theorem boost_x_opposite_sign (η ct x : ℝ) :
    (exp (-η) * (ct + x) - exp η * (ct - x)) / 2 = -(sinh η * ct) + cosh η * x := by
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- The Minkowski quadratic form in the `(ct, x)` variables is invariant under the boost. -/
theorem minkowski_invariant (η ct x : ℝ) :
    (cosh η * ct + sinh η * x) ^ 2 - (sinh η * ct + cosh η * x) ^ 2 = ct ^ 2 - x ^ 2 := by
  have h : cosh η ^ 2 - sinh η ^ 2 = 1 := by
    have := Real.cosh_sq_sub_sinh_sq η
    linarith [this]
  nlinarith [h]

/-- The same invariance written with an explicit speed constant `c > 0`: with
`t' = (cosh η · c t + sinh η · x)/c` and `x' = sinh η · c t + cosh η · x` one has
`c² t'² - x'² = c² t² - x²`. -/
theorem minkowski_invariant_c (c t x η : ℝ) (hc : 0 < c) :
    c ^ 2 * ((cosh η * (c * t) + sinh η * x) / c) ^ 2
        - (sinh η * (c * t) + cosh η * x) ^ 2
      = c ^ 2 * t ^ 2 - x ^ 2 := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have h1 : c ^ 2 * ((cosh η * (c * t) + sinh η * x) / c) ^ 2
      = (cosh η * (c * t) + sinh η * x) ^ 2 := by
    field_simp
  rw [h1, show c ^ 2 * t ^ 2 = (c * t) ^ 2 by ring, minkowski_invariant]

/-! ### Rapidity and relative velocity -/

/-- `γ = cosh η = 1/√(1 - β²)` for `β = tanh η`. -/
theorem gamma_eq_cosh (η : ℝ) : cosh η = 1 / Real.sqrt (1 - tanh η ^ 2) := by
  have hc : 0 < cosh η := Real.cosh_pos η
  have hid : 1 - tanh η ^ 2 = (1 / cosh η) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_pow]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq η]
  rw [hid, Real.sqrt_sq (by positivity)]
  field_simp

/-- The image of the worldline `x = 0` under the boost has slope `x'/(c t') = tanh η`;
this is the identification `β = v/c = tanh η` of rapidity with ordinary relative velocity
(in the sign convention of `boost_ct` / `boost_x`). -/
theorem velocity_eq_tanh (η ct : ℝ) (h : ct ≠ 0) :
    (sinh η * ct + cosh η * 0) / (cosh η * ct + sinh η * 0) = tanh η := by
  have hc : cosh η ≠ 0 := ne_of_gt (Real.cosh_pos η)
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- With `β = tanh η` and `γ = cosh η` we get the usual relation `γ = (1 - β²)^{-1/2}`,
and `|β| < 1`. -/
theorem tanh_lt_one (η : ℝ) : |tanh η| < 1 := by
  rw [abs_lt]
  exact ⟨Real.neg_one_lt_tanh η, Real.tanh_lt_one η⟩

/-! ## 5. Two invariant phase pairings -/

/-- The `e₊`-sector phase `Φ₊ = kp u` is boost invariant when `kp ↦ e^{-η} kp`. -/
theorem phase_plus_invariant (η kp : ℝ) (X : Split) :
    (exp (-η) * kp) * uCoord (boost η X) = kp * uCoord X := by
  rw [uCoord_boost]
  have h : exp (-η) * exp η = 1 := by rw [← Real.exp_add]; simp
  calc exp (-η) * kp * (exp η * uCoord X)
      = (exp (-η) * exp η) * (kp * uCoord X) := by ring
    _ = kp * uCoord X := by rw [h, one_mul]

/-- The `e₋`-sector phase `Φ₋ = km v` is boost invariant when `km ↦ e^{η} km`. -/
theorem phase_minus_invariant (η km : ℝ) (X : Split) :
    (exp η * km) * vCoord (boost η X) = km * vCoord X := by
  rw [vCoord_boost]
  have h : exp η * exp (-η) = 1 := by rw [← Real.exp_add]; simp
  calc exp η * km * (exp (-η) * vCoord X)
      = (exp η * exp (-η)) * (km * vCoord X) := by ring
    _ = km * vCoord X := by rw [h, one_mul]

/-- Secondary notation only: the complex exponentials `ψ± = exp (i Φ±)` are invariant,
as an immediate consequence of the invariance of the real phases. -/
theorem psi_plus_invariant (η kp : ℝ) (X : Split) :
    Complex.exp (Complex.I * ((exp (-η) * kp) * uCoord (boost η X) : ℝ))
      = Complex.exp (Complex.I * ((kp * uCoord X : ℝ))) := by
  rw [phase_plus_invariant]

theorem psi_minus_invariant (η km : ℝ) (X : Split) :
    Complex.exp (Complex.I * ((exp η * km) * vCoord (boost η X) : ℝ))
      = Complex.exp (Complex.I * ((km * vCoord X : ℝ))) := by
  rw [phase_minus_invariant]

/-! ## Final theorem -/

/-- **Existence witness.**
There is a commutative `ℝ`-algebra containing two nonzero complementary idempotents
`e₊, e₋` (`e₊² = e₊`, `e₋² = e₋`, `e₊e₋ = 0`, `e₊ + e₋ = 1`), together with coordinate
functionals `u, v` giving a unique decomposition `X = u(X) e₊ + v(X) e₋`, whose product
`u(X) v(X)` is the split norm `X · conj X` and equals the `1+1` Minkowski form
`(ct)² - x²` under `u = ct + x`, `v = ct - x`; and a one-parameter group `B` of bijections
acting reciprocally on the two sectors (`u ↦ e^η u`, `v ↦ e^{-η} v`), preserving `u v`,
and for which the two reciprocally transforming dual coefficients `kp ↦ e^{-η} kp`,
`km ↦ e^{η} km` yield two independently invariant scalar phase pairings. -/
theorem exists_reciprocal_sectors_with_invariant_phases :
    ∃ (ep em : Split) (u v : Split → ℝ) (B : ℝ → Split ≃ Split),
      -- 1. idempotent decomposition
      (ep * ep = ep ∧ em * em = em ∧ ep * em = 0 ∧ ep + em = 1 ∧ ep ≠ 0 ∧ em ≠ 0) ∧
      (∀ a b : ℝ, ∃! p : ℝ × ℝ,
        a • (1 : Split) + b • eps = p.1 • ep + p.2 • em) ∧
      (∀ X : Split, X = u X • ep + v X • em) ∧
      -- 2. split norm is the Minkowski form
      (∀ X : Split, X * conj X = (u X * v X) • (1 : Split)) ∧
      (∀ c t x : ℝ, u ((c * t + x) • ep + (c * t - x) • em) *
        v ((c * t + x) • ep + (c * t - x) • em) = (c * t) ^ 2 - x ^ 2) ∧
      -- 3. reciprocal-sector one-parameter boost group
      (B 0 = Equiv.refl Split) ∧
      (∀ η₁ η₂ : ℝ, (B η₁).trans (B η₂) = B (η₁ + η₂)) ∧
      (∀ η : ℝ, (B η).symm = B (-η)) ∧
      (∀ (η : ℝ) (X : Split), u (B η X) = exp η * u X ∧ v (B η X) = exp (-η) * v X) ∧
      -- 4. Lorentz invariant
      (∀ (η : ℝ) (X : Split), u (B η X) * v (B η X) = u X * v X) ∧
      (∀ η ct x : ℝ,
        (exp η * (ct + x) + exp (-η) * (ct - x)) / 2 = cosh η * ct + sinh η * x ∧
        (exp η * (ct + x) - exp (-η) * (ct - x)) / 2 = sinh η * ct + cosh η * x) ∧
      -- 5. two independently invariant phase pairings
      (∀ (η kp km : ℝ) (X : Split),
        (exp (-η) * kp) * u (B η X) = kp * u X ∧
        (exp η * km) * v (B η X) = km * v X) := by
  refine ⟨ePlus, eMinus, uCoord, vCoord, boostEquiv, ⟨ePlus_sq, eMinus_sq, ePlus_mul_eMinus,
    ePlus_add_eMinus, ePlus_ne_zero, eMinus_ne_zero⟩,
    existsUnique_idempotent_decomposition,
    eq_uCoord_smul_ePlus_add_vCoord_smul_eMinus, mul_conj_eq', ?_, boostEquiv_zero,
    boostEquiv_trans, boostEquiv_symm, ?_, ?_, ?_, ?_⟩
  · intro c t x
    rw [uCoord_smul_ePlus_add_smul_eMinus, vCoord_smul_ePlus_add_smul_eMinus,
      null_coords_product]
  · intro η X
    exact ⟨uCoord_boost η X, vCoord_boost η X⟩
  · intro η X
    exact uCoord_vCoord_boost_invariant η X
  · intro η ct x
    exact ⟨boost_ct η ct x, boost_x η ct x⟩
  · intro η kp km X
    exact ⟨phase_plus_invariant η kp X, phase_minus_invariant η km X⟩

end Split
