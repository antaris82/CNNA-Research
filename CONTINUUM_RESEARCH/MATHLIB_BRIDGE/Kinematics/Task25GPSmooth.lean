import Kinematics.Task25GLorSmooth
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Task 25, Part 4 : the intrinsic smooth affine (Poincaré) group

The affine group is packaged as the manifold `𝒮 × G_L` with the frozen semidirect
multiplication `(a, L) * (b, K) = (a + L b, L K)` and the frozen affine action
`(a, L) · x = a + L x`.  Everything is built from the intrinsic Lie group of Part 3 and the
canonical smooth structure of the carrier; no standard comparison object occurs.
-/

noncomputable section

open Task9

namespace Task25

/-- The canonical model of the smooth carrier. -/
abbrev ISpin : ModelWithCorners ℝ Spin Spin := modelWithCornersSelf ℝ Spin

/-! ## Smoothness of the evaluation `G_L × 𝒮 → 𝒮` -/

/-- **The action of `G_L` on the carrier is jointly smooth.** -/
theorem contMDiff_glEval :
    ContMDiff (IGL.prod ISpin) ISpin ⊤ (fun z : GLc × Spin => glv z.1 z.2) := by
  have hpair : ContMDiff (IGL.prod ISpin) (modelWithCornersSelf ℝ (EndS × Spin)) ⊤
      (fun z : GLc × Spin => (glv z.1, z.2)) :=
    (contMDiff_glv.comp contMDiff_fst).prodMk_space contMDiff_snd
  have happ : ContMDiff (modelWithCornersSelf ℝ (EndS × Spin)) ISpin ⊤
      (fun q : EndS × Spin => q.1 q.2) := by
    rw [contMDiff_iff_contDiff]
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Spin) (F := Spin)).contDiff
  exact happ.comp hpair

/-! ## The affine group as a smooth manifold -/

/-- **The Task-25 smooth packaging of the affine group** `G_P = 𝒮 ⋊ G_L`.  The underlying
manifold is the product of the carrier with the intrinsic Lorentz group. -/
def GP25 : Type := Spin × GLc

namespace GP25

/-- The translation part of an affine element. -/
def tr (p : GP25) : Spin := (Prod.fst (p : Spin × GLc))

/-- The linear part of an affine element. -/
def lin (p : GP25) : GLc := (Prod.snd (p : Spin × GLc))

/-- Build an affine element out of a translation and a linear part. -/
def mk (a : Spin) (L : GLc) : GP25 := (a, L)

@[simp] theorem tr_mk (a : Spin) (L : GLc) : tr (mk a L) = a := rfl
@[simp] theorem lin_mk (a : Spin) (L : GLc) : lin (mk a L) = L := rfl

theorem ext {p q : GP25} (h1 : tr p = tr q) (h2 : lin p = lin q) : p = q :=
  Prod.ext h1 h2

instance : TopologicalSpace GP25 := inferInstanceAs (TopologicalSpace (Spin × GLc))

instance : ChartedSpace (ModelProd Spin ↑glAlg) GP25 :=
  inferInstanceAs (ChartedSpace (ModelProd Spin ↑glAlg) (Spin × GLc))

instance : IsManifold (ISpin.prod IGL) ⊤ GP25 :=
  inferInstanceAs (IsManifold (ISpin.prod IGL) ⊤ (Spin × GLc))

/-- **The frozen semidirect group structure.** -/
instance : Group GP25 where
  mul p q := mk (tr p + glv (lin p) (tr q)) (lin p * lin q)
  one := mk 0 1
  inv p := mk (-(glv (lin p)⁻¹ (tr p))) (lin p)⁻¹
  mul_assoc p q r := by
    refine ext ?_ ?_
    · show tr p + glv (lin p) (tr q) + glv (lin p * lin q) (tr r)
        = tr p + glv (lin p) (tr q + glv (lin q) (tr r))
      rw [map_add, glv_mul]
      show tr p + glv (lin p) (tr q) + (glv (lin p) * glv (lin q)) (tr r)
        = tr p + (glv (lin p) (tr q) + glv (lin p) (glv (lin q) (tr r)))
      rw [add_assoc]
      rfl
    · show lin p * lin q * lin r = lin p * (lin q * lin r)
      rw [mul_assoc]
  one_mul p := by
    refine ext ?_ ?_
    · show (0 : Spin) + glv (1 : GLc) (tr p) = tr p
      show (0 : Spin) + tr p = tr p
      rw [zero_add]
    · show (1 : GLc) * lin p = lin p
      rw [one_mul]
  mul_one p := by
    refine ext ?_ ?_
    · show tr p + glv (lin p) (0 : Spin) = tr p
      rw [map_zero, add_zero]
    · show lin p * (1 : GLc) = lin p
      rw [mul_one]
  inv_mul_cancel p := by
    refine ext ?_ ?_
    · show -(glv (lin p)⁻¹ (tr p)) + glv (lin p)⁻¹ (tr p) = (0 : Spin)
      rw [neg_add_cancel]
    · show (lin p)⁻¹ * lin p = 1
      rw [inv_mul_cancel]

@[simp] theorem glv_one_apply (y : Spin) : glv (1 : GLc) y = y := rfl

@[simp] theorem tr_mul (p q : GP25) : tr (p * q) = tr p + glv (lin p) (tr q) := rfl
@[simp] theorem lin_mul (p q : GP25) : lin (p * q) = lin p * lin q := rfl
@[simp] theorem tr_one : tr (1 : GP25) = 0 := rfl
@[simp] theorem lin_one : lin (1 : GP25) = 1 := rfl
@[simp] theorem tr_inv (p : GP25) : tr p⁻¹ = -(glv (lin p)⁻¹ (tr p)) := rfl
@[simp] theorem lin_inv (p : GP25) : lin p⁻¹ = (lin p)⁻¹ := rfl

/-! ## Smoothness of the group operations -/

theorem contMDiff_tr : ContMDiff (ISpin.prod IGL) ISpin ⊤ (fun p : GP25 => tr p) :=
  contMDiff_fst

theorem contMDiff_lin : ContMDiff (ISpin.prod IGL) IGL ⊤ (fun p : GP25 => lin p) :=
  contMDiff_snd

/-- **Multiplication of the intrinsic affine group is smooth.** -/
theorem contMDiff_mul_GP :
    ContMDiff ((ISpin.prod IGL).prod (ISpin.prod IGL)) (ISpin.prod IGL) ⊤
      (fun z : GP25 × GP25 => z.1 * z.2) := by
  have h1 : ContMDiff ((ISpin.prod IGL).prod (ISpin.prod IGL)) ISpin ⊤
      (fun z : GP25 × GP25 => tr z.1) := contMDiff_tr.comp contMDiff_fst
  have h2 : ContMDiff ((ISpin.prod IGL).prod (ISpin.prod IGL)) IGL ⊤
      (fun z : GP25 × GP25 => lin z.1) := contMDiff_lin.comp contMDiff_fst
  have h3 : ContMDiff ((ISpin.prod IGL).prod (ISpin.prod IGL)) ISpin ⊤
      (fun z : GP25 × GP25 => tr z.2) := contMDiff_tr.comp contMDiff_snd
  have h4 : ContMDiff ((ISpin.prod IGL).prod (ISpin.prod IGL)) IGL ⊤
      (fun z : GP25 × GP25 => lin z.2) := contMDiff_lin.comp contMDiff_snd
  have heval : ContMDiff ((ISpin.prod IGL).prod (ISpin.prod IGL)) ISpin ⊤
      (fun z : GP25 × GP25 => glv (lin z.1) (tr z.2)) :=
    contMDiff_glEval.comp (h2.prodMk h3)
  exact (h1.add heval).prodMk (h2.mul h4)

/-- **Inversion of the intrinsic affine group is smooth.** -/
theorem contMDiff_inv_GP :
    ContMDiff (ISpin.prod IGL) (ISpin.prod IGL) ⊤ (fun p : GP25 => p⁻¹) := by
  have h2 : ContMDiff (ISpin.prod IGL) IGL ⊤ (fun p : GP25 => (lin p)⁻¹) :=
    (contMDiff_inv (I := IGL) (G := GLc) (n := ⊤)).comp contMDiff_lin
  have heval : ContMDiff (ISpin.prod IGL) ISpin ⊤
      (fun p : GP25 => glv (lin p)⁻¹ (tr p)) :=
    contMDiff_glEval.comp (h2.prodMk contMDiff_tr)
  exact heval.neg.prodMk h2

instance : ContMDiffMul (ISpin.prod IGL) ⊤ GP25 where
  contMDiff_mul := contMDiff_mul_GP

/-- **The intrinsic affine group is a Lie group.** -/
instance : LieGroup (ISpin.prod IGL) ⊤ GP25 where
  contMDiff_inv := contMDiff_inv_GP

/-! ## The smooth affine action -/

/-- The frozen affine action `(a, L) · x = a + L x`. -/
def pact (p : GP25) (x : Spin) : Spin := tr p + glv (lin p) x

@[simp] theorem pact_mk (a : Spin) (L : GLc) (x : Spin) : pact (mk a L) x = a + glv L x := rfl

theorem pact_one (x : Spin) : pact 1 x = x := by
  show (0 : Spin) + glv (1 : GLc) x = x
  show (0 : Spin) + x = x
  rw [zero_add]

theorem pact_mul (p q : GP25) (x : Spin) : pact (p * q) x = pact p (pact q x) := by
  show tr p + glv (lin p) (tr q) + glv (lin p * lin q) x
    = tr p + glv (lin p) (tr q + glv (lin q) x)
  rw [map_add, glv_mul]
  show tr p + glv (lin p) (tr q) + (glv (lin p) * glv (lin q)) x
    = tr p + (glv (lin p) (tr q) + glv (lin p) (glv (lin q) x))
  rw [add_assoc]
  rfl

/-- **Faithfulness of the affine action.** -/
theorem pact_faithful {p q : GP25} (h : ∀ x, pact p x = q.pact x) : p = q := by
  have h0 : tr p = tr q := by
    have := h 0
    simpa [pact, map_zero] using this
  refine ext h0 ?_
  have hlin : ∀ x, glv (lin p) x = glv (lin q) x := by
    intro x
    have hx := h x
    rw [pact, pact, h0] at hx
    exact add_left_cancel hx
  refine Subtype.ext (Units.ext (ContinuousLinearMap.ext hlin))

/-- **Origin covariance**: conjugating by the translation `a` realizes the same affine group
around the point `a`. -/
theorem pact_conj_translate (a : Spin) (p : GP25) (x : Spin) :
    pact (mk a 1 * p * (mk a 1)⁻¹) x = a + pact p (x - a) := by
  have hinv : (mk a (1 : GLc))⁻¹ = mk (-a) 1 := by
    refine ext ?_ ?_
    · show -(glv (1 : GLc)⁻¹ a) = -a
      rw [inv_one]
      rfl
    · show (1 : GLc)⁻¹ = 1
      rw [inv_one]
  rw [hinv, pact, pact]
  simp only [tr_mul, lin_mul, tr_mk, lin_mk, one_mul, mul_one, glv_one_apply, map_sub, map_neg]
  abel

/-- **The affine action is jointly smooth in the group element and the point.** -/
theorem contMDiff_pact :
    ContMDiff ((ISpin.prod IGL).prod ISpin) ISpin ⊤ (fun z : GP25 × Spin => pact z.1 z.2) := by
  have h1 : ContMDiff ((ISpin.prod IGL).prod ISpin) ISpin ⊤ (fun z : GP25 × Spin => tr z.1) :=
    contMDiff_tr.comp contMDiff_fst
  have h2 : ContMDiff ((ISpin.prod IGL).prod ISpin) IGL ⊤ (fun z : GP25 × Spin => lin z.1) :=
    contMDiff_lin.comp contMDiff_fst
  have heval : ContMDiff ((ISpin.prod IGL).prod ISpin) ISpin ⊤
      (fun z : GP25 × Spin => glv (lin z.1) z.2) :=
    contMDiff_glEval.comp (h2.prodMk contMDiff_snd)
  exact h1.add heval

/-- Each fixed affine element acts smoothly. -/
theorem contMDiff_pact_fixed (p : GP25) : ContMDiff ISpin ISpin ⊤ (pact p) := by
  have hpair : ContMDiff ISpin ((ISpin.prod IGL).prod ISpin) ⊤ (fun x : Spin => (p, x)) :=
    contMDiff_const.prodMk contMDiff_id
  exact contMDiff_pact.comp hpair

/-- **Every affine element acts by a diffeomorphism of the carrier**, with inverse given by the
inverse group element. -/
def pactDiffeo (p : GP25) : Diffeomorph ISpin ISpin Spin Spin ⊤ where
  toFun := pact p
  invFun := pact p⁻¹
  left_inv x := by rw [← pact_mul, inv_mul_cancel, pact_one]
  right_inv x := by rw [← pact_mul, mul_inv_cancel, pact_one]
  contMDiff_toFun := contMDiff_pact_fixed p
  contMDiff_invFun := contMDiff_pact_fixed p⁻¹

@[simp] theorem pactDiffeo_apply (p : GP25) (x : Spin) : pactDiffeo p x = pact p x := rfl

@[simp] theorem pactDiffeo_symm_apply (p : GP25) (x : Spin) :
    (pactDiffeo p).symm x = pact p⁻¹ x := rfl

end GP25

end Task25
