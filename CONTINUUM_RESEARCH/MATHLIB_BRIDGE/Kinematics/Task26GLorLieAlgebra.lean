import Kinematics.CompatibilityImports
import Kinematics.Task25GLorSmooth
import Kinematics.Task10Bivector
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Task 26 — Affine/Poincaré Branch II : intrinsic Lie-algebra identification

This module compares two *independently* constructed intrinsic objects:

* `Task10.gBLie`, the Lie subalgebra of `Module.End ℝ 𝒮` cut out by the intrinsic skewness
  condition `B(Ax,y) + B(x,Ay) = 0`, with the ordinary commutator bracket;
* `GroupLieAlgebra Task25.IGL Task25.GLc`, the genuine Mathlib Lie algebra of the intrinsic
  Lorentz Lie group `G_L` of Task 25, whose bracket is *defined* through the Lie bracket of
  left-invariant vector fields.

Nothing from the comparison layers (`Task10Compare`, `Task10LieCompare`, `Task11*`, Tasks 15–24)
is used, and no standard Lie algebra (`so(1,3)`, `sl(2,ℂ)`, …) is mentioned.

## Contents

1. the carrier bridge `glAlgLinearEquivGB : ↥Task25.glAlg ≃ₗ[ℝ] ↥Task10.gB`;
2. the exact ambient form of the Cayley-chart group law and its derivative at the identity;
3. the left-invariant vector fields of `G_L` read in the Cayley chart at `1`;
4. the exact normalization theorem for the Mathlib group Lie bracket.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

open Task9 Task25 ContinuousLinearMap VectorField

namespace Task26

/-- The model space of the Task-25 atlas: the intrinsic `B_𝒮`-skew continuous endomorphisms. -/
abbrev GA : Type := (↑Task25.glAlg : Type)

/-! ## 1. The carrier bridge `glAlg ↔ gB` -/

theorem BS_neg_right (x y : Spin) : BS x (-y) = -BS x y := by
  rw [show (-y : Spin) = 0 - y by abel, Task10.BS_sub_right, Task10.BS_zero_right, zero_sub]

/-- A `B_𝒮`-skew *continuous* endomorphism is `B_𝒮`-skew in the sense of Task 10. -/
theorem mem_gB_of_mem_glAlg {A : EndS} (hA : A ∈ glAlg) :
    (A : Spin →ₗ[ℝ] Spin) ∈ Task10.gB := by
  intro x y
  have h := BS_adj A x y
  rw [mem_glAlg.1 hA] at h
  have h2 : BS x ((-A) y) = -BS x (A y) := BS_neg_right x (A y)
  rw [h2] at h
  show BS (A x) y + BS x (A y) = 0
  linarith

/-- Conversely, a Task-10 skew endomorphism is continuous (finite dimension) and lies in
`glAlg`. -/
theorem mem_glAlg_of_mem_gB {A : Spin →ₗ[ℝ] Spin} (hA : A ∈ Task10.gB) :
    LinearMap.toContinuousLinearMap A ∈ glAlg := by
  rw [mem_glAlg]
  refine (adj_eq_of ?_).symm
  intro x y
  have h := hA x y
  show BS x (-(A y)) = BS (A x) y
  rw [BS_neg_right]
  linarith

/-- **Carrier identification.**  The linear equivalence between the two intrinsic skew
carriers; the forward map only forgets continuity. -/
def glAlgLinearEquivGB : GA ≃ₗ[ℝ] (↥Task10.gB) where
  toFun A := ⟨((A : EndS) : Spin →ₗ[ℝ] Spin), mem_gB_of_mem_glAlg A.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := ⟨LinearMap.toContinuousLinearMap (A : Spin →ₗ[ℝ] Spin), mem_glAlg_of_mem_gB A.2⟩
  left_inv _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  right_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)

@[simp] theorem glAlgLinearEquivGB_coe (A : GA) :
    ((glAlgLinearEquivGB A : ↥Task10.gB) : Spin →ₗ[ℝ] Spin) = ((A : EndS) : Spin →ₗ[ℝ] Spin) := rfl

/-! ## 2. The Cayley-chart group law and its derivative at the identity

For `‖y‖, ‖z‖ < 1` the Cayley chart reads the product `cay y · cay z` as
`icay (cay y · cay z) = (1-y)⁻¹ (y+z) (1+yz)⁻¹ (1-y)`.  Differentiating in `z` at `z = 0`
gives the map `k ↦ (1+y) k (1-y)`. -/

/-- **The intrinsic Cayley group law.** -/
theorem icayE_cayE_mul {y z : EndS} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    icayE (cayE y * cayE z)
      = Ring.inverse (1 - y) * (y + z) * Ring.inverse (1 + y * z) * (1 - y) := by
  have hyz : ‖-(y * z)‖ < 1 := by
    rw [norm_neg]
    have h1 : ‖y * z‖ ≤ ‖y‖ * ‖z‖ := norm_mul_le _ _
    nlinarith [norm_nonneg y, norm_nonneg z]
  obtain ⟨ai, hai⟩ : ∃ t : EndS, t = (((oneSubU y hy)⁻¹ : EndSˣ) : EndS) := ⟨_, rfl⟩
  obtain ⟨bi, hbi⟩ : ∃ t : EndS, t = (((oneSubU z hz)⁻¹ : EndSˣ) : EndS) := ⟨_, rfl⟩
  obtain ⟨ci, hci⟩ : ∃ t : EndS, t = (((Units.oneSub (-(y * z)) hyz)⁻¹ : EndSˣ) : EndS) := ⟨_, rfl⟩
  have haia : ai * (1 - y) = 1 := by rw [hai]; exact (oneSubU y hy).inv_mul
  have haia' : (1 - y) * ai = 1 := by rw [hai]; exact (oneSubU y hy).mul_inv
  have hbib : (1 - z) * bi = 1 := by rw [hbi]; exact (oneSubU z hz).mul_inv
  have hcv : ((Units.oneSub (-(y * z)) hyz : EndSˣ) : EndS) = 1 + y * z := by
    show 1 - -(y * z) = _
    rw [sub_neg_eq_add]
  have hcic : ci * (1 + y * z) = 1 := by
    rw [hci, ← hcv]; exact (Units.oneSub (-(y * z)) hyz).inv_mul
  have hia : Ring.inverse (1 - y) = ai := by
    rw [hai, ← oneSubU_val y hy, Ring.inverse_unit]
  have hic : Ring.inverse (1 + y * z) = ci := by
    rw [hci, ← hcv, Ring.inverse_unit]
  have hzb : (1 + z) * bi = bi * (1 + z) := by
    have h : Commute z bi := by rw [hbi]; exact commute_self_oneSubU z hz
    exact ((Commute.one_left bi).add_left h).eq
  have hXeq : cayE y * cayE z = ai * ((1 + y) * (1 + z)) * bi := by
    rw [cayE_eq y hy, cayE_eq z hz, ← hai, ← hbi]
    calc ai * (1 + y) * (bi * (1 + z)) = ai * (1 + y) * ((1 + z) * bi) := by rw [hzb]
      _ = ai * ((1 + y) * (1 + z)) * bi := by simp only [mul_assoc]
  have hone : ai * ((1 - y) * (1 - z)) * bi = 1 := by
    calc ai * ((1 - y) * (1 - z)) * bi = (ai * (1 - y)) * ((1 - z) * bi) := by
          simp only [mul_assoc]
      _ = 1 := by rw [haia, hbib, one_mul]
  have hX1 : cayE y * cayE z + 1 = (2 : ℝ) • (ai * (1 + y * z) * bi) := by
    have h : cayE y * cayE z + ai * ((1 - y) * (1 - z)) * bi
        = ai * (1 + y * z) * bi + ai * (1 + y * z) * bi := by
      rw [hXeq]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
      abel
    rw [hone] at h
    rw [h, two_smul]
  have hX2 : cayE y * cayE z - 1 = (2 : ℝ) • (ai * (y + z) * bi) := by
    have h : cayE y * cayE z - ai * ((1 - y) * (1 - z)) * bi
        = ai * (y + z) * bi + ai * (y + z) * bi := by
      rw [hXeq]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
      abel
    rw [hone] at h
    rw [h, two_smul]
  rw [hia, hic]
  refine icayE_eq_of (smulUnit 2 (by norm_num)
    ((oneSubU y hy)⁻¹ * Units.oneSub (-(y * z)) hyz * (oneSubU z hz)⁻¹)) ?_ ?_
  · rw [smulUnit_val, hX1]
    congr 1
    rw [Units.val_mul, Units.val_mul, hcv, ← hai, ← hbi]
  · rw [hX1, hX2, mul_smul_comm]
    congr 1
    calc ai * (y + z) * bi
        = ai * (y + z) * (ci * (1 + y * z)) * bi := by rw [hcic, mul_one]
      _ = ai * (y + z) * ci * ((1 - y) * ai) * (1 + y * z) * bi := by
          rw [haia', mul_one]; simp only [mul_assoc]
      _ = ai * (y + z) * ci * (1 - y) * (ai * (1 + y * z) * bi) := by simp only [mul_assoc]

theorem psiE_deriv_aux {y k : EndS} (hai : Ring.inverse (1 - y) * (1 - y) = 1) :
    (Ring.inverse (1 - y) * y * -(1 * (y * k) * 1) + Ring.inverse (1 - y) * k * 1) * (1 - y)
      = (1 + y) * k * (1 - y) := by
  have hneg : ∀ a b : EndS, a * -b = -(a * b) := fun a b => mul_neg a b
  have key : k - y * (y * k) = (1 - y) * ((1 + y) * k) := by
    simp only [sub_mul, add_mul, one_mul, mul_add]
    abel
  have h1 : Ring.inverse (1 - y) * y * -(1 * (y * k) * 1)
      = -(Ring.inverse (1 - y) * (y * (y * k))) := by
    rw [one_mul, mul_one, hneg, mul_assoc]
  have h2 : Ring.inverse (1 - y) * y * -(1 * (y * k) * 1) + Ring.inverse (1 - y) * k * 1
      = (1 + y) * k := by
    rw [h1, mul_one, neg_add_eq_sub, ← mul_sub, key, ← mul_assoc, hai, one_mul]
  rw [h2]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The derivative of the Cayley group law at the identity.**  For fixed `‖y‖ < 1` the map
`z ↦ (1-y)⁻¹ (y+z) (1+yz)⁻¹ (1-y)` has derivative `k ↦ (1+y) k (1-y)` at `z = 0`. -/
theorem hasFDerivAt_psiE {y : EndS} (hy : ‖y‖ < 1) :
    HasFDerivAt
      (fun z : EndS => Ring.inverse (1 - y) * (y + z) * Ring.inverse (1 + y * z) * (1 - y))
      (mulLeftRight ℝ EndS (1 + y) (1 - y)) 0 := by
  have hai : Ring.inverse (1 - y) * (1 - y) = 1 := by
    rw [← oneSubU_val y hy, Ring.inverse_unit]; exact (oneSubU y hy).inv_mul
  have hid : HasFDerivAt (id : EndS → EndS) (ContinuousLinearMap.id ℝ EndS) 0 :=
    hasFDerivAt_id (𝕜 := ℝ) (0 : EndS)
  have h1 := (hid.const_add y).const_mul (Ring.inverse (1 - y))
  have h2 := (hid.const_mul y).const_add (1 : EndS)
  have hinv2 : HasFDerivAt Ring.inverse
      (-((mulLeftRight ℝ EndS) (1 : EndS)) (1 : EndS)) ((1 : EndS) + y * 0) := by
    have := hasFDerivAt_ringInverse (𝕜 := ℝ) (R := EndS) 1
    simpa using this
  have h3 := hinv2.comp (0 : EndS) h2
  have h4 := h1.mul' h3
  have h5 := h4.mul' (hasFDerivAt_const (1 - y) (0 : EndS))
  have hfun : (((fun z : EndS => Ring.inverse (1 - y) * (y + id z))
      * Ring.inverse ∘ fun z : EndS => 1 + y * id z) * fun _ : EndS => 1 - y)
      = fun z : EndS => Ring.inverse (1 - y) * (y + z) * Ring.inverse (1 + y * z) * (1 - y) := rfl
  rw [hfun] at h5
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
  simp only [add_apply, FunLike.coe_smul,
    zero_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    neg_apply, mulLeftRight_apply, ContinuousLinearMap.coe_id', id_eq,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, mul_zero, zero_add,
    Function.comp_apply, add_zero, Ring.inverse_one]
  exact psiE_deriv_aux hai

/-! ## 3. Charts, the Cayley diffeomorphism, and derivatives at the identity -/

theorem cayGLtot_zero : cayGLtot (0 : GA) = 1 := by
  have h : ‖((0 : GA) : EndS)‖ < 1 := by simp
  have h1 := glv_cayGLtot (0 : GA) h
  refine Subtype.ext (Units.ext ?_)
  show glv (cayGLtot (0 : GA)) = glv (1 : GLc)
  rw [h1]
  show cayE ((0 : GA) : EndS) = 1
  simp [cayE]

@[simp] theorem chartGL_one_apply (u : GLc) : chartGL (1 : GLc) u = chartOne u := by
  rw [chartGL_apply, chartOne_apply, inv_one, one_mul]

@[simp] theorem chartGL_one_symm_apply (A : GA) : (chartGL (1 : GLc)).symm A = cayGLtot A := by
  rw [chartGL_symm_apply, one_mul]

theorem chartOne_cayGLtot (A : GA) (h : ‖(A : EndS)‖ < 1) : chartOne (cayGLtot A) = A :=
  chartOne.right_inv h

/-- The unit ball of the model space is a neighbourhood of the origin. -/
theorem ball_mem_nhds_zero : {z : GA | ‖(z : EndS)‖ < 1} ∈ nhds (0 : GA) :=
  isOpen_chartOneTarget.mem_nhds (by show ‖((0 : GA) : EndS)‖ < 1; simp)

/-- The Cayley parametrization is smooth on the unit ball of the model space. -/
theorem contMDiffAt_cayGLtot {A : GA} (h : ‖(A : EndS)‖ < 1) :
    ContMDiffAt IGL IGL ⊤ cayGLtot A := by
  have htgt : (chartAt GA (1 : GLc)).target ∈ nhds A := by
    rw [chartAt_eq_chartGL, chartGL_target]
    exact isOpen_chartOneTarget.mem_nhds h
  have h1 := (contMDiffOn_chart_symm (I := IGL) (n := ⊤) (x := (1 : GLc))).contMDiffAt htgt
  rw [chartAt_eq_chartGL] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall chartGL_one_symm_apply)

theorem mdifferentiableAt_cayGLtot {A : GA} (h : ‖(A : EndS)‖ < 1) :
    MDifferentiableAt IGL IGL cayGLtot A :=
  (contMDiffAt_cayGLtot h).mdifferentiableAt (by simp)

/-- `mfderiv` of a map out of the model vector space, written in the chart at the target. -/
theorem mfderiv_from_model {f : GA → GLc} {x : GA} (hf : MDifferentiableAt IGL IGL f x) :
    mfderiv IGL IGL f x = fderiv ℝ (fun z => (chartGL (f x) (f z) : GA)) x := by
  rw [mfderiv, ite_eq_left hf, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- `mfderiv` of a self-map of `G_L`, written in the charts. -/
theorem mfderiv_GLc_GLc {f : GLc → GLc} {x : GLc} (hf : MDifferentiableAt IGL IGL f x) :
    mfderiv IGL IGL f x
      = fderivWithin ℝ (fun z : GA => (chartGL (f x) (f ((chartGL x).symm z)) : GA)) Set.univ
          (chartGL x x) := by
  rw [mfderiv, ite_eq_left hf, ModelWithCorners.range_eq_univ]
  rfl

/-- **Left translations are the identity in the Cayley charts at `1` and at `g`.** -/
theorem mfderiv_mul_left_one (g : GLc) :
    mfderiv IGL IGL (fun b : GLc => g * b) (1 : GLc) = ContinuousLinearMap.id ℝ GA := by
  have hd : MDifferentiableAt IGL IGL (fun b : GLc => g * b) (1 : GLc) :=
    (contMDiffAt_mul_left (I := IGL) (n := ⊤)).mdifferentiableAt (by simp)
  rw [mfderiv_GLc_GLc hd, chartGL_self, fderivWithin_univ]
  have heq : ∀ᶠ z : GA in nhds (0 : GA),
      (chartGL (g * 1) ((fun b : GLc => g * b) ((chartGL (1 : GLc)).symm z)) : GA) = z := by
    filter_upwards [ball_mem_nhds_zero] with z hz
    show chartGL (g * 1) (g * (chartGL (1 : GLc)).symm z) = z
    rw [chartGL_one_symm_apply, chartGL_apply, mul_one]
    show projGlie (icayE (glv (g⁻¹ * (g * cayGLtot z)))) = z
    rw [inv_mul_cancel_left]
    exact chartOne_cayGLtot z hz
  rw [Filter.EventuallyEq.fderiv_eq heq, fderiv_fun_id]

/-- **The left-invariant vector fields of `G_L` are constant in the Cayley charts.** -/
theorem mulInvariantVectorField_eq (v : GroupLieAlgebra IGL GLc) (g : GLc) :
    mulInvariantVectorField v g = v := by
  rw [mulInvariantVectorField, mfderiv_mul_left_one g]
  rfl

/-- The Cayley parametrization has derivative the identity at the origin. -/
theorem mfderiv_cayGLtot_zero :
    mfderiv IGL IGL cayGLtot (0 : GA) = ContinuousLinearMap.id ℝ GA := by
  have h0 : ‖((0 : GA) : EndS)‖ < 1 := by simp
  rw [mfderiv_from_model (mdifferentiableAt_cayGLtot h0), cayGLtot_zero]
  have heq : ∀ᶠ z : GA in nhds (0 : GA), (chartGL (1 : GLc) (cayGLtot z) : GA) = z := by
    filter_upwards [ball_mem_nhds_zero] with z hz
    rw [chartGL_one_apply]
    exact chartOne_cayGLtot z hz
  rw [Filter.EventuallyEq.fderiv_eq heq, fderiv_fun_id]

/-! ## 4. The group law in the Cayley chart and its differential -/

/-- The group law of `G_L`, read in the Cayley chart at `1`: `psiGA y` is the chart expression
of left translation by `cay y`. -/
def psiGA (y : GA) (z : GA) : GA :=
  projGlie (Ring.inverse (1 - (y : EndS)) * ((y : EndS) + (z : EndS))
    * Ring.inverse (1 + (y : EndS) * (z : EndS)) * (1 - (y : EndS)))

/-- The derivative of `psiGA y` at the origin: `k ↦ (1 + y) k (1 - y)`. -/
def DpsiGA (y : GA) : GA →L[ℝ] GA :=
  projGlie ∘L (mulLeftRight ℝ EndS (1 + (y : EndS)) (1 - (y : EndS))) ∘L Task25.glAlg.subtypeL

theorem DpsiGA_apply (y k : GA) :
    DpsiGA y k = projGlie ((1 + (y : EndS)) * (k : EndS) * (1 - (y : EndS))) := rfl

theorem hasFDerivAt_subtypeL (x : GA) :
    HasFDerivAt (fun z : GA => (z : EndS)) Task25.glAlg.subtypeL x := by
  simpa using (Task25.glAlg.subtypeL).hasFDerivAt (x := x)

theorem hasFDerivAt_projGlie (x : EndS) :
    HasFDerivAt (fun z : EndS => (projGlie z : GA)) projGlie x := by
  apply ContinuousLinearMap.hasFDerivAt

theorem hasFDerivAt_psiGA {y : GA} (hy : ‖(y : EndS)‖ < 1) :
    HasFDerivAt (psiGA y) (DpsiGA y) 0 := by
  have h1 := hasFDerivAt_psiE (y := (y : EndS)) hy
  have h2 := HasFDerivAt.comp (𝕜 := ℝ) (x := (0 : GA))
      (g := fun z : EndS => Ring.inverse (1 - (y : EndS)) * ((y : EndS) + z)
        * Ring.inverse (1 + (y : EndS) * z) * (1 - (y : EndS)))
      (f := fun z : GA => (z : EndS)) h1 (hasFDerivAt_subtypeL 0)
  exact HasFDerivAt.comp (𝕜 := ℝ) (x := (0 : GA))
      (g := fun z : EndS => (projGlie z : GA))
      (f := fun z : GA => Ring.inverse (1 - (y : EndS)) * ((y : EndS) + (z : EndS))
        * Ring.inverse (1 + (y : EndS) * (z : EndS)) * (1 - (y : EndS)))
      (hasFDerivAt_projGlie _) h2

theorem psiGA_zero {y : GA} (hy : ‖(y : EndS)‖ < 1) : psiGA y 0 = y := by
  have ha : Ring.inverse (1 - (y : EndS)) * (1 - (y : EndS)) = 1 := by
    rw [← oneSubU_val (y : EndS) hy, Ring.inverse_unit]
    exact (oneSubU (y : EndS) hy).inv_mul
  have hcomm : (y : EndS) * (1 - (y : EndS)) = (1 - (y : EndS)) * (y : EndS) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
  show projGlie (Ring.inverse (1 - (y : EndS)) * ((y : EndS) + ((0 : GA) : EndS))
    * Ring.inverse (1 + (y : EndS) * ((0 : GA) : EndS)) * (1 - (y : EndS))) = y
  have hz : ((0 : GA) : EndS) = 0 := rfl
  rw [hz, add_zero, mul_zero, add_zero, Ring.inverse_one, mul_one]
  have hkey : Ring.inverse (1 - (y : EndS)) * (y : EndS) * (1 - (y : EndS)) = (y : EndS) := by
    rw [mul_assoc, hcomm, ← mul_assoc, ha, one_mul]
  rw [hkey]
  exact Subtype.ext (projGlie_of_mem y.2)

theorem psiGA_eq_chartOne {y z : GA} (hy : ‖(y : EndS)‖ < 1) (hz : ‖(z : EndS)‖ < 1) :
    psiGA y z = chartOne (cayGLtot y * cayGLtot z) := by
  rw [chartOne_apply]
  have hglv : glv (cayGLtot y * cayGLtot z) = cayE (y : EndS) * cayE (z : EndS) := by
    rw [glv_mul, glv_cayGLtot y hy, glv_cayGLtot z hz]
  rw [hglv, icayE_cayE_mul hy hz]
  rfl

/-- Near the origin the Cayley parametrization intertwines `psiGA y` with left translation
by `cay y`. -/
theorem eventually_cayGLtot_psiGA {y : GA} (hy : ‖(y : EndS)‖ < 1) :
    ∀ᶠ z : GA in nhds (0 : GA), cayGLtot (psiGA y z) = cayGLtot y * cayGLtot z := by
  have hsrc : cayGLtot y ∈ chartOne.source := chartOne.map_target hy
  have h0 : ‖((0 : GA) : EndS)‖ < 1 := by simp
  have hcont : ContinuousAt (fun z : GA => cayGLtot y * cayGLtot z) 0 :=
    (continuous_const_mul (cayGLtot y)).continuousAt.comp (contMDiffAt_cayGLtot h0).continuousAt
  have hpre : (fun z : GA => cayGLtot y * cayGLtot z) ⁻¹' chartOne.source ∈ nhds (0 : GA) := by
    apply hcont.preimage_mem_nhds
    rw [cayGLtot_zero, mul_one]
    exact chartOne.open_source.mem_nhds hsrc
  filter_upwards [ball_mem_nhds_zero, hpre] with z hz hz2
  rw [psiGA_eq_chartOne hy hz]
  exact chartOne.left_inv hz2

/-- On a finite-dimensional space a one-sided inverse is two-sided. -/
theorem clm_comp_eq_id_comm {S T : GA →L[ℝ] GA} (h : S.comp T = ContinuousLinearMap.id ℝ GA) :
    T.comp S = ContinuousLinearMap.id ℝ GA := by
  have hST : ∀ x : GA, S (T x) = x := fun x => by
    have h1 := congrArg (fun f : GA →L[ℝ] GA => f x) h
    simpa using h1
  have hinj : Function.Injective (T.toLinearMap) := by
    intro a b hab
    have h1 : S (T a) = a := hST a
    rw [show T a = T b from hab, hST b] at h1
    exact h1.symm
  have hsurj : Function.Surjective (T.toLinearMap) :=
    IsArtinian.surjective_of_injective_endomorphism (R := ℝ) (M := GA) T.toLinearMap hinj
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨z, hz⟩ := hsurj x
  have hz' : T z = x := hz
  show T (S x) = x
  rw [← hz', hST z]

/-- **The chain rule for the Cayley parametrization.** -/
theorem mfderiv_cayGLtot_comp {y : GA} (hy : ‖(y : EndS)‖ < 1) :
    (mfderiv IGL IGL cayGLtot y).comp (DpsiGA y) = ContinuousLinearMap.id ℝ GA := by
  have h0 : ‖((0 : GA) : EndS)‖ < 1 := by simp
  have hdpsi : MDifferentiableAt IGL IGL (psiGA y) 0 :=
    mdifferentiableAt_iff_differentiableAt.2 (hasFDerivAt_psiGA hy).differentiableAt
  have hLHS : mfderiv IGL IGL (cayGLtot ∘ psiGA y) 0
      = (mfderiv IGL IGL cayGLtot y).comp (DpsiGA y) := by
    rw [mfderiv_comp (I' := IGL) (0 : GA)
      (by rw [psiGA_zero hy]; exact mdifferentiableAt_cayGLtot hy) hdpsi, psiGA_zero hy]
    congr 1
    rw [mfderiv_eq_fderiv, (hasFDerivAt_psiGA hy).fderiv]
    exact ContinuousLinearMap.ext fun _ => rfl
  have hRHS : mfderiv IGL IGL (fun z : GA => cayGLtot y * cayGLtot z) 0
      = ContinuousLinearMap.id ℝ GA := by
    have hcomp : (fun z : GA => cayGLtot y * cayGLtot z)
        = (fun b : GLc => cayGLtot y * b) ∘ cayGLtot := rfl
    rw [hcomp, mfderiv_comp (I' := IGL) (0 : GA)
      (by rw [cayGLtot_zero]
          exact (contMDiffAt_mul_left (I := IGL) (n := ⊤)).mdifferentiableAt (by simp))
      (mdifferentiableAt_cayGLtot h0), cayGLtot_zero, mfderiv_mul_left_one,
      mfderiv_cayGLtot_zero]
    exact ContinuousLinearMap.ext fun k => rfl
  have heq : (cayGLtot ∘ psiGA y) =ᶠ[nhds (0 : GA)] (fun z : GA => cayGLtot y * cayGLtot z) :=
    eventually_cayGLtot_psiGA hy
  rw [← hLHS, heq.mfderiv_eq, hRHS]
  exact ContinuousLinearMap.ext fun _ => rfl

/-- **The differential of the Cayley parametrization is invertible, with explicit inverse.** -/
theorem inverse_mfderiv_cayGLtot {y : GA} (hy : ‖(y : EndS)‖ < 1) :
    (mfderiv IGL IGL cayGLtot y).inverse = DpsiGA y :=
  ContinuousLinearMap.inverse_eq (mfderiv_cayGLtot_comp hy)
    (clm_comp_eq_id_comm (mfderiv_cayGLtot_comp hy))

/-! ## 5. The left-invariant vector fields in the Cayley chart -/

theorem adj_sub (A B : EndS) : adj (A - B) = adj A - adj B := map_sub adjₗ A B

/-- The commutator of two `B_𝒮`-skew endomorphisms is again `B_𝒮`-skew. -/
theorem commutator_mem_glAlg (v w : GA) :
    (v : EndS) * (w : EndS) - (w : EndS) * (v : EndS) ∈ glAlg := by
  rw [mem_glAlg]
  have hv : adj (v : EndS) = -(v : EndS) := mem_glAlg.1 v.2
  have hw : adj (w : EndS) = -(w : EndS) := mem_glAlg.1 w.2
  have hnn : ∀ a b : EndS, (-a) * (-b) = a * b := fun a b => neg_mul_neg a b
  rw [adj_sub, adj_mul, adj_mul, hv, hw, hnn, hnn]
  abel

theorem projGlie_commutator (v w : GA) :
    ((projGlie ((v : EndS) * (w : EndS) - (w : EndS) * (v : EndS)) : GA) : EndS)
      = (v : EndS) * (w : EndS) - (w : EndS) * (v : EndS) :=
  projGlie_of_mem (commutator_mem_glAlg v w)

/-- The ambient derivative of `Y ↦ (1 + Y) v (1 - Y)` at `Y = 0`. -/
theorem hasFDerivAt_lvfE (v : EndS) :
    HasFDerivAt (fun Y : EndS => (1 + Y) * v * (1 - Y))
      (mulLeftRight ℝ EndS 1 v - mulLeftRight ℝ EndS v 1) 0 := by
  have hid : HasFDerivAt (id : EndS → EndS) (ContinuousLinearMap.id ℝ EndS) 0 :=
    hasFDerivAt_id (𝕜 := ℝ) (0 : EndS)
  have h1 := hid.const_add (1 : EndS)
  have h2 := hid.const_sub (1 : EndS)
  have h3 := (h1.mul' (hasFDerivAt_const v (0 : EndS))).mul' h2
  have hfun : (((fun Y : EndS => (1 : EndS) + id Y) * fun _ : EndS => v)
      * fun Y : EndS => (1 : EndS) - id Y)
      = fun Y : EndS => (1 + Y) * v * (1 - Y) := rfl
  rw [hfun] at h3
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
  simp only [add_apply, sub_apply,
    FunLike.coe_smul, Pi.smul_apply, zero_apply,
    neg_apply, mulLeftRight_apply, ContinuousLinearMap.coe_id', id_eq,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, add_zero, sub_zero,
    one_mul, mul_one]
  have hne : ∀ a b : EndS, a * -b = -(a * b) := fun a b => mul_neg a b
  show ((1 : EndS) + 0) * v * -k + (0 + k * v) = k * v - v * k
  rw [add_zero, one_mul, hne, zero_add]
  abel

/-- The left-invariant vector field of `v`, read in the Cayley chart at `1`. -/
def lvfGA (v : GA) (y : GA) : GA :=
  projGlie ((1 + (y : EndS)) * (v : EndS) * (1 - (y : EndS)))

/-- Its derivative at the origin: `k ↦ kv - vk`. -/
def Dlvf (v : GA) : GA →L[ℝ] GA :=
  projGlie ∘L ((mulLeftRight ℝ EndS 1 (v : EndS) - mulLeftRight ℝ EndS (v : EndS) 1)
    ∘L Task25.glAlg.subtypeL)

theorem Dlvf_apply (v k : GA) :
    Dlvf v k = projGlie ((k : EndS) * (v : EndS) - (v : EndS) * (k : EndS)) := by
  show projGlie ((1 : EndS) * (k : EndS) * (v : EndS) - (v : EndS) * (k : EndS) * 1) = _
  rw [one_mul, mul_one]

theorem lvfGA_zero (v : GA) : lvfGA v 0 = v := by
  show projGlie ((1 + ((0 : GA) : EndS)) * (v : EndS) * (1 - ((0 : GA) : EndS))) = v
  have hz : ((0 : GA) : EndS) = 0 := rfl
  rw [hz, add_zero, sub_zero, one_mul, mul_one]
  exact Subtype.ext (projGlie_of_mem v.2)

theorem hasFDerivAt_lvfGA (v : GA) : HasFDerivAt (lvfGA v) (Dlvf v) 0 := by
  have h1 : HasFDerivAt (fun Y : EndS => (1 + Y) * (v : EndS) * (1 - Y))
      (mulLeftRight ℝ EndS 1 (v : EndS) - mulLeftRight ℝ EndS (v : EndS) 1)
      (((0 : GA) : EndS)) := hasFDerivAt_lvfE (v : EndS)
  have h2 := HasFDerivAt.comp (𝕜 := ℝ) (x := (0 : GA))
      (g := fun Y : EndS => (1 + Y) * (v : EndS) * (1 - Y))
      (f := fun y : GA => (y : EndS)) h1 (hasFDerivAt_subtypeL 0)
  exact HasFDerivAt.comp (𝕜 := ℝ) (x := (0 : GA))
      (g := fun z : EndS => (projGlie z : GA))
      (f := fun y : GA => (1 + (y : EndS)) * (v : EndS) * (1 - (y : EndS)))
      (hasFDerivAt_projGlie _) h2

/-! ## 6. The genuine Mathlib group Lie bracket of `G_L` -/

/-- The tangent space of `G_L` at `1` *is* the model space `glAlg`; this is the identification. -/
def toGA (v : GroupLieAlgebra IGL GLc) : GA := v

/-- The ambient endomorphism attached to a tangent vector at the identity. -/
def ambG (v : GroupLieAlgebra IGL GLc) : EndS := ((toGA v : GA) : EndS)

/-- The pullback of a left-invariant vector field along the Cayley parametrization is,
near the origin, the field `y ↦ (1 + y) v (1 - y)`. -/
theorem mpullback_eq_lvfGA (v : GroupLieAlgebra IGL GLc) :
    mpullback IGL IGL cayGLtot (mulInvariantVectorField v) =ᶠ[nhds (0 : GA)] lvfGA (toGA v) := by
  filter_upwards [ball_mem_nhds_zero] with y hy
  rw [mpullback_apply, inverse_mfderiv_cayGLtot hy, mulInvariantVectorField_eq]
  rfl

/-- **The Lie bracket of the chart vector fields is twice the ambient commutator.** -/
theorem lieBracket_lvfGA (v w : GA) :
    VectorField.lieBracket ℝ (lvfGA v) (lvfGA w) 0
      = (2 : ℝ) • projGlie ((v : EndS) * (w : EndS) - (w : EndS) * (v : EndS)) := by
  rw [VectorField.lieBracket, (hasFDerivAt_lvfGA v).fderiv, (hasFDerivAt_lvfGA w).fderiv,
    lvfGA_zero, lvfGA_zero, Dlvf_apply, Dlvf_apply]
  have hneg : ((w : EndS) * (v : EndS) - (v : EndS) * (w : EndS))
      = -((v : EndS) * (w : EndS) - (w : EndS) * (v : EndS)) := by abel
  rw [hneg, map_neg, sub_neg_eq_add, two_smul]

set_option backward.isDefEq.respectTransparency false in
/-- **Central normalization theorem (Task 26).**  In the raw Task-25 Cayley chart coordinates
the genuine Mathlib group Lie bracket of `G_L` is *twice* the ambient commutator:
`⁅v, w⁆ = 2 (vw - wv)`.  The constant `κ = 2` and the sign are forced by the Cayley atlas
`cay A = (1 - A)⁻¹(1 + A)`; they are not chosen. -/
theorem groupLieBracket_eq (v w : GroupLieAlgebra IGL GLc) :
    toGA ⁅v, w⁆ = (2 : ℝ) • projGlie (ambG v * ambG w - ambG w * ambG v) := by
  have h0 : ‖((0 : GA) : EndS)‖ < 1 := by simp
  have hpull := mpullback_mlieBracket (I := IGL) (I' := IGL) (M := GA) (M' := GLc)
    (f := cayGLtot) (V := mulInvariantVectorField v) (W := mulInvariantVectorField w)
    (x₀ := (0 : GA)) (n := ⊤)
    (by rw [cayGLtot_zero]; exact mdifferentiableAt_mulInvariantVectorField _)
    (by rw [cayGLtot_zero]; exact mdifferentiableAt_mulInvariantVectorField _)
    (contMDiffAt_cayGLtot h0) le_top
  rw [mpullback_apply, cayGLtot_zero, mfderiv_cayGLtot_zero] at hpull
  have hid : (ContinuousLinearMap.id ℝ GA).inverse = ContinuousLinearMap.id ℝ GA :=
    ContinuousLinearMap.inverse_id
  change (ContinuousLinearMap.id ℝ GA).inverse
      (mlieBracket IGL (mulInvariantVectorField v) (mulInvariantVectorField w) 1)
      = _ at hpull
  rw [hid] at hpull
  have hL : (ContinuousLinearMap.id ℝ GA)
      (mlieBracket IGL (mulInvariantVectorField v) (mulInvariantVectorField w) 1)
      = toGA ⁅v, w⁆ := rfl
  rw [hL.symm.trans hpull]
  have hml : mlieBracket IGL (mpullback IGL IGL cayGLtot (mulInvariantVectorField v))
      (mpullback IGL IGL cayGLtot (mulInvariantVectorField w)) (0 : GA)
      = VectorField.lieBracket ℝ (mpullback IGL IGL cayGLtot (mulInvariantVectorField v))
        (mpullback IGL IGL cayGLtot (mulInvariantVectorField w)) 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ]
  rw [hml, (mpullback_eq_lvfGA v).lieBracket_vectorField_eq (mpullback_eq_lvfGA w),
    lieBracket_lvfGA]
  rfl

/-- The ambient form of the normalization theorem. -/
theorem ambG_bracket (v w : GroupLieAlgebra IGL GLc) :
    ambG ⁅v, w⁆ = (2 : ℝ) • (ambG v * ambG w - ambG w * ambG v) := by
  show ((toGA ⁅v, w⁆ : GA) : EndS) = _
  rw [groupLieBracket_eq]
  show ((2 : ℝ) • ((projGlie (ambG v * ambG w - ambG w * ambG v) : GA) : EndS)) = _
  have hc : ((projGlie (ambG v * ambG w - ambG w * ambG v) : GA) : EndS)
      = ambG v * ambG w - ambG w * ambG v := projGlie_commutator (toGA v) (toGA w)
  rw [hc]

/-! ## 7. The Lie-algebra equivalence

The tangent normalization derived in `groupLieBracket_eq` says that a tangent vector `v` in the
raw Cayley chart coordinates corresponds to the ambient infinitesimal endomorphism `2 v`
(equivalently `D₀ cay = 2 · id`).  Accordingly the Lie equivalence carries exactly that factor
`2`; it is *not* inserted to force bracket preservation, but is the derivative normalization
inherited from the Task-25 Cayley atlas. -/

/-- The carrier identification `T₁G_L ≃ glAlg ≃ gB ≃ gBLie`. -/
def carrierEquiv : (GroupLieAlgebra IGL GLc) ≃ₗ[ℝ] (↥Task10.gBLie) :=
  ((LinearEquiv.refl ℝ (GroupLieAlgebra IGL GLc)) : (GroupLieAlgebra IGL GLc) ≃ₗ[ℝ] GA).trans
    (glAlgLinearEquivGB.trans
      ((LinearEquiv.refl ℝ (↥Task10.gB)) : (↥Task10.gB) ≃ₗ[ℝ] (↥Task10.gBLie)))

/-- The Cayley derivative normalization `D₀ cay = 2 · id`, as a linear automorphism. -/
def cayleyNormalization : (↥Task10.gBLie) ≃ₗ[ℝ] (↥Task10.gBLie) :=
  LinearEquiv.smulOfNeZero ℝ (↥Task10.gBLie) 2 two_ne_zero

/-- The underlying linear equivalence of the Task-26 Lie isomorphism. -/
def PhiLin : (GroupLieAlgebra IGL GLc) ≃ₗ[ℝ] (↥Task10.gBLie) :=
  carrierEquiv.trans cayleyNormalization

theorem PhiLin_coe (v : GroupLieAlgebra IGL GLc) :
    ((PhiLin v : ↥Task10.gBLie) : Module.End ℝ Spin)
      = (2 : ℝ) • ((ambG v : EndS) : Spin →ₗ[ℝ] Spin) := rfl

theorem endS_coe_mul (A B : EndS) :
    ((A * B : EndS) : Spin →ₗ[ℝ] Spin)
      = (A : Spin →ₗ[ℝ] Spin) * (B : Spin →ₗ[ℝ] Spin) := rfl

theorem endS_coe_sub (A B : EndS) :
    ((A - B : EndS) : Spin →ₗ[ℝ] Spin)
      = (A : Spin →ₗ[ℝ] Spin) - (B : Spin →ₗ[ℝ] Spin) := rfl

theorem endS_coe_smul (r : ℝ) (A : EndS) :
    ((r • A : EndS) : Spin →ₗ[ℝ] Spin) = r • (A : Spin →ₗ[ℝ] Spin) := rfl

/-- **Bracket preservation.** -/
theorem PhiLin_map_lie (v w : GroupLieAlgebra IGL GLc) :
    PhiLin ⁅v, w⁆ = ⁅PhiLin v, PhiLin w⁆ := by
  refine Subtype.ext ?_
  rw [PhiLin_coe, LieSubalgebra.coe_bracket, PhiLin_coe, PhiLin_coe, ambG_bracket,
    endS_coe_smul, endS_coe_sub, endS_coe_mul, endS_coe_mul]
  set a := ((ambG v : EndS) : Spin →ₗ[ℝ] Spin)
  set b := ((ambG w : EndS) : Spin →ₗ[ℝ] Spin)
  show (2 : ℝ) • ((2 : ℝ) • (a * b - b * a))
      = ((2 : ℝ) • a) * ((2 : ℝ) • b) - ((2 : ℝ) • b) * ((2 : ℝ) • a)
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    smul_sub, smul_smul]

/-- **Task 26 principal endpoint.**  The Lie algebra obtained by differentiating the intrinsic
Task-25 Lorentz Lie group `G_L` at the identity — with the genuine Mathlib bracket of
left-invariant vector fields — is Lie-isomorphic to the independently constructed intrinsic
`B_𝒮`-skew Lie algebra `Task10.gBLie`. -/
def groupLieAlgebraEquiv_gBLie : GroupLieAlgebra IGL GLc ≃ₗ⁅ℝ⁆ (↥Task10.gBLie) where
  toFun := PhiLin
  map_add' := PhiLin.map_add
  map_smul' := PhiLin.map_smul
  map_lie' := PhiLin_map_lie _ _
  invFun := PhiLin.symm
  left_inv := PhiLin.left_inv
  right_inv := PhiLin.right_inv

@[simp] theorem groupLieAlgebraEquiv_gBLie_coe (v : GroupLieAlgebra IGL GLc) :
    ((groupLieAlgebraEquiv_gBLie v : ↥Task10.gBLie) : Module.End ℝ Spin)
      = (2 : ℝ) • ((ambG v : EndS) : Spin →ₗ[ℝ] Spin) := rfl

end Task26
