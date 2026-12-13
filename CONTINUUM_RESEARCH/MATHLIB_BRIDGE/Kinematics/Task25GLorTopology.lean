import Kinematics.CompatibilityImports
import Mathlib.Topology.Algebra.Group.Units
import Kinematics.Task25AffineIntrinsicBase

/-!
# Task 25, Part 1 : the continuous-linear realization of `G_L` and its topology

Everything here is built from the frozen intrinsic data only: the carrier `𝒮 = Task9.Spin`,
the intrinsic quadratic form `N_𝒮`, its polarization `B_𝒮`, the intrinsic square cone
`𝒞_𝒮` and the intrinsic group `Task10.GLor`.  No standard comparison object is mentioned.

Contents.

* `Task25.EndS` : the ambient real Banach algebra `𝒮 →L[ℝ] 𝒮`.  Because `𝒮` is finite
  dimensional, *every* real-linear endomorphism is continuous, so passing from
  `𝒮 ≃ₗ[ℝ] 𝒮` to `EndSˣ` loses and adds nothing (`unitsMulEquivLinearEquiv`).
* the intrinsic `B_𝒮`-adjoint `adj` on `EndS`, characterized by
  `B(x, adj A y) = B(A x, y)`, with its algebraic properties and `det (adj A) = det A`;
* `Task25.GLU`, the realization of `Task10.GLor` as a subgroup of `EndSˣ`, and the canonical
  isomorphism `glEquivGLor : GLc ≃* Task10.GLor`;
* the canonical (subtype) topology on `GL`, its topological-group structure, and joint
  continuity of the evaluation map `GL × 𝒮 → 𝒮`.
-/

noncomputable section

open Task9

namespace Task25

/-- The ambient Banach algebra of continuous real-linear endomorphisms of the carrier. -/
abbrev EndS : Type := Spin →L[ℝ] Spin

/-! ## The intrinsic basis-free adjoint of `B_𝒮` -/

/-- The three "space" directions of the intrinsic decomposition `𝒮 = ℝ ⊕ V`. -/
def sE (i : Fin 3) : Spin := (0, Pi.single i 1)

theorem BS_apply (x y : Spin) : BS x y = x.1 * y.1 - sip x.2 y.2 := BS_eq x y

theorem BS_sOne (x : Spin) : BS x sOne = x.1 := by
  rw [BS_apply]
  simp [sOne, sip]

theorem BS_sE (x : Spin) (i : Fin 3) : BS x (sE i) = -(x.2 i) := by
  rw [BS_apply]
  fin_cases i <;> simp [sE, sip]

/-- Every element of the carrier is the intrinsic combination of `sOne` and the `sE i`. -/
theorem spin_decomp (x : Spin) : x = x.1 • sOne + ∑ i : Fin 3, x.2 i • sE i := by
  refine Prod.ext ?_ ?_
  · simp [sOne, sE, Fin.sum_univ_three]
  · funext i
    fin_cases i <;>
      simp [sOne, sE, Fin.sum_univ_three]

/-- The `B_𝒮`-adjoint of a linear endomorphism, defined by the intrinsic formula
`adj A y = (B(y, A 1), i ↦ -B(y, A eᵢ))`. -/
def adjLin (A : Spin →ₗ[ℝ] Spin) : Spin →ₗ[ℝ] Spin where
  toFun y := (BS y (A sOne), fun i => -(BS y (A (sE i))))
  map_add' y z := by
    refine Prod.ext ?_ ?_
    · simp [Task10.BS_add_left]
    · funext i
      simp [Task10.BS_add_left]
      ring
  map_smul' r y := by
    refine Prod.ext ?_ ?_
    · simp [Task10.BS_smul_left]
    · funext i
      simp [Task10.BS_smul_left]

@[simp] theorem adjLin_apply (A : Spin →ₗ[ℝ] Spin) (y : Spin) :
    adjLin A y = (BS y (A sOne), fun i => -(BS y (A (sE i)))) := rfl

/-- **Defining property of the adjoint.** -/
theorem BS_adjLin (A : Spin →ₗ[ℝ] Spin) (x y : Spin) : BS x (adjLin A y) = BS (A x) y := by
  have hA : A x = x.1 • A sOne + ∑ i : Fin 3, x.2 i • A (sE i) := by
    conv_lhs => rw [spin_decomp x]
    rw [map_add, map_smul, map_sum]
    simp
  rw [Task10.BS_symm (A x) y, hA, Task10.BS_add_right, Task10.BS_smul_right,
    Task10.BS_symm y (∑ i : Fin 3, x.2 i • A (sE i))]
  have hsum : BS (∑ i : Fin 3, x.2 i • A (sE i)) y = ∑ i : Fin 3, x.2 i * BS (A (sE i)) y := by
    simp [Fin.sum_univ_three, Task10.BS_add_left, Task10.BS_smul_left]
  rw [hsum]
  simp only [adjLin_apply, BS_apply, sip, Fin.sum_univ_three]
  ring

/-- Nondegeneracy of `B_𝒮`, in the form of an extensionality principle. -/
theorem BS_ext {u v : Spin} (h : ∀ x, BS x u = BS x v) : u = v := by
  have : u - v = 0 := by
    refine Task10.BS_nondegenerate ?_
    intro y
    rw [Task10.BS_symm, Task10.BS_sub_right, h y, sub_self]
  exact sub_eq_zero.1 this

/-- The `B_𝒮`-adjoint on the ambient Banach algebra. -/
def adj (A : EndS) : EndS := LinearMap.toContinuousLinearMap (adjLin (A : Spin →ₗ[ℝ] Spin))

@[simp] theorem adj_apply (A : EndS) (y : Spin) :
    adj A y = (BS y (A sOne), fun i => -(BS y (A (sE i)))) := rfl

/-- **Defining property of the adjoint** on `EndS`. -/
theorem BS_adj (A : EndS) (x y : Spin) : BS x (adj A y) = BS (A x) y :=
  BS_adjLin (A : Spin →ₗ[ℝ] Spin) x y

/-- The adjoint is uniquely determined by its defining property. -/
theorem adj_eq_of {A C : EndS} (h : ∀ x y : Spin, BS x (C y) = BS (A x) y) : C = adj A := by
  refine ContinuousLinearMap.ext fun y => ?_
  refine BS_ext fun x => ?_
  rw [h x y, BS_adj]

@[simp] theorem adj_one : adj (1 : EndS) = 1 := by
  symm
  refine adj_eq_of fun x y => ?_
  simp [Task10.BS_symm x y]

theorem adj_mul (A B : EndS) : adj (A * B) = adj B * adj A := by
  symm
  refine adj_eq_of fun x y => ?_
  show BS x (adj B (adj A y)) = BS (A (B x)) y
  rw [BS_adj, BS_adj]

@[simp] theorem adj_adj (A : EndS) : adj (adj A) = A := by
  symm
  refine adj_eq_of fun x y => ?_
  rw [Task10.BS_symm x (A y), ← BS_adj, Task10.BS_symm]

theorem adj_add (A B : EndS) : adj (A + B) = adj A + adj B := by
  symm
  refine adj_eq_of fun x y => ?_
  show BS x (adj A y + adj B y) = BS ((A + B) x) y
  rw [Task10.BS_add_right, BS_adj, BS_adj]
  show _ = BS (A x + B x) y
  rw [Task10.BS_add_left]

theorem adj_smul (r : ℝ) (A : EndS) : adj (r • A) = r • adj A := by
  symm
  refine adj_eq_of fun x y => ?_
  show BS x (r • adj A y) = BS ((r • A) x) y
  rw [Task10.BS_smul_right, BS_adj]
  show _ = BS (r • A x) y
  rw [Task10.BS_smul_left]

/-- The adjoint as a real-linear endomorphism of the ambient algebra. -/
def adjₗ : EndS →ₗ[ℝ] EndS where
  toFun := adj
  map_add' := adj_add
  map_smul' := adj_smul

/-- The adjoint is a continuous linear (hence smooth) self-map of the ambient algebra. -/
def adjL : EndS →L[ℝ] EndS := LinearMap.toContinuousLinearMap adjₗ

@[simp] theorem adjL_apply (A : EndS) : adjL A = adj A := rfl

/-! ### The adjoint preserves determinants -/

/-- `B_𝒮` as a bilinear map. -/
def BSbil : Spin →ₗ[ℝ] Spin →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ BS Task10.BS_add_left (fun c m n => by
      rw [Task10.BS_smul_left]; rfl)
    Task10.BS_add_right (fun c m n => by rw [Task10.BS_smul_right]; rfl)

@[simp] theorem BSbil_apply (x y : Spin) : BSbil x y = BS x y := rfl

theorem BSbil_injective : Function.Injective BSbil := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Task10.BS_nondegenerate fun y => ?_
  have := congrArg (fun f => f y) hx
  simpa using this

/-- The isomorphism `𝒮 ≃ 𝒮*` given by the nondegenerate intrinsic form. -/
def dualizeEquiv : Spin ≃ₗ[ℝ] Module.Dual ℝ Spin :=
  LinearEquiv.ofBijective BSbil
    ⟨BSbil_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℝ) (V := Spin)).symm).1 BSbil_injective⟩

@[simp] theorem dualizeEquiv_apply (x y : Spin) : dualizeEquiv x y = BS x y := rfl

theorem adj_eq_conj (A : EndS) :
    (adj A : Spin →ₗ[ℝ] Spin)
      = (dualizeEquiv.symm : Module.Dual ℝ Spin →ₗ[ℝ] Spin) ∘ₗ
          (LinearMap.dualMap (A : Spin →ₗ[ℝ] Spin)) ∘ₗ
          (dualizeEquiv : Spin →ₗ[ℝ] Module.Dual ℝ Spin) := by
  refine LinearMap.ext fun y => ?_
  refine BS_ext fun x => ?_
  have h1 : BS x ((adj A : Spin →ₗ[ℝ] Spin) y) = BS (A x) y := BS_adj A x y
  show BS x ((adj A : Spin →ₗ[ℝ] Spin) y)
      = BS x (dualizeEquiv.symm (LinearMap.dualMap (A : Spin →ₗ[ℝ] Spin) (dualizeEquiv y)))
  rw [h1]
  have hw : dualizeEquiv (dualizeEquiv.symm
      (LinearMap.dualMap (A : Spin →ₗ[ℝ] Spin) (dualizeEquiv y)))
      = LinearMap.dualMap (A : Spin →ₗ[ℝ] Spin) (dualizeEquiv y) :=
    dualizeEquiv.apply_symm_apply _
  have := congrArg (fun f => f x) hw
  simp only [dualizeEquiv_apply, LinearMap.dualMap_apply] at this
  rw [Task10.BS_symm x, this, Task10.BS_symm]
  rfl

/-- **The `B_𝒮`-adjoint preserves determinants.** -/
theorem det_adj (A : EndS) :
    LinearMap.det ((adj A : Spin →ₗ[ℝ] Spin)) = LinearMap.det ((A : Spin →ₗ[ℝ] Spin)) := by
  rw [adj_eq_conj]
  have h := LinearMap.det_conj (LinearMap.dualMap (A : Spin →ₗ[ℝ] Spin)) dualizeEquiv.symm
  simp only [LinearEquiv.symm_symm] at h
  rw [h, LinearMap.det_dualMap]

/-! ## `G_L` realized inside the units of the ambient algebra -/

/-- The canonical isomorphism between the units of `EndS` and the real-linear automorphism
group of the carrier.  It exists because `𝒮` is finite dimensional, so continuity is
automatic; no new datum is introduced. -/
def unitsMulEquivLinearEquiv : EndSˣ ≃* (Spin ≃ₗ[ℝ] Spin) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ Spin).trans
    { toFun := fun e => (e : Spin ≃ₗ[ℝ] Spin)
      invFun := fun e => e.toContinuousLinearEquiv
      left_inv := fun _ => DFunLike.ext _ _ fun _ => rfl
      right_inv := fun _ => DFunLike.ext _ _ fun _ => rfl
      map_mul' := fun _ _ => DFunLike.ext _ _ fun _ => rfl }

@[simp] theorem unitsMulEquivLinearEquiv_apply (u : EndSˣ) (x : Spin) :
    unitsMulEquivLinearEquiv u x = (u : EndS) x := rfl

@[simp] theorem unitsMulEquivLinearEquiv_symm_apply (F : Spin ≃ₗ[ℝ] Spin) (x : Spin) :
    ((unitsMulEquivLinearEquiv.symm F : EndSˣ) : EndS) x = F x := rfl

/-- **The intrinsic Lorentz group realized in the ambient general linear group.**  A unit of
`EndS` belongs to `GLU` exactly when the underlying automorphism satisfies the three frozen
intrinsic conditions of `Task10.IsGLor`. -/
def GLU : Subgroup EndSˣ := Subgroup.comap unitsMulEquivLinearEquiv.toMonoidHom Task10.GLor

theorem mem_GLU {u : EndSˣ} :
    u ∈ GLU ↔ Task10.IsGLor (unitsMulEquivLinearEquiv u) := Iff.rfl

/-- The carrier type of the intrinsic Lorentz group used in Task 25. -/
abbrev GLc : Type := ↥GLU

/-- **Canonical identification with the frozen intrinsic group `Task10.GLor`.**  Task 25 adds
no new group-theoretic datum. -/
def glEquivGLor : GLc ≃* Task10.GLor where
  toFun u := ⟨unitsMulEquivLinearEquiv (u : EndSˣ), u.2⟩
  invFun F := ⟨unitsMulEquivLinearEquiv.symm (F : Spin ≃ₗ[ℝ] Spin), by
    simp only [mem_GLU, MulEquiv.apply_symm_apply]
    exact F.2⟩
  left_inv u := by ext1; simp
  right_inv F := by ext1; simp
  map_mul' u v := by ext1; simp [map_mul]

@[simp] theorem glEquivGLor_apply (u : GLc) (x : Spin) :
    ((glEquivGLor u : Spin ≃ₗ[ℝ] Spin)) x = ((u : EndSˣ) : EndS) x := rfl

/-- Members of `GL` preserve the intrinsic norm. -/
theorem GLc_NS (u : GLc) (x : Spin) : NS (((u : EndSˣ) : EndS) x) = NS x := u.2.1.1 x

/-- Members of `GL` preserve the polarized intrinsic form. -/
theorem GLc_BS (u : GLc) (x y : Spin) :
    BS (((u : EndSˣ) : EndS) x) (((u : EndSˣ) : EndS) y) = BS x y :=
  Task10.GLor_BS (F := unitsMulEquivLinearEquiv (u : EndSˣ)) u.2 x y

/-- Members of `GL` preserve the intrinsic square cone. -/
theorem GLc_cone (u : GLc) (x : Spin) : x ∈ ConeS ↔ ((u : EndSˣ) : EndS) x ∈ ConeS := u.2.1.2 x

/-- Members of `GL` have determinant one. -/
theorem GLc_det (u : GLc) :
    LinearMap.det ((((u : EndSˣ) : EndS) : Spin →ₗ[ℝ] Spin)) = 1 := u.2.2

/-! ## The canonical topology of `G_L` (`GLOR_TOPOLOGICAL_GROUP`) -/

/-- The topology of `GL` is the subtype topology inherited from the ambient general linear
group; multiplication and inversion are continuous for it. -/
theorem GLc_topologicalGroup : IsTopologicalGroup GLc := inferInstance

/-- The inclusion of `GL` into the ambient algebra is continuous. -/
theorem continuous_glVal : Continuous fun u : GLc => (((u : EndSˣ) : EndS)) :=
  Units.continuous_val.comp continuous_subtype_val

/-- **Joint continuity of the evaluation map** `G_L × 𝒮 → 𝒮`. -/
theorem continuous_glEval : Continuous fun z : GLc × Spin => (((z.1 : EndSˣ) : EndS)) z.2 :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Spin) (F := Spin)).continuous.comp
    ((continuous_glVal.comp continuous_fst).prodMk continuous_snd)

end Task25
