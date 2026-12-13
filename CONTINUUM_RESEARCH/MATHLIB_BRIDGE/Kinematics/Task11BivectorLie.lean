import Kinematics.CompatibilityImports
import Kinematics.Task10Lie

/-!
# Task 11, Phase I, obligation B4 : the intrinsic Lie bracket on `Λ²𝒮`

Task 10 produced only a *linear* equivalence `Φ : Λ²𝒮 ≃ₗ[ℝ] 𝔤_B`, the Lie structure living
on the target.  Here the bracket is transported back to the exterior square,

`⁅α, β⁆_{Λ²} := Φ⁻¹ (⁅Φ α, Φ β⁆)`,

`Λ²𝒮` is packaged as a real Lie algebra, and the equivalence is upgraded to an equivalence
of Lie algebras.

Falsification test **K3** is answered as well: the transported bracket has a completely
explicit intrinsic formula on decomposables,

`⁅u ∧ v, x ∧ y⁆ = B(v,x) u∧y - B(v,y) u∧x - B(u,x) v∧y + B(u,y) v∧x`,

written in `B_𝒮` and the wedge alone — so the Lie structure is *not* only available through
the transport.  No standard Lorentz generator is used anywhere.
-/

noncomputable section

namespace Task11

open Task9 Task10

/-! ## B4.1 : the commutator of two elementary skew endomorphisms -/

/-- The commutator identity for the canonical skew endomorphisms.  This is the intrinsic
computation behind the whole branch. -/
theorem Kend_commutator (u v x y : Spin) :
    Kend u v * Kend x y - Kend x y * Kend u v
      = BS v x • Kend u y - BS v y • Kend u x - BS u x • Kend v y + BS u y • Kend v x := by
  apply LinearMap.ext
  intro z
  have e1 : BS x u = BS u x := BS_symm x u
  have e2 : BS y u = BS u y := BS_symm y u
  have e3 : BS x v = BS v x := BS_symm x v
  have e4 : BS y v = BS v y := BS_symm y v
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Kend_apply, BS_sub_right, BS_smul_right, e1, e2, e3, e4]
  match_scalars <;> ring

/-! ## B4.2 : the transported bracket -/

theorem Phi0_mem_gB (a : ⋀[ℝ]^2 Spin) : Phi0 a ∈ gB := Phi0_range_le ⟨a, rfl⟩

theorem Phi0_injective : Function.Injective (Phi0 : (⋀[ℝ]^2 Spin) →ₗ[ℝ] Module.End ℝ Spin) := by
  intro a b h
  exact Phi_injective (Subtype.ext (by rw [Phi_coe, Phi_coe, h]))

/-- **B4 (definition).**  The bracket on `Λ²𝒮` transported from the commutator of skew
endomorphisms through the Task-10 equivalence `Φ`. -/
def bracketL (a b : ⋀[ℝ]^2 Spin) : ⋀[ℝ]^2 Spin :=
  bivectorEquivSkew.symm ⟨Phi0 a * Phi0 b - Phi0 b * Phi0 a,
    gB_bracket_mem (Phi0_mem_gB a) (Phi0_mem_gB b)⟩

/-- The defining property of the transported bracket. -/
@[simp] theorem Phi0_bracketL (a b : ⋀[ℝ]^2 Spin) :
    Phi0 (bracketL a b) = Phi0 a * Phi0 b - Phi0 b * Phi0 a := by
  conv_lhs => rw [← bivectorEquivSkew_apply (bracketL a b)]
  rw [bracketL, bivectorEquivSkew.apply_symm_apply]

/-- The transported bracket is the commutator bracket of `End_ℝ(𝒮)`. -/
theorem Phi0_bracketL_lie (a b : ⋀[ℝ]^2 Spin) :
    Phi0 (bracketL a b) = ⁅Phi0 a, Phi0 b⁆ := by
  rw [Phi0_bracketL, Ring.lie_def]

instance : Bracket (⋀[ℝ]^2 Spin) (⋀[ℝ]^2 Spin) := ⟨bracketL⟩

theorem lie_def (a b : ⋀[ℝ]^2 Spin) : ⁅a, b⁆ = bracketL a b := rfl

/-! ## B4.3 : the Lie algebra axioms -/

theorem bracketL_add_left (a b c : ⋀[ℝ]^2 Spin) :
    bracketL (a + b) c = bracketL a c + bracketL b c := by
  apply Phi0_injective
  simp only [map_add, Phi0_bracketL_lie, add_lie]

theorem bracketL_add_right (a b c : ⋀[ℝ]^2 Spin) :
    bracketL a (b + c) = bracketL a b + bracketL a c := by
  apply Phi0_injective
  simp only [map_add, Phi0_bracketL_lie, lie_add]

theorem bracketL_smul_left (r : ℝ) (a b : ⋀[ℝ]^2 Spin) :
    bracketL (r • a) b = r • bracketL a b := by
  apply Phi0_injective
  simp only [map_smul, Phi0_bracketL_lie]
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem bracketL_smul_right (r : ℝ) (a b : ⋀[ℝ]^2 Spin) :
    bracketL a (r • b) = r • bracketL a b := by
  apply Phi0_injective
  simp only [map_smul, Phi0_bracketL_lie]
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- **B4 (antisymmetry).** -/
theorem bracketL_self (a : ⋀[ℝ]^2 Spin) : bracketL a a = 0 := by
  apply Phi0_injective
  simp only [map_zero, Phi0_bracketL_lie]
  exact lie_self _

theorem bracketL_antisymm (a b : ⋀[ℝ]^2 Spin) : bracketL a b = - bracketL b a := by
  apply Phi0_injective
  simp only [map_neg, Phi0_bracketL_lie]
  exact (lie_skew _ _).symm

/-- **B4 (Jacobi / Leibniz).** -/
theorem bracketL_leibniz (a b c : ⋀[ℝ]^2 Spin) :
    bracketL a (bracketL b c) = bracketL (bracketL a b) c + bracketL b (bracketL a c) := by
  apply Phi0_injective
  simp only [map_add, Phi0_bracketL_lie]
  exact leibniz_lie _ _ _

instance : LieRing (⋀[ℝ]^2 Spin) where
  add_lie a b c := bracketL_add_left a b c
  lie_add a b c := bracketL_add_right a b c
  lie_self a := bracketL_self a
  leibniz_lie a b c := bracketL_leibniz a b c

instance : LieAlgebra ℝ (⋀[ℝ]^2 Spin) where
  lie_smul r a b := bracketL_smul_right r a b

/-- **B4 (Jacobi identity, explicit form).** -/
theorem bracketL_jacobi (a b c : ⋀[ℝ]^2 Spin) :
    bracketL a (bracketL b c) + bracketL b (bracketL c a) + bracketL c (bracketL a b) = 0 :=
  lie_jacobi a b c

/-! ## B4.4 : the intrinsic bracket formula (falsification test K3) -/

/-- **K3.**  The transported bracket is given by an explicit intrinsic formula in `B_𝒮` and
the wedge product; no transport through `Φ` and no standard generator is needed to
*evaluate* it. -/
theorem bracketL_wedge (u v x y : Spin) :
    bracketL (wedge u v) (wedge x y)
      = BS v x • wedge u y - BS v y • wedge u x - BS u x • wedge v y + BS u y • wedge v x := by
  apply Phi0_injective
  rw [Phi0_bracketL, Phi0_wedge, Phi0_wedge, Kend_commutator]
  simp [map_add, map_sub, map_smul, Phi0_wedge]

/-! ## B4.5 : the Lie-algebra equivalence -/

/-- **B4 (main).**  `Λ²𝒮 ≅ 𝔤_B` as real Lie algebras: the Task-10 linear equivalence is
upgraded to an equivalence of Lie algebras. -/
def bivectorLieEquiv : (⋀[ℝ]^2 Spin) ≃ₗ⁅ℝ⁆ gBLie where
  __ := bivectorEquivSkew
  map_lie' := by
    intro a b
    apply Subtype.ext
    show Phi0 (bracketL a b) = _
    rw [Phi0_bracketL]
    rfl

@[simp] theorem bivectorLieEquiv_apply (a : ⋀[ℝ]^2 Spin) :
    ((bivectorLieEquiv a : gBLie) : Module.End ℝ Spin) = Phi0 a := rfl

/-- **B4 (packaged).**  The exterior square, with its intrinsic bracket, is a real Lie
algebra of dimension six, isomorphic as a Lie algebra to the intrinsic skew algebra. -/
theorem bivector_lie_branch :
    Module.finrank ℝ (⋀[ℝ]^2 Spin) = 6 ∧
    (∀ u v x y : Spin, ⁅wedge u v, wedge x y⁆
      = BS v x • wedge u y - BS v y • wedge u x - BS u x • wedge v y + BS u y • wedge v x) ∧
    Nonempty ((⋀[ℝ]^2 Spin) ≃ₗ⁅ℝ⁆ gBLie) :=
  ⟨finrank_extPow2, fun u v x y => bracketL_wedge u v x y, ⟨bivectorLieEquiv⟩⟩

end Task11
