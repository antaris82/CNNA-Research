import Kinematics.CompatibilityImports
import Kinematics.Task11SmoothShell
import Kinematics.Task11ShellIntrinsic

/-!
# Task 11, Phase II, obligations C4 and C5 : the induced positive metric and the
homogeneous-space structure of the unit future shell

## C4 — the intrinsic tangent space and its metric

For `x ∈ 𝓗` the algebraic tangent space is

`T_x 𝓗 = {v : B(x,v) = 0} = ker (dN_x)`,

a three-dimensional subspace, and `-B` restricted to it is **positive definite**
(`Task11.tangent_pos_definite`).  The induced metric

`g_x(u,v) := -B(u,v)`

is therefore not a separately chosen Riemannian datum: it is the restriction of the single
intrinsic polarized form.

## C5 — the homogeneous-space structure

`G_L` acts on `𝓗` (`Task11.shellAction`), transitively (`Task11.shell_pretransitive`,
from the repaired Phase-I theorem `shell_transitiveI`), and hence

`𝓗 ≃ G_L / K`,  `K = stabilizer of the canonical unit`  (`Task11.shellEquivQuotient`).

Only afterwards, in the comparison layer, is `K` identified with the intrinsic rotation
group of `(V,⟪·,·⟫)` and hence with `SO(3)`, and `𝓗` with `H³`.
-/

noncomputable section

namespace Task11

open Task9 Task10

/-! ## C4 : the tangent space -/

/-- **C4 (definition).**  The algebraic tangent space of the shell at `x`: the
`B`-orthogonal complement of `x`. -/
def TangentAt (x : Spin) : Submodule ℝ Spin where
  carrier := {v : Spin | BS x v = 0}
  add_mem' := by
    intro u v hu hv
    show BS x (u + v) = 0
    rw [BS_add_right, hu, hv, add_zero]
  zero_mem' := BS_zero_right x
  smul_mem' := by
    intro r v hv
    show BS x (r • v) = 0
    rw [BS_smul_right, hv, mul_zero]

theorem mem_tangentAt {x v : Spin} : v ∈ TangentAt x ↔ BS x v = 0 := Iff.rfl

/-- **C4.**  The tangent space is exactly the kernel of the intrinsic differential of `N`
at `x` (up to the factor 2 of `dN_x = 2B(x,·)`). -/
theorem tangentAt_eq_ker (x : Spin) : TangentAt x = LinearMap.ker (BSlm x) := rfl

/-- **C4 (main).**  On the tangent space of a shell point, `-B` is positive definite.  This
is the intrinsic statement that the induced metric is Riemannian; no metric is chosen. -/
theorem tangent_pos_definite {x : Spin} (hx : x ∈ Shell) {v : Spin} (hv : v ∈ TangentAt x)
    (hv0 : v ≠ 0) : 0 < -BS v v := by
  rw [BS_self]
  rw [mem_shell_iff] at hx
  obtain ⟨hpos, hnorm⟩ := hx
  have hy : x.1 * v.1 - sip x.2 v.2 = 0 := by
    have := (mem_tangentAt).1 hv
    rwa [BS_eq] at this
  have hcs : (sip x.2 v.2) ^ 2 ≤ sip x.2 x.2 * sip v.2 v.2 := sip_cauchy _ _
  have hvne : sip v.2 v.2 ≠ 0 := by
    intro h
    have hv2 : v.2 = 0 := sip_self_eq_zero h
    have hv1 : v.1 = 0 := by
      rw [hv2, sip_zero_right] at hy
      rcases mul_eq_zero.1 (by linarith : x.1 * v.1 = 0) with h' | h'
      · exact absurd h' (ne_of_gt hpos)
      · exact h'
    exact hv0 (Prod.ext hv1 hv2)
  have hvpos : 0 < sip v.2 v.2 := lt_of_le_of_ne (sip_self_nonneg v.2) (Ne.symm hvne)
  have hxx : sip x.2 x.2 = x.1 ^ 2 - 1 := by linarith
  have hs : x.1 * v.1 = sip x.2 v.2 := by linarith
  rw [hxx] at hcs
  show 0 < -(v.1 ^ 2 - sip v.2 v.2)
  by_contra hcon
  push Not at hcon
  have h1 : (x.1 * v.1) ^ 2 ≤ (x.1 ^ 2 - 1) * sip v.2 v.2 := by rw [hs]; exact hcs
  have h2 : 0 ≤ x.1 ^ 2 * (v.1 ^ 2 - sip v.2 v.2) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h1, h2, hvpos]

/-- **C4 (definition).**  The induced metric on the tangent space: minus the intrinsic
polarized form. -/
def gMetric (u v : Spin) : ℝ := -BS u v

theorem gMetric_symm (u v : Spin) : gMetric u v = gMetric v u := by
  rw [gMetric, gMetric, BS_symm]

theorem gMetric_add_left (u v w : Spin) : gMetric (u + v) w = gMetric u w + gMetric v w := by
  simp [gMetric, BS_add_left]
  ring

theorem gMetric_smul_left (r : ℝ) (u v : Spin) : gMetric (r • u) v = r * gMetric u v := by
  simp [gMetric, BS_smul_left]

/-- **C4 (packaged).**  `g_x = -B|_{T_x𝓗}` is a symmetric positive-definite bilinear form. -/
theorem gMetric_pos_definite {x : Spin} (hx : x ∈ Shell) {v : Spin} (hv : v ∈ TangentAt x)
    (hv0 : v ≠ 0) : 0 < gMetric v v := tangent_pos_definite hx hv hv0

/-- **C4 (dimension).**  The tangent space at a shell point is three-dimensional. -/
theorem finrank_tangentAt {x : Spin} (hx : x ∈ Shell) :
    Module.finrank ℝ (TangentAt x) = 3 := by
  have hne : BSlm x ≠ 0 := by
    intro h
    have hB : ∀ y, BS x y = 0 := by
      intro y
      have := congrArg (fun T : Spin →ₗ[ℝ] ℝ => T y) h
      simpa using this
    have hx0 : x = 0 := BS_nondegenerate hB
    have hpos := shell_fst_pos hx
    rw [hx0] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  have hrange : LinearMap.range (BSlm x) = ⊤ := by
    obtain ⟨y, hy⟩ : ∃ y, BSlm x y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (LinearMap.ext fun y => by simpa using hc y)
    refine Submodule.eq_top_iff'.2 fun r => ?_
    refine ⟨(r / BSlm x y) • y, ?_⟩
    show BSlm x ((r / BSlm x y) • y) = r
    rw [map_smul, smul_eq_mul]
    field_simp
  have hsum := LinearMap.finrank_range_add_finrank_ker (BSlm x)
  rw [hrange, finrank_top, Module.finrank_self, finrank_spin] at hsum
  rw [tangentAt_eq_ker]
  omega

/-! ## C5 : the homogeneous-space structure -/

instance shellSMul : SMul GLor (↥Shell) where
  smul F x := ⟨(F : Spin ≃ₗ[ℝ] Spin) (x : Spin), (GLor_shell F.2 (x : Spin)).1 x.2⟩

@[simp] theorem shellSMul_coe (F : GLor) (x : ↥Shell) :
    ((F • x : ↥Shell) : Spin) = (F : Spin ≃ₗ[ℝ] Spin) (x : Spin) := rfl

/-- **C5.**  The intrinsic action of `G_L` on the unit future shell. -/
instance shellAction : MulAction GLor (↥Shell) where
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- **C5 (transitivity).**  Consumes the *repaired* Phase-I transitivity theorem. -/
instance shell_pretransitive : MulAction.IsPretransitive GLor (↥Shell) where
  exists_smul_eq x y := by
    obtain ⟨F, hF, hFx⟩ := shell_transitiveI x.2 y.2
    exact ⟨⟨F, hF⟩, Subtype.ext hFx⟩

/-- The canonical base point of the shell. -/
def shellOne : ↥Shell := ⟨sOne, one_mem_shell⟩

/-- **C5 (the intrinsic stabilizer `K`).** -/
def StabK : Subgroup GLor := MulAction.stabilizer GLor shellOne

theorem mem_stabK {F : GLor} : F ∈ StabK ↔ (F : Spin ≃ₗ[ℝ] Spin) sOne = sOne := by
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- **C5 (main).**  The unit future shell is the homogeneous space `G_L / K` of the
intrinsic group by the intrinsic stabilizer of the canonical unit. -/
def shellEquivQuotient : (↥Shell) ≃ (GLor ⧸ StabK) :=
  (Equiv.Set.univ (↥Shell)).symm.trans
    (((Equiv.cast (congrArg (fun s : Set ↥Shell => ↥s) (MulAction.orbit_eq_univ GLor shellOne).symm))).trans
      (MulAction.orbitEquivQuotientStabilizer GLor shellOne))

end Task11
