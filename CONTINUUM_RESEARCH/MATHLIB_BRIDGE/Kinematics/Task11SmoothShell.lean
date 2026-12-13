import Kinematics.CompatibilityImports
import Kinematics.Task10Hyperbolic
import Kinematics.Task11Topology

/-!
# Task 11, Phase II, obligation C3 : the unit future shell as a smooth manifold

Two independent routes are carried out.

## 1. The regular-level-set data (intrinsic, exactly as requested)

* `Task11.BSclm x` — the continuous linear functional `v ↦ B(x,v)`;
* `Task11.hasFDerivAt_NS : HasFDerivAt N (2 • B(x,·)) x` — the intrinsic differential
  `dN_x(v) = 2 B(x,v)`;
* `Task11.dN_ne_zero_of_mem_shell` — on `𝓗` one has `x ≠ 0` and, by nondegeneracy of `B`,
  `dN_x ≠ 0`, so `1` is a regular value of `N` along `𝓗`.

## 2. The global chart (this is what actually produces the manifold)

The map `v ↦ (√(1 + ⟪v,v⟫), v)` is a homeomorphism `ℝ³ ≃ₜ 𝓗` whose inverse is the
projection to the spatial part.  A single global chart makes `𝓗` a charted space over
`ℝ³`, and the transition maps are trivial, so `𝓗` is a smooth three-dimensional manifold:
`Task11.shell_isManifold`.

Status: `DERIVED_FROM_FINITE_DIMENSIONAL_REAL_STRUCTURE`.  No new topology, no new atlas
and no metric is introduced; only the canonical instances of `𝒮` and the subspace topology
of `𝓗 ⊆ 𝒮` are used.
-/

noncomputable section

namespace Task11

open Task9 Task10

/-! ## C3.1 : the intrinsic differential of `N` -/

/-- The intrinsic linear functional `v ↦ B(x,v)`. -/
def BSlm (x : Spin) : Spin →ₗ[ℝ] ℝ where
  toFun y := BS x y
  map_add' y z := BS_add_right x y z
  map_smul' r y := by
    simpa using BS_smul_right r x y

@[simp] theorem BSlm_apply (x y : Spin) : BSlm x y = BS x y := rfl

/-- The same functional, continuous for the canonical topology (automatic in finite
dimension). -/
def BSclm (x : Spin) : Spin →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (BSlm x)

@[simp] theorem BSclm_apply (x y : Spin) : BSclm x y = BS x y := rfl

/-- The four coordinate functionals of the intrinsic frame, as continuous linear maps. -/
def coordCLM (i : Fin 4) : Spin →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((coordEquiv.toContinuousLinearEquiv : Spin ≃L[ℝ] (Fin 4 → ℝ)) : Spin →L[ℝ] (Fin 4 → ℝ))

@[simp] theorem coordCLM_apply (i : Fin 4) (x : Spin) : coordCLM i x = coordFun x i := rfl

theorem NS_eq_coord (x : Spin) :
    NS x = (coordCLM 0 x) ^ 2 - (coordCLM 1 x) ^ 2 - (coordCLM 2 x) ^ 2
      - (coordCLM 3 x) ^ 2 := by
  show x.1 ^ 2 - sip x.2 x.2 = _
  simp [sip, coordFun]
  ring

/-- **C3 (intrinsic differential).**  `dN_x(v) = 2 B(x,v)`. -/
theorem hasFDerivAt_NS (x : Spin) : HasFDerivAt NS ((2 : ℝ) • BSclm x) x := by
  have h : ∀ i : Fin 4, HasFDerivAt (fun y : Spin => (coordCLM i y) ^ 2)
      ((2 * coordCLM i x) • coordCLM i) x := by
    intro i
    have := ((coordCLM i).hasFDerivAt (x := x)).pow 2
    simpa [mul_comm] using this
  have hsum : HasFDerivAt
      (fun y : Spin => (coordCLM 0 y) ^ 2 - (coordCLM 1 y) ^ 2 - (coordCLM 2 y) ^ 2
        - (coordCLM 3 y) ^ 2)
      ((2 * coordCLM 0 x) • coordCLM 0 - (2 * coordCLM 1 x) • coordCLM 1
        - (2 * coordCLM 2 x) • coordCLM 2 - (2 * coordCLM 3 x) • coordCLM 3) x :=
    (((h 0).sub (h 1)).sub (h 2)).sub (h 3)
  have hfun : NS = fun y : Spin => (coordCLM 0 y) ^ 2 - (coordCLM 1 y) ^ 2
      - (coordCLM 2 y) ^ 2 - (coordCLM 3 y) ^ 2 := by
    funext y; exact NS_eq_coord y
  have hder : ((2 * coordCLM 0 x) • coordCLM 0 - (2 * coordCLM 1 x) • coordCLM 1
      - (2 * coordCLM 2 x) • coordCLM 2 - (2 * coordCLM 3 x) • coordCLM 3)
      = (2 : ℝ) • BSclm x := by
    refine ContinuousLinearMap.ext fun y => ?_
    show 2 * x.1 * y.1 - 2 * x.2 0 * y.2 0 - 2 * x.2 1 * y.2 1 - 2 * x.2 2 * y.2 2
      = 2 * BS x y
    rw [BS_eq, sip]
    ring
  rw [hfun, ← hder]
  exact hsum

/-- **C3 (regularity).**  At a shell point the differential of `N` is nonzero: `1` is a
regular value of `N` along `𝓗`.  Uses only `x ≠ 0` and nondegeneracy of `B`. -/
theorem dN_ne_zero_of_mem_shell {x : Spin} (hx : x ∈ Shell) : (2 : ℝ) • BSclm x ≠ 0 := by
  intro h
  have hB : ∀ y, BS x y = 0 := by
    intro y
    have := congrArg (fun T : Spin →L[ℝ] ℝ => T y) h
    simp only [smul_apply, BSclm_apply, zero_apply,
      smul_eq_mul] at this
    linarith
  have hx0 : x = 0 := BS_nondegenerate hB
  have hpos := shell_fst_pos hx
  rw [hx0] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-! ## C3.2 : the global chart -/

/-- The shell point over a spatial vector. -/
def shellPt (v : Fin 3 → ℝ) : Spin := (Real.sqrt (1 + sip v v), v)

theorem shellPt_mem (v : Fin 3 → ℝ) : shellPt v ∈ Shell := by
  have hq : (0:ℝ) ≤ 1 + sip v v := by linarith [sip_self_nonneg v]
  rw [mem_shell_iff]
  constructor
  · show 0 < Real.sqrt (1 + sip v v)
    exact Real.sqrt_pos.2 (by linarith [sip_self_nonneg v])
  · show Real.sqrt (1 + sip v v) ^ 2 - sip v v = 1
    rw [Real.sq_sqrt hq]; ring

theorem shell_fst_eq {x : Spin} (hx : x ∈ Shell) : x.1 = Real.sqrt (1 + sip x.2 x.2) := by
  rw [mem_shell_iff] at hx
  obtain ⟨hpos, hnorm⟩ := hx
  have : (1 : ℝ) + sip x.2 x.2 = x.1 ^ 2 := by linarith
  rw [this, Real.sqrt_sq hpos.le]

/-- **C3 (global chart).**  The spatial projection is a bijection from the shell to `ℝ³`. -/
def shellEquiv : ↥Shell ≃ (Fin 3 → ℝ) where
  toFun x := (x : Spin).2
  invFun v := ⟨shellPt v, shellPt_mem v⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact (shell_fst_eq x.2).symm
    · rfl
  right_inv v := rfl

theorem continuous_sip_self : Continuous fun v : Fin 3 → ℝ => sip v v := by
  unfold sip
  fun_prop

theorem continuous_shellPt : Continuous shellPt := by
  apply Continuous.prodMk
  · exact Real.continuous_sqrt.comp (continuous_const.add continuous_sip_self)
  · exact continuous_id

/-- **C3 (global chart, topological).**  The shell with its subspace topology is
homeomorphic to `ℝ³`. -/
def shellHomeomorph : ↥Shell ≃ₜ (Fin 3 → ℝ) where
  toEquiv := shellEquiv
  continuous_toFun := by
    exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    exact Continuous.subtype_mk continuous_shellPt _

instance : Nonempty (↥Shell) := ⟨⟨sOne, one_mem_shell⟩⟩

/-- The single-chart charted-space structure on the shell. -/
instance shellChartedSpace : ChartedSpace (Fin 3 → ℝ) (↥Shell) :=
  shellHomeomorph.isOpenEmbedding.singletonChartedSpace

/-- **C3 (main).**  The unit future shell is a smooth manifold modelled on `ℝ³`.  No new
topology, atlas or metric was introduced: the chart is the intrinsic spatial projection and
the structure is the canonical one of the ambient finite-dimensional real space. -/
theorem shell_isManifold :
    IsManifold (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ⊤ (↥Shell) :=
  shellHomeomorph.isOpenEmbedding.isManifold_singleton

/-- **C3.**  The manifold dimension of the shell is three. -/
theorem shell_model_finrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 :=
  Module.finrank_fin_fun ℝ

end Task11
