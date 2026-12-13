import Kinematics.CompatibilityImports
import Kinematics.Task22ShellBasepointTopology

/-!
# Task 22, §§9–13 : the two topologies of the unit future shell coincide

Both continuity directions are proved, and the identity map is packaged as a
homeomorphism.

## §9 — ambient ⇒ `δ`

`x ↦ B(x,x₀)` is the restriction of a continuous (indeed linear) function of the ambient
carrier, it takes values in `[1,∞)` on the shell (`Task21.BS_ge_one`), and `arcosh` is
continuous on `[1,∞)` (`Real.continuousOn_arcosh`).  Hence
`x ↦ δ(x,x₀) = arcosh B(x,x₀)` is ambient-continuous and vanishes at `x₀`, which is exactly
`ContinuousAt toMetricShell x₀`.

## §10 — `δ` ⇒ ambient

For a **fixed** shell point `z` the function `p ↦ B(z,p)` is `δ`-continuous, because on the
shell `B(z,p) = cosh δ(z,p)` and `p ↦ δ(z,p)` is `1`-Lipschitz for the `δ`-metric.  Taking

* `z = e = 1_𝒮`, which gives the time coordinate `p₀ = B(e,p)`  (§7), and
* `z = tPt i = (√2, e_i)`, a shell point, which gives `B(tPt i, p) = √2 p₀ - p⃗ i`,

all four ambient coordinates of `p` are `δ`-continuous, so `p ↦ p` is continuous from the
`δ`-metric shell into the ambient carrier, hence into the ambient shell subtype.

This is a *global* argument; it does not use the basepoint reduction of §6, but the
basepoint statements themselves are recorded below (`toMetricShell_continuousAt_sOne`,
`toAmbientShell_continuousAt_sOne`) as well as the transport identity of §11
(`shellSep_transport`), which is the reduction that the same proof would use.

## §12–13 — the identification

`Task22.shellMetricHomeomorph : ShellMet ≃ₜ ShellAmb` has the identity as underlying point
map; the two `TopologicalSpace` instances are equal after transport along it
(`Task22.shellAmb_topology_eq_induced`, `Task22.shellMet_topology_eq_induced`), and the
`δ`-balls form a neighbourhood basis for the pre-existing shell topology
(`Task22.deltaBall_nhds_basis`).
-/

noncomputable section

namespace Task22

open Task9 Task10 Task11 Task21 Filter Topology

/-! ## §9 : ambient continuity of the pairing, and direction A -/

/-- The pairing with a fixed carrier vector is ambient-continuous (it is linear). -/
theorem continuous_BS_right (z : Spin) : Continuous fun x : Spin => BS z x := by
  have h : (fun x : Spin => BS z x)
      = fun x : Spin => z.1 * x.1 - (z.2 0 * x.2 0 + z.2 1 * x.2 1 + z.2 2 * x.2 2) := by
    funext x; rw [BS_eq]; rfl
  rw [h]
  fun_prop

/-- `x ↦ δ(x,x₀)` is continuous for the *ambient* topology of the shell subtype. -/
theorem continuous_shellSep_ambient (x₀ : ShellAmb) :
    Continuous fun x : ShellAmb => shellSep (x : Spin) (x₀ : Spin) := by
  have hcont : Continuous fun x : ShellAmb => BS (x : Spin) (x₀ : Spin) := by
    have h : (fun x : ShellAmb => BS (x : Spin) (x₀ : Spin))
        = (fun x : Spin => BS (x₀ : Spin) x) ∘ (fun x : ShellAmb => (x : Spin)) := by
      funext x; exact (BS_symm _ _)
    rw [h]
    exact (continuous_BS_right _).comp continuous_subtype_val
  have hmaps : ∀ x : ShellAmb, BS (x : Spin) (x₀ : Spin) ∈ Set.Ici (1 : ℝ) :=
    fun x => BS_ge_one x.2 x₀.2
  exact Real.continuousOn_arcosh.comp_continuous hcont hmaps

/-- **§9 (direction A).**  The identity map from the ambient shell to the `δ`-metric shell
is continuous: ambient convergence implies `δ`-convergence. -/
theorem continuous_toMetricShell : Continuous (toMetricShell : ShellAmb → ShellMet) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine (tendsto_iff_dist_tendsto_zero).2 ?_
  have hc := (continuous_shellSep_ambient x₀).tendsto x₀
  have hzero : shellSep (x₀ : Spin) (x₀ : Spin) = 0 := shellSep_self x₀.2
  rw [hzero] at hc
  exact hc

/-- **§9 (basepoint case).**  The special case of direction A at `e`. -/
theorem toMetricShell_continuousAt_sOne :
    ContinuousAt (toMetricShell : ShellAmb → ShellMet) ⟨sOne, one_mem_shell⟩ :=
  continuous_toMetricShell.continuousAt

/-! ## §10 : `δ`-continuity of the pairing with a fixed shell point, and direction B -/

/-- For a fixed shell point `z`, the map `p ↦ B(z,p)` is continuous for the `δ`-metric,
because it equals `cosh` of the `δ`-distance to `z`. -/
theorem continuous_BS_shellMet {z : Spin} (hz : z ∈ Shell) :
    Continuous fun p : ShellMet => BS z p.pt := by
  have h : (fun p : ShellMet => BS z p.pt)
      = fun p : ShellMet => Real.cosh (dist (⟨z, hz⟩ : ShellMet) p) := by
    funext p
    rw [dist_shellMet]
    exact (cosh_shellSep hz p.pt_mem).symm
  rw [h]
  exact Real.continuous_cosh.comp (continuous_const.dist continuous_id)

/-- The three test shell points used to read off the spatial coordinates. -/
def tPt (i : Fin 3) : Spin := (Real.sqrt 2, evec i)

theorem sip_evec_left (i : Fin 3) (v : Fin 3 → ℝ) : sip (evec i) v = v i := by
  fin_cases i <;> simp [sip, evec]

theorem tPt_mem (i : Fin 3) : tPt i ∈ Shell := by
  rw [mem_shell_iff]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨Real.sqrt_pos.2 (by norm_num), ?_⟩
  show Real.sqrt 2 ^ 2 - sip (evec i) (evec i) = 1
  rw [h2, sip_evec]
  norm_num

/-- **§10 (coordinate formula).**  `B(tPt i, y) = √2 y₀ - y⃗ i`. -/
theorem BS_tPt (i : Fin 3) (y : Spin) : BS (tPt i) y = Real.sqrt 2 * y.1 - y.2 i := by
  rw [BS_eq]
  show Real.sqrt 2 * y.1 - sip (evec i) y.2 = _
  rw [sip_evec_left]

/-- **§10 (main).**  The underlying point map of the `δ`-metric shell is continuous into
the ambient carrier. -/
theorem continuous_shellMet_pt : Continuous fun p : ShellMet => p.pt := by
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hfst : Continuous fun p : ShellMet => p.pt.1 := by
    have h : (fun p : ShellMet => p.pt.1) = fun p : ShellMet => BS sOne p.pt := by
      funext p; rw [BS_sOne_left]
    rw [h]
    exact continuous_BS_shellMet one_mem_shell
  have hsnd : Continuous fun p : ShellMet => p.pt.2 := by
    refine continuous_pi fun i => ?_
    have h : (fun p : ShellMet => p.pt.2 i)
        = fun p : ShellMet => Real.sqrt 2 * p.pt.1 - BS (tPt i) p.pt := by
      funext p; rw [BS_tPt]; ring
    rw [h]
    exact (continuous_const.mul hfst).sub (continuous_BS_shellMet (tPt_mem i))
  exact hfst.prodMk hsnd

/-- **§10 (direction B).**  The identity map from the `δ`-metric shell to the ambient shell
is continuous: `δ`-convergence implies ambient convergence. -/
theorem continuous_toAmbientShell : Continuous (toAmbientShell : ShellMet → ShellAmb) :=
  Continuous.subtype_mk continuous_shellMet_pt _

/-- **§10 (basepoint case).**  The special case of direction B at `e`. -/
theorem toAmbientShell_continuousAt_sOne :
    ContinuousAt (toAmbientShell : ShellMet → ShellAmb) ⟨sOne, one_mem_shell⟩ :=
  continuous_toAmbientShell.continuousAt

/-! ## §11 : the transport identity from the basepoint to an arbitrary shell point -/

/-- **§11.**  For `L ∈ G_L` with `Lx = e`, the `δ`-distance to `x` is the `δ`-distance of
the transported point to the basepoint.  Together with §§4–5 this is the reduction of the
comparison at `x` to the comparison at `e`. -/
theorem shellSep_transport {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) {x : Spin}
    (hx : F x = sOne) (y : Spin) : shellSep x y = shellSep sOne (F y) := by
  rw [← shellSep_GLor hF x y, hx]

/-- **§11.**  Every shell point can be moved to the basepoint by an element of `G_L`
(Task-11 transitivity), so the transport identity always applies. -/
theorem exists_transport_to_sOne {x : Spin} (hx : x ∈ Shell) :
    ∃ F : Spin ≃ₗ[ℝ] Spin, F ∈ GLor ∧ F x = sOne ∧
      ∀ y : Spin, shellSep x y = shellSep sOne (F y) := by
  obtain ⟨F, hF, hFx⟩ := shell_transitiveI hx one_mem_shell
  exact ⟨F, hF, hFx, fun y => shellSep_transport hF hFx y⟩

/-! ## §12 : the identity homeomorphism -/

/-- **§12 (main theorem).**  The identity map between the `δ`-metric presentation of the
unit future shell and the ambient (Task-11) presentation is a homeomorphism. -/
def shellMetricHomeomorph : ShellMet ≃ₜ ShellAmb where
  toEquiv := shellCarrierEquiv
  continuous_toFun := continuous_toAmbientShell
  continuous_invFun := continuous_toMetricShell

@[simp] theorem shellMetricHomeomorph_apply (p : ShellMet) :
    ((shellMetricHomeomorph p : ShellAmb) : Spin) = p.pt := rfl

@[simp] theorem shellMetricHomeomorph_symm_pt (x : ShellAmb) :
    (shellMetricHomeomorph.symm x).pt = (x : Spin) := rfl

theorem shellMetricHomeomorph_toMetricShell (x : ShellAmb) :
    shellMetricHomeomorph (toMetricShell x) = x := Subtype.ext rfl

/-- **§12 (topology equality, ambient side).**  The pre-existing shell topology is exactly
the topology pulled back along the identity from the `δ`-metric topology. -/
theorem shellAmb_topology_eq_induced :
    (inferInstance : TopologicalSpace ShellAmb)
      = TopologicalSpace.induced (toMetricShell : ShellAmb → ShellMet) inferInstance :=
  shellMetricHomeomorph.symm.isInducing.eq_induced

/-- **§12 (topology equality, metric side).**  The `δ`-metric topology is exactly the
topology pulled back along the identity from the pre-existing shell topology. -/
theorem shellMet_topology_eq_induced :
    (inferInstance : TopologicalSpace ShellMet)
      = TopologicalSpace.induced (toAmbientShell : ShellMet → ShellAmb) inferInstance :=
  shellMetricHomeomorph.isInducing.eq_induced

/-! ## §13 : the `δ`-balls are a neighbourhood basis of the existing shell topology -/

/-- The `δ`-ball of radius `r` around a point of the ambient shell, as a subset of the
ambient shell. -/
def deltaBall (x : ShellAmb) (r : ℝ) : Set ShellAmb :=
  {y : ShellAmb | shellSep (x : Spin) (y : Spin) < r}

theorem deltaBall_eq_preimage (x : ShellAmb) (r : ℝ) :
    deltaBall x r = toMetricShell ⁻¹' Metric.ball (toMetricShell x) r := by
  ext y
  simp only [deltaBall, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_shellMet]
  rw [shellSep_comm]
  rfl

/-- **§13 (`δ_BALLS_GENERATE_SHELL_TOPOLOGY`).**  For every shell point the `δ`-balls form
a neighbourhood basis of the *already existing* shell topology. -/
theorem deltaBall_nhds_basis (x : ShellAmb) :
    (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (deltaBall x) := by
  have hcomap : 𝓝 x = comap (toMetricShell : ShellAmb → ShellMet) (𝓝 (toMetricShell x)) := by
    exact shellMetricHomeomorph.symm.isInducing.nhds_eq_comap x
  rw [hcomap]
  have hb := (Metric.nhds_basis_ball (x := toMetricShell x)).comap
    (toMetricShell : ShellAmb → ShellMet)
  refine hb.to_hasBasis (fun r hr => ⟨r, hr, ?_⟩) (fun r hr => ⟨r, hr, ?_⟩)
  · rw [deltaBall_eq_preimage]
  · rw [deltaBall_eq_preimage]

/-- **§13 (open form).**  `δ`-balls are open in the pre-existing shell topology. -/
theorem isOpen_deltaBall (x : ShellAmb) (r : ℝ) : IsOpen (deltaBall x r) := by
  rw [deltaBall_eq_preimage]
  exact Metric.isOpen_ball.preimage continuous_toMetricShell

end Task22
