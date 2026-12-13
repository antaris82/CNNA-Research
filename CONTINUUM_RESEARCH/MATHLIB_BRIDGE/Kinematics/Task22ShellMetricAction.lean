import Kinematics.CompatibilityImports
import Kinematics.Task21Final

/-!
# Task 22, §§3–5 : the two Lean shell carriers, and the `G_L` action on both of them

## §3 — audit of the two carriers

Before Task 22 the unit future shell `𝓗 = Task10.Shell ⊆ 𝒮 = Task9.Spin` is present in the
repository under **exactly two** presentations:

* `↥Task10.Shell` — the *subtype* of the finite-dimensional real carrier
  `𝒮 = ℝ × (Fin 3 → ℝ)`.  Its topology is the canonical subtype topology of the canonical
  norm topology of `𝒮` (`Task11.Topology`: `Prod.normedAddCommGroup` over
  `Real.normedAddCommGroup` and `Pi.normedAddCommGroup`).  This is the carrier of the
  Task-11 smooth structure (`Task11.shellChartedSpace`, `Task11.shell_isManifold`) and of
  the `G_L`-action (`Task11.shellSMul`).
* `Task21.ShellSpace` — the structure `⟨pt, pt_mem⟩` introduced in Task 21 precisely so
  that the `MetricSpace` instance for `δ(x,y) = arcosh B(x,y)` does not overwrite the
  ambient subtype metric.  Its topology is the metric topology of `δ`.

Both have the *same underlying points* (a shell point of `𝒮`), and §3 below records the two
identity maps and the two round-trip identities.  No third representation is introduced.

## §4 — `δ` is `G_L`-invariant

`Task10.GLor_BS` gives `B(Lx,Ly) = B(x,y)` for every `L ∈ G_L`, whence
`δ(Lx,Ly) = δ(x,y)` and the induced map on `Task21.ShellSpace` is an isometry equivalence.

## §5 — a fixed `L ∈ G_L` is an ambient homeomorphism

A fixed `L` is a linear equivalence of a finite-dimensional real space, hence continuous
with continuous inverse (`LinearMap.continuous_of_finiteDimensional`), and it maps the
shell onto the shell (`Task10.GLor_shell`).  No Lie-group structure and no continuity in
`L` is used or claimed.
-/

noncomputable section

namespace Task22

open Task9 Task10 Task11 Task21

/-! ## §3 : the two carriers and the identity maps between them -/

/-- The ambient (Task-11) presentation of the shell: the subtype of the carrier. -/
abbrev ShellAmb : Type := ↥Task10.Shell

/-- The metric (Task-21) presentation of the shell, carrying the `δ`-metric. -/
abbrev ShellMet : Type := Task21.ShellSpace

/-- **§3.**  From the `δ`-metric carrier to the ambient subtype; the identity on points. -/
def toAmbientShell (p : ShellMet) : ShellAmb := ⟨p.pt, p.pt_mem⟩

/-- **§3.**  From the ambient subtype to the `δ`-metric carrier; the identity on points. -/
def toMetricShell (x : ShellAmb) : ShellMet := ⟨(x : Spin), x.2⟩

@[simp] theorem toAmbientShell_coe (p : ShellMet) :
    ((toAmbientShell p : ShellAmb) : Spin) = p.pt := rfl

@[simp] theorem toMetricShell_pt (x : ShellAmb) : (toMetricShell x).pt = (x : Spin) := rfl

/-- **§3.**  `toAmbientShell ∘ toMetricShell = id`. -/
theorem toAmbient_comp_toMetric : toAmbientShell ∘ toMetricShell = id := by
  funext x; exact Subtype.ext rfl

/-- **§3.**  `toMetricShell ∘ toAmbientShell = id`. -/
theorem toMetric_comp_toAmbient : toMetricShell ∘ toAmbientShell = id := by
  funext p; exact ShellSpace.eq_of_pt rfl

/-- **§3 (packaged).**  The two carriers are the same set of points. -/
def shellCarrierEquiv : ShellMet ≃ ShellAmb where
  toFun := toAmbientShell
  invFun := toMetricShell
  left_inv _ := ShellSpace.eq_of_pt rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem shellCarrierEquiv_apply (p : ShellMet) :
    ((shellCarrierEquiv p : ShellAmb) : Spin) = p.pt := rfl

@[simp] theorem shellCarrierEquiv_symm_pt (x : ShellAmb) :
    (shellCarrierEquiv.symm x).pt = (x : Spin) := rfl

/-- The `δ`-distance of the metric carrier, spelled out. -/
theorem dist_shellMet (p q : ShellMet) : dist p q = shellSep p.pt q.pt := rfl

/-- The ambient distance of the subtype carrier is the ambient norm of the difference. -/
theorem dist_shellAmb (x y : ShellAmb) : dist x y = ‖(x : Spin) - (y : Spin)‖ := rfl

/-! ## §4 : `G_L` preserves `δ` -/

/-- **§4.**  `δ` is invariant under every intrinsic Lorentz transformation. -/
theorem shellSep_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y : Spin) :
    shellSep (F x) (F y) = shellSep x y := by
  rw [shellSep, shellSep, GLor_BS hF]

/-- The action of a fixed `L ∈ G_L` on the `δ`-metric carrier. -/
def metricMap {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (p : ShellMet) : ShellMet :=
  ⟨F p.pt, (GLor_shell hF p.pt).1 p.pt_mem⟩

@[simp] theorem metricMap_pt {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (p : ShellMet) :
    (metricMap hF p).pt = F p.pt := rfl

/-- **§4.**  A fixed `L ∈ G_L` acts on the `δ`-metric carrier as an isometry equivalence. -/
def metricIsometry {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) : ShellMet ≃ᵢ ShellMet where
  toFun := metricMap hF
  invFun := metricMap (GLor.inv_mem hF)
  left_inv p := by
    refine ShellSpace.eq_of_pt ?_
    show F.symm (F p.pt) = p.pt
    simp
  right_inv p := by
    refine ShellSpace.eq_of_pt ?_
    show F (F.symm p.pt) = p.pt
    simp
  isometry_toFun p q := by
    show edist (metricMap hF p) (metricMap hF q) = edist p q
    rw [edist_dist, edist_dist, dist_shellMet, dist_shellMet, metricMap_pt, metricMap_pt,
      shellSep_GLor hF]

@[simp] theorem metricIsometry_pt {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (p : ShellMet) :
    (metricIsometry hF p).pt = F p.pt := rfl

/-- **§4.**  Explicitly: the induced map preserves `δ`. -/
theorem dist_metricIsometry {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (p q : ShellMet) :
    dist (metricIsometry hF p) (metricIsometry hF q) = dist p q :=
  (metricIsometry hF).isometry.dist_eq p q

/-! ## §5 : a fixed `L ∈ G_L` is an ambient homeomorphism of the shell -/

/-- Every linear self-equivalence of the finite-dimensional carrier is continuous. -/
theorem continuous_linearEquiv (F : Spin ≃ₗ[ℝ] Spin) : Continuous (F : Spin → Spin) :=
  LinearMap.continuous_of_finiteDimensional (F : Spin →ₗ[ℝ] Spin)

/-- The action of a fixed `L ∈ G_L` on the ambient subtype carrier. -/
def ambientMap {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x : ShellAmb) : ShellAmb :=
  ⟨F (x : Spin), (GLor_shell hF (x : Spin)).1 x.2⟩

@[simp] theorem ambientMap_coe {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x : ShellAmb) :
    ((ambientMap hF x : ShellAmb) : Spin) = F (x : Spin) := rfl

theorem continuous_ambientMap {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) :
    Continuous (ambientMap hF) :=
  Continuous.subtype_mk ((continuous_linearEquiv F).comp continuous_subtype_val) _

/-- **§5.**  A fixed `L ∈ G_L` is a homeomorphism of the ambient shell onto itself. -/
def ambientHomeomorph {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) : ShellAmb ≃ₜ ShellAmb where
  toFun := ambientMap hF
  invFun := ambientMap (GLor.inv_mem hF)
  left_inv x := by
    refine Subtype.ext ?_
    show F.symm (F (x : Spin)) = (x : Spin)
    simp
  right_inv x := by
    refine Subtype.ext ?_
    show F (F.symm (x : Spin)) = (x : Spin)
    simp
  continuous_toFun := continuous_ambientMap hF
  continuous_invFun := continuous_ambientMap (GLor.inv_mem hF)

@[simp] theorem ambientHomeomorph_coe {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x : ShellAmb) :
    ((ambientHomeomorph hF x : ShellAmb) : Spin) = F (x : Spin) := rfl

/-- **§§4–5 (compatibility).**  The two actions are the *same* map on points. -/
theorem metric_ambient_action_agree {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (p : ShellMet) :
    ((toAmbientShell (metricIsometry hF p) : ShellAmb) : Spin)
      = ((ambientHomeomorph hF (toAmbientShell p) : ShellAmb) : Spin) := rfl

end Task22
