import Kinematics.CompatibilityImports
import Kinematics.Task25GLorCayley
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Task 25, Part 3 : the intrinsic smooth (Lie group) structure on `G_L`

The charts are built from the intrinsic Cayley transform of Part 2: the chart at `1` sends a
group element `u` to the intrinsic `B_𝒮`-skew element `icay u = (u-1)(u+1)⁻¹`, and the charts
at other points are obtained by left translation.  No standard comparison object, no matrix
realization and no closed-subgroup theorem is used.
-/

noncomputable section

open Task9

namespace Task25

/-- The ambient value of an element of the intrinsic Lorentz group. -/
abbrev glv (u : GLc) : EndS := ((u : EndSˣ) : EndS)

/-! ## Ambient smoothness of the Cayley maps -/

theorem contDiffAt_cayE {A : EndS} (h : IsUnit (1 - A)) : ContDiffAt ℝ ⊤ cayE A := by
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiffAt ℝ ⊤ (fun B : EndS => (1 : EndS) - B) A := contDiffAt_const.sub contDiffAt_id
  have h2 : ContDiffAt ℝ ⊤ Ring.inverse ((1 : EndS) - A) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  have h3 : ContDiffAt ℝ ⊤ (fun B : EndS => Ring.inverse ((1 : EndS) - B)) A :=
    ContDiffAt.comp (g := Ring.inverse) (f := fun B : EndS => (1 : EndS) - B) A h2 h1
  exact h3.mul (contDiffAt_const.add contDiffAt_id)

theorem contDiffAt_icayE {X : EndS} (h : IsUnit (X + 1)) : ContDiffAt ℝ ⊤ icayE X := by
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiffAt ℝ ⊤ (fun B : EndS => B + 1) X := contDiffAt_id.add contDiffAt_const
  have h2 : ContDiffAt ℝ ⊤ Ring.inverse (X + 1) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  have h3 : ContDiffAt ℝ ⊤ (fun B : EndS => Ring.inverse (B + 1)) X :=
    ContDiffAt.comp (g := Ring.inverse) (f := fun B : EndS => B + 1) X h2 h1
  exact (contDiffAt_id.sub contDiffAt_const).mul h3

theorem continuousAt_icayE {X : EndS} (h : IsUnit (X + 1)) : ContinuousAt icayE X :=
  (contDiffAt_icayE h).continuousAt

theorem continuousAt_cayE {A : EndS} (h : IsUnit (1 - A)) : ContinuousAt cayE A :=
  (contDiffAt_cayE h).continuousAt

/-! ## The Cayley chart domain -/

/-- The ambient Cayley chart domain: elements `X` with `X + 1` invertible whose inverse Cayley
transform is small. -/
def cayDom : Set EndS := {X : EndS | IsUnit (X + 1) ∧ ‖icayE X‖ < 1}

theorem isOpen_cayDom : IsOpen cayDom := by
  rw [isOpen_iff_mem_nhds]
  rintro X ⟨hu, hn⟩
  have hopen : IsOpen {Y : EndS | IsUnit (Y + 1)} :=
    Units.isOpen.preimage (continuous_id.add continuous_const)
  have h1 : {Y : EndS | IsUnit (Y + 1)} ∈ nhds X := hopen.mem_nhds hu
  have h2 : {Y : EndS | ‖icayE Y‖ < 1} ∈ nhds X := by
    have hc : ContinuousAt (fun Y : EndS => ‖icayE Y‖) X :=
      continuous_norm.continuousAt.comp (continuousAt_icayE hu)
    exact hc (Iio_mem_nhds hn)
  exact Filter.inter_mem h1 h2

/-- The source of the Cayley chart at `1`, as a subset of the intrinsic group. -/
def chartOneSource : Set GLc := {u : GLc | glv u ∈ cayDom}

/-- The target of the Cayley chart at `1`: the open unit ball of the intrinsic skew algebra. -/
def chartOneTarget : Set ↥glAlg := {A : ↥glAlg | ‖(A : EndS)‖ < 1}

theorem isOpen_chartOneTarget : IsOpen chartOneTarget := by
  change IsOpen {A : ↑glAlg | ‖(A : EndS)‖ < (1 : ℝ)}
  exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

/-- The inclusion `G_L → EndS` is an inducing map, so the topology of `G_L` is the one
inherited from the ambient algebra. -/
theorem isInducing_glv : Topology.IsInducing (fun u : GLc => glv u) :=
  Units.isOpenEmbedding_val.isInducing.comp Topology.IsInducing.subtypeVal

theorem isOpen_chartOneSource : IsOpen chartOneSource :=
  isOpen_cayDom.preimage continuous_glVal

/-- The Cayley transform of a small skew element, as an element of the intrinsic group. -/
def cayGL (A : ↥glAlg) (h : ‖(A : EndS)‖ < 1) : GLc :=
  ⟨cayUnit (A : EndS) h, cayUnit_mem_GLU A.2 h⟩

theorem glv_cayGL (A : ↥glAlg) (h : ‖(A : EndS)‖ < 1) : glv (cayGL A h) = cayE (A : EndS) :=
  cayUnit_val (A : EndS) h

/-- The (total) inverse Cayley chart map, with junk value `1` outside the unit ball. -/
def cayGLtot (A : ↥glAlg) : GLc :=
  if h : ‖(A : EndS)‖ < 1 then cayGL A h else 1

theorem cayGLtot_of (A : ↥glAlg) (h : ‖(A : EndS)‖ < 1) : cayGLtot A = cayGL A h := dite_eq_left h

theorem glv_cayGLtot (A : ↥glAlg) (h : ‖(A : EndS)‖ < 1) : glv (cayGLtot A) = cayE (A : EndS) := by
  rw [cayGLtot_of A h, glv_cayGL]

/-- The coercion of the chart value of `u`. -/
theorem coe_chartOne_apply {u : GLc} (hu : u ∈ chartOneSource) :
    ((projGlie (icayE (glv u)) : ↑glAlg) : EndS) = icayE (glv u) :=
  projGlie_of_mem (icay_mem_glAlg u.2 hu.1)

/-! ## The Cayley chart at the identity -/

/-- **The intrinsic Cayley chart at `1`.**  It is a homeomorphism between an open neighbourhood
of `1` in `G_L` and the open unit ball of the intrinsic skew algebra `glAlg`. -/
def chartOne : OpenPartialHomeomorph GLc ↑glAlg where
  toFun u := projGlie (icayE (glv u))
  invFun := cayGLtot
  source := chartOneSource
  target := chartOneTarget
  map_source' := by
    intro u hu
    show ‖((projGlie (icayE (glv u)) : ↑glAlg) : EndS)‖ < 1
    rw [coe_chartOne_apply hu]
    exact hu.2
  map_target' := by
    intro A hA
    have hA' : ‖(A : EndS)‖ < 1 := hA
    show glv (cayGLtot A) ∈ cayDom
    rw [glv_cayGLtot A hA']
    exact ⟨isUnit_one_add_cay hA', by rw [icay_cay hA']; exact hA'⟩
  left_inv' := by
    intro u hu
    have hcoe : ((projGlie (icayE (glv u)) : ↑glAlg) : EndS) = icayE (glv u) :=
      coe_chartOne_apply hu
    have hlt : ‖((projGlie (icayE (glv u)) : ↑glAlg) : EndS)‖ < 1 := by rw [hcoe]; exact hu.2
    refine Subtype.ext (Units.ext ?_)
    show glv (cayGLtot (projGlie (icayE (glv u)))) = glv u
    rw [glv_cayGLtot _ hlt, hcoe, cay_icay hu.1]
  right_inv' := by
    intro A hA
    have hA' : ‖(A : EndS)‖ < 1 := hA
    refine Subtype.ext ?_
    show ((projGlie (icayE (glv (cayGLtot A))) : ↑glAlg) : EndS) = (A : EndS)
    rw [glv_cayGLtot A hA', icay_cay hA']
    exact projGlie_of_mem A.2
  open_source := isOpen_chartOneSource
  open_target := isOpen_chartOneTarget
  continuousOn_toFun := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun v : GLc => glv v) u := continuous_glVal.continuousAt
    have h2 : ContinuousAt icayE (glv u) := continuousAt_icayE hu.1
    have h3 : ContinuousAt (fun v : GLc => icayE (glv v)) u :=
      ContinuousAt.comp (g := icayE) (f := fun v : GLc => glv v) h2 h1
    exact ContinuousAt.comp (g := fun B : EndS => projGlie B)
      (f := fun v : GLc => icayE (glv v)) projGlie.continuous.continuousAt h3
  continuousOn_invFun := by
    intro A hA
    have hA' : ‖(A : EndS)‖ < 1 := hA
    rw [isInducing_glv.continuousWithinAt_iff]
    have hbase : ContinuousWithinAt (fun B : ↑glAlg => cayE (B : EndS)) chartOneTarget A := by
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun B : ↑glAlg => (B : EndS)) A := continuous_subtype_val.continuousAt
      have h2 : ContinuousAt cayE ((A : EndS)) :=
        continuousAt_cayE ⟨oneSubU (A : EndS) hA', rfl⟩
      exact ContinuousAt.comp (g := cayE) (f := fun B : ↑glAlg => (B : EndS)) h2 h1
    exact hbase.congr (fun B hB => glv_cayGLtot B hB) (glv_cayGLtot A hA')

@[simp] theorem chartOne_apply (u : GLc) : chartOne u = projGlie (icayE (glv u)) := rfl

@[simp] theorem chartOne_symm_apply (A : ↑glAlg) : chartOne.symm A = cayGLtot A := rfl

@[simp] theorem chartOne_source_eq : chartOne.source = chartOneSource := rfl

@[simp] theorem chartOne_target_eq : chartOne.target = chartOneTarget := rfl

theorem icayE_one : icayE (1 : EndS) = 0 := by rw [icayE, sub_self, zero_mul]

theorem one_mem_chartOneSource : (1 : GLc) ∈ chartOneSource := by
  have hone : glv (1 : GLc) = 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hone]
    exact ⟨smulUnit 2 (by norm_num) 1, by
      show (2 : ℝ) • ((1 : EndSˣ) : EndS) = 1 + 1
      rw [Units.val_one, two_smul]⟩
  · rw [hone, icayE_one, norm_zero]
    exact one_pos

/-! ## The translated Cayley charts and the charted-space structure -/

/-- The Cayley chart at an arbitrary point `g`, obtained by left translation. -/
def chartGL (g : GLc) : OpenPartialHomeomorph GLc ↑glAlg :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans chartOne

@[simp] theorem chartGL_apply (g u : GLc) :
    chartGL g u = projGlie (icayE (glv (g⁻¹ * u))) := rfl

@[simp] theorem chartGL_symm_apply (g : GLc) (A : ↑glAlg) :
    (chartGL g).symm A = g * cayGLtot A := by
  show (g⁻¹)⁻¹ * cayGLtot A = g * cayGLtot A
  rw [inv_inv]

@[simp] theorem chartGL_source (g : GLc) :
    (chartGL g).source = {u : GLc | g⁻¹ * u ∈ chartOneSource} := by
  simp [chartGL]
  rfl

@[simp] theorem chartGL_target (g : GLc) : (chartGL g).target = chartOneTarget := by
  simp [chartGL]

/-- **The intrinsic charted-space structure on `G_L`**, modelled on the intrinsic skew
algebra `glAlg`. -/
instance chartedSpaceGLc : ChartedSpace ↑glAlg GLc where
  atlas := Set.range chartGL
  chartAt := chartGL
  mem_chart_source g := by
    rw [chartGL_source]
    show g⁻¹ * g ∈ chartOneSource
    rw [inv_mul_cancel]
    exact one_mem_chartOneSource
  chart_mem_atlas g := ⟨g, rfl⟩

/-! ## The intrinsic smooth structure -/

theorem glv_mul (u v : GLc) : glv (u * v) = glv u * glv v := rfl

/-- The inclusion of the intrinsic skew algebra into the ambient algebra is smooth. -/
theorem contDiff_glAlg_incl : ContDiff ℝ ⊤ (fun B : ↑glAlg => (B : EndS)) := by
  have hb : IsBoundedLinearMap ℝ (fun B : ↑glAlg => (B : EndS)) :=
    { map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl,
      bound := ⟨1, one_pos, fun x => by simp⟩ }
  exact hb.contDiff

/-- The intrinsic skew projection is smooth. -/
theorem contDiff_projGlie : ContDiff ℝ ⊤ (fun X : EndS => (projGlie X : ↑glAlg)) := by
  have hb : IsBoundedLinearMap ℝ (fun X : EndS => (projGlie X : ↑glAlg)) :=
    { map_add := fun x y => by rw [map_add]
      map_smul := fun c x => by rw [map_smul]
      bound := ⟨1 + ‖adjL‖, by positivity, fun X => by
        have h1 : ‖(projGlie X : ↑glAlg)‖ = ‖((projGlie X : ↑glAlg) : EndS)‖ :=
          (Submodule.norm_coe _).symm
        have h2 : ‖adj X‖ ≤ ‖adjL‖ * ‖X‖ := by simpa using adjL.le_opNorm X
        have h3 : ‖X - adj X‖ ≤ ‖X‖ + ‖adj X‖ := norm_sub_le _ _
        have h4 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
        rw [h1, projGlie_apply, norm_smul, h4]
        nlinarith [norm_nonneg X, norm_nonneg (adj X), norm_nonneg (X - adj X)]⟩ }
  exact hb.contDiff

/-- Ambient smoothness of the transition formula `A ↦ proj (icay (c · cay A))`. -/
theorem contDiffAt_cayComp (c : EndS) {A : ↑glAlg} (h1 : ‖(A : EndS)‖ < 1)
    (h2 : IsUnit (c * cayE (A : EndS) + 1)) :
    ContDiffAt ℝ ⊤ (fun B : ↑glAlg => projGlie (icayE (c * cayE (B : EndS)))) A := by
  have hincl : ContDiffAt ℝ ⊤ (fun B : ↑glAlg => (B : EndS)) A := contDiff_glAlg_incl.contDiffAt
  have hcay : ContDiffAt ℝ ⊤ cayE (A : EndS) := contDiffAt_cayE ⟨oneSubU _ h1, rfl⟩
  have h3 : ContDiffAt ℝ ⊤ (fun B : ↑glAlg => cayE (B : EndS)) A :=
    ContDiffAt.comp (g := cayE) (f := fun B : ↑glAlg => (B : EndS)) A hcay hincl
  have h4 : ContDiffAt ℝ ⊤ (fun B : ↑glAlg => c * cayE (B : EndS)) A := contDiffAt_const.mul h3
  have h5 : ContDiffAt ℝ ⊤ icayE (c * cayE (A : EndS)) := contDiffAt_icayE h2
  have h6 : ContDiffAt ℝ ⊤ (fun B : ↑glAlg => icayE (c * cayE (B : EndS))) A :=
    ContDiffAt.comp (g := icayE) (f := fun B : ↑glAlg => c * cayE (B : EndS)) A h5 h4
  exact ContDiffAt.comp (g := fun X : EndS => (projGlie X : ↑glAlg))
    (f := fun B : ↑glAlg => icayE (c * cayE (B : EndS))) A contDiff_projGlie.contDiffAt h6

/-- **The transition maps of the intrinsic Cayley atlas are smooth.** -/
theorem contDiffOn_transitionGL (g h : GLc) :
    ContDiffOn ℝ ⊤ (↑((chartGL g).symm.trans (chartGL h)))
      ((chartGL g).symm.trans (chartGL h)).source := by
  intro A hA
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hA
  obtain ⟨hA1, hA2⟩ := hA
  have hball : ‖(A : EndS)‖ < 1 := by
    have : A ∈ chartOneTarget := by rw [← chartGL_target g]; exact hA1
    exact this
  have hmem : h⁻¹ * (g * cayGLtot A) ∈ chartOneSource := by
    have : (chartGL g).symm A ∈ (chartGL h).source := hA2
    rw [chartGL_symm_apply, chartGL_source] at this
    exact this
  set c : EndS := glv (h⁻¹ * g) with hc
  have hglv : glv (h⁻¹ * (g * cayGLtot A)) = c * cayE (A : EndS) := by
    rw [hc, ← mul_assoc, glv_mul, glv_cayGLtot A hball]
  have h2 : IsUnit (c * cayE (A : EndS) + 1) := by
    have := hmem.1
    rwa [hglv] at this
  have hsmooth := contDiffAt_cayComp c hball h2
  refine (hsmooth.contDiffWithinAt).congr ?_ ?_
  · intro B hB
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hB
    have hBball : ‖(B : EndS)‖ < 1 := by
      have : B ∈ chartOneTarget := by rw [← chartGL_target g]; exact hB.1
      exact this
    show chartGL h ((chartGL g).symm B) = projGlie (icayE (c * cayE (B : EndS)))
    rw [chartGL_symm_apply, chartGL_apply, hc, ← mul_assoc, glv_mul, glv_cayGLtot B hBball]
  · show chartGL h ((chartGL g).symm A) = projGlie (icayE (c * cayE (A : EndS)))
    rw [chartGL_symm_apply, chartGL_apply, hc, ← mul_assoc, glv_mul, glv_cayGLtot A hball]

/-- **`G_L` is an intrinsic smooth manifold** modelled on its intrinsic skew algebra. -/
instance isManifoldGLc : IsManifold (modelWithCornersSelf ℝ (↑glAlg : Type)) ⊤ GLc := by
  have hgr : HasGroupoid GLc (contDiffGroupoid ⊤ (modelWithCornersSelf ℝ (↑glAlg : Type))) := by
    refine hasGroupoid_of_pregroupoid _ ?_
    rintro e e' ⟨g, rfl⟩ ⟨h, rfl⟩
    simpa [contDiffPregroupoid] using contDiffOn_transitionGL g h
  constructor


/-! ## Smoothness of the ambient realization and the Lie-group structure -/


abbrev IGL : ModelWithCorners ℝ (↑glAlg : Type) (↑glAlg : Type) :=
  modelWithCornersSelf ℝ (↑glAlg : Type)

abbrev IES : ModelWithCorners ℝ EndS EndS := modelWithCornersSelf ℝ EndS

theorem chartGL_self (g : GLc) : chartGL g g = 0 := by
  have h1 : glv (g⁻¹ * g) = 1 := by rw [inv_mul_cancel]; rfl
  refine Subtype.ext ?_
  show ((projGlie (icayE (glv (g⁻¹ * g))) : ↑glAlg) : EndS) = (0 : EndS)
  have hadj0 : adj (0 : EndS) = 0 := by rw [← adjL_apply]; exact map_zero adjL
  rw [h1, icayE_one, projGlie_apply, hadj0, sub_zero, smul_zero]

theorem chartAt_eq_chartGL (g : GLc) : chartAt (↑glAlg : Type) g = chartGL g := rfl

theorem contMDiff_glv : ContMDiff IGL IES ⊤ (fun u : GLc => glv u) := by
  intro g
  have hsrc : (chartGL g).source ∈ nhds g :=
    (chartGL g).open_source.mem_nhds (by rw [← chartAt_eq_chartGL]; exact mem_chart_source _ g)
  have hchart : ContMDiffAt IGL IGL ⊤ (fun u : GLc => chartGL g u) g := by
    have := (contMDiffOn_chart (I := IGL) (n := ⊤) (x := g)).contMDiffAt (by
      rw [chartAt_eq_chartGL]; exact hsrc)
    rw [chartAt_eq_chartGL] at this
    exact this
  have hF : ContDiffAt ℝ ⊤ (fun A : ↑glAlg => glv g * cayE (A : EndS)) (chartGL g g) := by
    rw [chartGL_self]
    have h0 : ((0 : ↑glAlg) : EndS) = 0 := rfl
    have hb : ‖((0 : ↑glAlg) : EndS)‖ < 1 := by rw [h0, norm_zero]; exact one_pos
    have hcay : ContDiffAt ℝ ⊤ cayE (((0 : ↑glAlg)) : EndS) :=
      contDiffAt_cayE ⟨oneSubU _ hb, rfl⟩
    have h3 : ContDiffAt ℝ ⊤ (fun A : ↑glAlg => cayE (A : EndS)) 0 :=
      ContDiffAt.comp (g := cayE) (f := fun A : ↑glAlg => (A : EndS)) 0 hcay
        contDiff_glAlg_incl.contDiffAt
    exact contDiffAt_const.mul h3
  have hcomp := hF.comp_contMDiffAt hchart
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with u hu
  show glv u = glv g * cayE ((chartGL g u : ↑glAlg) : EndS)
  have hu' : g⁻¹ * u ∈ chartOneSource := by
    rw [chartGL_source] at hu; exact hu
  have hcoe : ((chartGL g u : ↑glAlg) : EndS) = icayE (glv (g⁻¹ * u)) :=
    coe_chartOne_apply hu'
  rw [hcoe, cay_icay hu'.1, ← glv_mul, mul_inv_cancel_left]

theorem isUnit_two_EndS : IsUnit ((1 : EndS) + 1) :=
  ⟨smulUnit 2 (by norm_num) 1, by
    show (2 : ℝ) • ((1 : EndSˣ) : EndS) = 1 + 1
    rw [Units.val_one, two_smul]⟩

theorem contDiffAt_projIcayMul (c : EndS) {X : EndS} (h : IsUnit (c * X + 1)) :
    ContDiffAt ℝ ⊤ (fun Y : EndS => (projGlie (icayE (c * Y)) : ↑glAlg)) X := by
  have h1 : ContDiffAt ℝ ⊤ (fun Y : EndS => c * Y) X := contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ ⊤ icayE (c * X) := contDiffAt_icayE h
  have h3 : ContDiffAt ℝ ⊤ (fun Y : EndS => icayE (c * Y)) X :=
    ContDiffAt.comp (g := icayE) (f := fun Y : EndS => c * Y) X h2 h1
  exact ContDiffAt.comp (g := fun Z : EndS => (projGlie Z : ↑glAlg))
    (f := fun Y : EndS => icayE (c * Y)) X contDiff_projGlie.contDiffAt h3

theorem zero_mem_chartOneTarget : (0 : ↑glAlg) ∈ chartOneTarget := by
  show ‖((0 : ↑glAlg) : EndS)‖ < 1
  show ‖(0 : EndS)‖ < 1
  rw [norm_zero]; exact one_pos

/-- **Criterion**: a map into `G_L` is smooth as soon as it is continuous and its ambient
realization is smooth. -/
theorem contMDiffAt_into_GLc {E' H' M : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold J ⊤ M] {f : M → GLc} {m : M} (hcont : ContinuousAt f m)
    (hsm : ContMDiffAt J IES ⊤ (fun x => glv (f x)) m) :
    ContMDiffAt J IGL ⊤ f m := by
  set g := f m with hg
  have hgg : glv g⁻¹ * glv g = 1 := by rw [← glv_mul, inv_mul_cancel]; rfl
  have hunit : IsUnit (glv g⁻¹ * glv g + 1) := by rw [hgg]; exact isUnit_two_EndS
  have hamb := contDiffAt_projIcayMul (glv g⁻¹) hunit
  have hphi : ContMDiffAt J IGL ⊤ (fun x => chartGL g (f x)) m :=
    ContDiffAt.comp_contMDiffAt (g := fun Y : EndS => (projGlie (icayE (glv g⁻¹ * Y)) : ↑glAlg))
      (f := fun x => glv (f x)) hamb hsm
  have htgt : (chartGL g).target ∈ nhds (chartGL g g) := by
    rw [chartGL_self, chartGL_target]
    exact isOpen_chartOneTarget.mem_nhds zero_mem_chartOneTarget
  have hsymm : ContMDiffAt IGL IGL ⊤ (fun A : ↑glAlg => (chartGL g).symm A) (chartGL g (f m)) := by
    have := (contMDiffOn_chart_symm (I := IGL) (n := ⊤) (x := g)).contMDiffAt (by
      rw [chartAt_eq_chartGL]; exact htgt)
    rw [chartAt_eq_chartGL] at this
    rw [← hg]
    exact this
  have hcomp := hsymm.comp m hphi
  refine hcomp.congr_of_eventuallyEq ?_
  have hsrc : f ⁻¹' (chartGL g).source ∈ nhds m :=
    hcont ((chartGL g).open_source.mem_nhds
      (by rw [← chartAt_eq_chartGL, ← hg]; exact mem_chart_source _ g))
  filter_upwards [hsrc] with x hx
  show f x = (chartGL g).symm (chartGL g (f x))
  exact ((chartGL g).left_inv hx).symm

theorem contMDiff_glv_mul :
    ContMDiff (IGL.prod IGL) IES ⊤ (fun p : GLc × GLc => glv p.1 * glv p.2) := by
  have hpair : ContMDiff (IGL.prod IGL) (modelWithCornersSelf ℝ (EndS × EndS)) ⊤
      (fun p : GLc × GLc => (glv p.1, glv p.2)) :=
    (contMDiff_glv.comp contMDiff_fst).prodMk_space (contMDiff_glv.comp contMDiff_snd)
  have hmul : ContMDiff (modelWithCornersSelf ℝ (EndS × EndS)) IES ⊤
      (fun q : EndS × EndS => q.1 * q.2) := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_mul
  exact hmul.comp hpair

instance contMDiffMul_GLc : ContMDiffMul IGL ⊤ GLc where
  contMDiff_mul := by
    intro p
    refine contMDiffAt_into_GLc (continuous_mul.continuousAt) ?_
    exact contMDiff_glv_mul p

theorem contMDiff_glv_inv : ContMDiff IGL IES ⊤ (fun u : GLc => glv u⁻¹) := by
  intro u
  have h1 : ContDiffAt ℝ ⊤ Ring.inverse (glv u) := by
    have : ((u : EndSˣ) : EndS) = glv u := rfl
    rw [← this]
    exact contDiffAt_ringInverse ℝ (u : EndSˣ)
  have h2 : ContMDiffAt IGL IES ⊤ (fun v : GLc => Ring.inverse (glv v)) u :=
    ContDiffAt.comp_contMDiffAt (g := Ring.inverse) (f := fun v : GLc => glv v) h1
      (contMDiff_glv u)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro v
  show glv v⁻¹ = Ring.inverse (glv v)
  rw [show glv v = ((v : EndSˣ) : EndS) from rfl, Ring.inverse_unit]
  rfl

/-- **`G_L` is an intrinsic Lie group.** -/
instance lieGroup_GLc : LieGroup IGL ⊤ GLc where
  contMDiff_inv := by
    intro u
    exact contMDiffAt_into_GLc (continuous_inv.continuousAt) (contMDiff_glv_inv u)


end Task25
