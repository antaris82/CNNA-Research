import Kinematics.CompatibilityImports
import Kinematics.Task21ShellLength

/-!
# Task 21, §§9–10 : the lower bound for arbitrary admissible shell curves

Central theorem (`Task21.shellCurve_length_ge`):  for every admissible (C¹) shell curve
`c : [a,b] → 𝓗` with `c a = x`, `c b = y`,

`arcosh B(x,y) ≤ Length_g(c)`.

The proof is the route suggested in §10 and consumes only already derived shell data:

1. **Tangency.**  `N(c t) = 1` on `[a,b]` forces `B(c t, c' t) = 0` at interior points
   (`Task21.shellCurve_tangent`); the product rule for the constant ambient form `B` is
   the Task-20 lemma `HasDerivAt.clm_apply` applied to `BSclm₂`.
2. **Differential bound.**  For `s(t) := B(x, c t)`, decomposing `x` in the tangent
   splitting at `c t` gives `s'(t) = B(P_{c t} x, c' t)` and
   `g(P_{c t}x, P_{c t}x) = s(t)² - 1`, so the tangential Cauchy–Schwarz inequality of §3
   yields `|s'(t)| ≤ √(s(t)²-1) ‖c'(t)‖_g` (`Task21.abs_deriv_pairing_le`).
3. **ε-regularisation.**  `arcosh` has a singular derivative at `1`, and `s(a) = 1`
   always.  The singularity is *not* hidden: the estimate is carried out for
   `A_ε(t) := arcosh (s(t) + ε)` with `ε > 0`, where `s + ε > 1` throughout, giving
   `arcosh B(x,y) ≤ Length + arcosh (1+ε)`, and only then is `ε ↓ 0` taken, using
   continuity of `arcosh` at `1` from the right.

No completeness, no geodesic-implies-minimizing principle and no imported hyperbolic
distance formula is used.
-/

noncomputable section

namespace Task21

open Task9 Task10 Task11 Task20 MeasureTheory

/-! ## Elementary continuity facts for the intrinsic form -/

theorem continuous_BS_left (x : Spin) : Continuous fun z : Spin => BS x z :=
  (BSclm x).continuous

theorem continuous_BS_diag : Continuous fun v : Spin => BS v v := by
  simp only [BS_eq, sip]
  fun_prop

theorem continuous_gNorm : Continuous (gNorm : Spin → ℝ) := by
  have h : Continuous fun v : Spin => gMetric v v := continuous_BS_diag.neg
  exact Real.continuous_sqrt.comp h

/-! ## §10 (1) : tangency of the velocity at interior parameters -/

/-- The velocity of an admissible shell curve is tangent to the shell at every interior
parameter.  (At the two endpoints the shell condition is one-sided, and the statement is
not needed there: the two points form a null set for the length integral.) -/
theorem shellCurve_tangent {c c' : ℝ → Spin} {a b : ℝ} (h : IsShellCurve c c' a b)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : c' t ∈ TangentAt (c t) := by
  have hderiv : HasDerivAt c (c' t) t := h.hasDeriv t (Set.Ioo_subset_Icc_self ht)
  have hF : HasDerivAt (fun s => BSclm₂ (c s)) (BSclm₂ (c' t)) t :=
    (BSclm₂.hasFDerivAt).comp_hasDerivAt t hderiv
  have hprod : HasDerivAt (fun s => BS (c s) (c s))
      (BS (c' t) (c t) + BS (c t) (c' t)) t := by
    have := hF.clm_apply hderiv
    simpa using this
  have hnhds : Set.Ioo a b ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  have heq : (fun s => BS (c s) (c s)) =ᶠ[nhds t] fun _ => (1 : ℝ) :=
    Filter.eventuallyEq_of_mem hnhds fun s hs => by
      rw [BS_self]
      exact (h.mem s (Set.Ioo_subset_Icc_self hs)).1
  have hzero : HasDerivAt (fun s => BS (c s) (c s)) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
  have hsum : BS (c' t) (c t) + BS (c t) (c' t) = 0 := (hprod.unique hzero).symm ▸ rfl
  show BS (c t) (c' t) = 0
  rw [BS_symm (c' t) (c t)] at hsum
  linarith

/-! ## §10 (2) : the differential bound -/

/-- The derivative of `t ↦ B(x, c t)`. -/
theorem hasDerivAt_pairing {c c' : ℝ → Spin} {a b : ℝ} (h : IsShellCurve c c' a b)
    (x : Spin) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivAt (fun s => BS x (c s)) (BS x (c' t)) t := by
  have := (BSclm x).hasFDerivAt.comp_hasDerivAt t (h.hasDeriv t ht)
  simpa using! this

/-- **§10 (main differential bound).**  `|s'(t)| ≤ √(s(t)²-1) ‖c'(t)‖_g`. -/
theorem abs_deriv_pairing_le {c c' : ℝ → Spin} {a b : ℝ} (h : IsShellCurve c c' a b)
    {x : Spin} (hx : x ∈ Shell) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    |BS x (c' t)| ≤ Real.sqrt (BS x (c t) ^ 2 - 1) * gNorm (c' t) := by
  have hmem : c t ∈ Shell := h.mem t (Set.Ioo_subset_Icc_self ht)
  have htan : c' t ∈ TangentAt (c t) := shellCurve_tangent h ht
  have hu : Pr (c t) x ∈ TangentAt (c t) := Pr_mem_tangent hmem x
  -- the pairing only sees the tangential part of `x`
  have hsplit : BS x (c' t) = BS (Pr (c t) x) (c' t) := by
    conv_lhs => rw [Pr_decomposition (c t) x]
    rw [BS_add_left, BS_smul_left, (htan : BS (c t) (c' t) = 0), mul_zero, add_zero]
  have hnorm : gNorm (Pr (c t) x) = Real.sqrt (BS x (c t) ^ 2 - 1) := by
    rw [gNorm, gMetric_Pr_self hx hmem, BS_symm (c t) x]
  have hcs := abs_gMetric_le hmem hu htan
  rw [hnorm] at hcs
  have habs : |BS (Pr (c t) x) (c' t)| = |gMetric (Pr (c t) x) (c' t)| := by
    rw [show gMetric (Pr (c t) x) (c' t) = -BS (Pr (c t) x) (c' t) from rfl, abs_neg]
  rw [hsplit, habs]
  exact hcs

/-! ## §9 : the lower bound -/

/-- Continuity of the curve on the parameter interval. -/
theorem shellCurve_continuousOn {c c' : ℝ → Spin} {a b : ℝ} (h : IsShellCurve c c' a b) :
    ContinuousOn c (Set.Icc a b) :=
  fun t ht => ((h.hasDeriv t ht).continuousAt).continuousWithinAt

/-- The regularised comparison function `A_ε(t) = arcosh (B(x, c t) + ε)` has derivative
`s'(t)/√((s(t)+ε)²-1)` at every parameter of `[a,b]`. -/
theorem hasDerivAt_regArcosh {c c' : ℝ → Spin} {a b : ℝ} (h : IsShellCurve c c' a b)
    {x : Spin} (hx : x ∈ Shell) {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivAt (fun s => Real.arcosh (BS x (c s) + eps))
      ((Real.sqrt ((BS x (c t) + eps) ^ 2 - 1))⁻¹ * BS x (c' t)) t := by
  have hmem : c t ∈ Shell := h.mem t ht
  have h1 : 1 ≤ BS x (c t) := BS_ge_one hx hmem
  have hgt : BS x (c t) + eps ∈ Set.Ioi (1 : ℝ) := by
    simp only [Set.mem_Ioi]; linarith
  have h0 : HasDerivAt (fun s => BS x (c s) + eps) (BS x (c' t)) t :=
    (hasDerivAt_pairing h x ht).add_const eps
  have h1 : HasDerivAt Real.arcosh
      (Real.sqrt ((BS x (c t) + eps) ^ 2 - 1))⁻¹ (BS x (c t) + eps) :=
    Real.hasDerivAt_arcosh hgt
  have hcomp := h1.comp t h0
  exact hcomp

/-- **§9 (central lower bound).**  Every admissible shell curve from `x` to `y` is at
least `arcosh B(x,y)` long. -/
theorem shellCurve_length_ge {c c' : ℝ → Spin} {a b : ℝ} (h : IsShellCurve c c' a b)
    {x y : Spin} (hxa : c a = x) (hyb : c b = y) :
    shellSep x y ≤ Length c' a b := by
  have hx : x ∈ Shell := hxa ▸ h.mem a (Set.left_mem_Icc.2 h.le)
  have hy : y ∈ Shell := hyb ▸ h.mem b (Set.right_mem_Icc.2 h.le)
  -- continuity data
  have hcont_c : ContinuousOn c (Set.Icc a b) := shellCurve_continuousOn h
  have hcont_s : ContinuousOn (fun t => BS x (c t)) (Set.Icc a b) :=
    (continuous_BS_left x).comp_continuousOn hcont_c
  have hcont_ds : ContinuousOn (fun t => BS x (c' t)) (Set.Icc a b) :=
    (continuous_BS_left x).comp_continuousOn h.cont
  have hcont_n : ContinuousOn (fun t => gNorm (c' t)) (Set.Icc a b) :=
    continuous_gNorm.comp_continuousOn h.cont
  have hint_n : IntervalIntegrable (fun t => gNorm (c' t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.le]
    exact hcont_n.integrableOn_Icc
  -- the regularised estimate
  have hreg : ∀ eps : ℝ, 0 < eps →
      Real.arcosh (BS x y) ≤ Length c' a b + Real.arcosh (1 + eps) := by
    intro eps heps
    set G : ℝ → ℝ := fun t => (Real.sqrt ((BS x (c t) + eps) ^ 2 - 1))⁻¹ * BS x (c' t)
      with hG
    have hpos : ∀ t ∈ Set.Icc a b, 0 < Real.sqrt ((BS x (c t) + eps) ^ 2 - 1) := by
      intro t ht
      have h1 : 1 ≤ BS x (c t) := BS_ge_one hx (h.mem t ht)
      exact Real.sqrt_pos.2 (by nlinarith)
    have hcont_G : ContinuousOn G (Set.Icc a b) := by
      refine ContinuousOn.mul ?_ hcont_ds
      refine ContinuousOn.inv₀ ?_ (fun t ht => ne_of_gt (hpos t ht))
      exact (Real.continuous_sqrt.comp_continuousOn
        (((hcont_s.add continuousOn_const).pow 2).sub continuousOn_const))
    have hint_G : IntervalIntegrable G volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.le]
      exact hcont_G.integrableOn_Icc
    -- fundamental theorem of calculus for the regularised function
    have hftc : (∫ t in a..b, G t)
        = Real.arcosh (BS x (c b) + eps) - Real.arcosh (BS x (c a) + eps) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => Real.arcosh (BS x (c s) + eps)) (fun t ht => ?_) hint_G
      rw [Set.uIcc_of_le h.le] at ht
      exact hasDerivAt_regArcosh h hx heps ht
    -- pointwise comparison at interior parameters
    have hkey : ∀ t ∈ Set.Ioo a b, G t ≤ gNorm (c' t) := by
      intro t ht
      have htI : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
      have h1 : 1 ≤ BS x (c t) := BS_ge_one hx (h.mem t htI)
      have hb := abs_deriv_pairing_le h hx ht
      have hsq_le : Real.sqrt (BS x (c t) ^ 2 - 1)
          ≤ Real.sqrt ((BS x (c t) + eps) ^ 2 - 1) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hden : 0 < Real.sqrt ((BS x (c t) + eps) ^ 2 - 1) := hpos t htI
      have hnn : 0 ≤ gNorm (c' t) := gNorm_nonneg _
      have hstep : BS x (c' t) ≤ Real.sqrt ((BS x (c t) + eps) ^ 2 - 1) * gNorm (c' t) := by
        calc BS x (c' t) ≤ |BS x (c' t)| := le_abs_self _
          _ ≤ Real.sqrt (BS x (c t) ^ 2 - 1) * gNorm (c' t) := hb
          _ ≤ Real.sqrt ((BS x (c t) + eps) ^ 2 - 1) * gNorm (c' t) :=
              mul_le_mul_of_nonneg_right hsq_le hnn
      rw [hG]
      rw [inv_mul_le_iff₀ hden]
      linarith [hstep]
    -- the two endpoints form a null set, so the bound holds almost everywhere
    have hae : (fun t => G t) ≤ᵐ[volume.restrict (Set.Icc a b)] fun t => gNorm (c' t) := by
      have hna : ({a}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
        compl_mem_ae_iff.2 (measure_singleton a)
      have hnb : ({b}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
        compl_mem_ae_iff.2 (measure_singleton b)
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hna, hnb] with t hta htb ht
      exact hkey t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    have hmono : (∫ t in a..b, G t) ≤ ∫ t in a..b, gNorm (c' t) :=
      intervalIntegral.integral_mono_ae_restrict h.le hint_G hint_n hae
    rw [hftc, hxa, hyb, BS_self_shell hx] at hmono
    have : Real.arcosh (BS x y + eps) ≤ Length c' a b + Real.arcosh (1 + eps) := by
      rw [Length]; linarith
    refine le_trans ?_ this
    exact (Real.arcosh_le_arcosh (BS_pos hx hy)
      (by linarith [BS_pos hx hy])).2 (by linarith)
  -- let `ε ↓ 0`
  have hlim : Filter.Tendsto (fun eps : ℝ => Length c' a b + Real.arcosh (1 + eps))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Length c' a b)) := by
    have h1 : Filter.Tendsto (fun eps : ℝ => 1 + eps)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Ici 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Filter.Tendsto (fun eps : ℝ => 1 + eps) (nhds 0) (nhds 1) := by
          have := Filter.Tendsto.const_add (1 : ℝ) (Filter.tendsto_id (x := nhds (0 : ℝ)))
          simpa using this
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with eps heps
        exact Set.mem_Ici.2 (by simp only [Set.mem_Ioi] at heps; linarith)
    have h2 : Filter.Tendsto (fun eps : ℝ => Real.arcosh (1 + eps))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := (Real.continuousOn_arcosh 1 Set.self_mem_Ici).tendsto.comp h1
      simpa using! this
    simpa using Filter.Tendsto.const_add (Length c' a b) h2
  have hev : ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      shellSep x y ≤ Length c' a b + Real.arcosh (1 + eps) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact hreg eps (by simpa using heps)
  exact ge_of_tendsto hlim hev

end Task21
