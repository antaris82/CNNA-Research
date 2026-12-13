import Kinematics.CompatibilityImports
import Kinematics.Task20ShellGeodesic

/-!
# Task 20, §14 : falsification tests

## F3 (tested, and the overclaim is refuted)

> "The explicit cosh/sinh curve is a geodesic merely because it preserves `N`."

This is false, and the file gives an explicit witness: the reparametrised curve

`σ(t) = γ_{1,e}(t + t²)`

stays on the unit future shell for every `t` (`Task20.badCurve_mem_shell`,
`Task20.NS_badCurve`), yet its covariant acceleration at `t = 0` is `2 e ≠ 0`
(`Task20.badCurve_not_geodesic`).  Hence norm preservation is strictly weaker than the
geodesic equation, and the geodesic theorem of `Task20ShellGeodesic` really does need the
connection.

## F1, F2, F4 (not claimed)

* **F1** — nothing in this development claims that "smooth shell + positive tangent metric"
  forces the standard `H³`.  The results are stated for `(𝓗, g = -B)` as constructed, and
  no isometry with an imported model is asserted.
* **F2** — transitivity of the intrinsic group on the shell (already available from
  Task 11) is *not* used anywhere in the proof of the geodesic equation; the proof is the
  direct computation `γ'' = a² γ` followed by the projection.
* **F4** — no completeness statement is made.  `Task20.shellGeo_mem_shell` gives geodesics
  defined for all `t ∈ ℝ` from every initial datum, which is *geodesic completeness for
  the constructed family only*; it is not derived from, nor does it derive, any metric
  completeness statement, and no Hopf–Rinow-type conclusion is drawn.
-/

noncomputable section

namespace Task20

open Task9 Task10 Task11

/-- The reparametrisation `t ↦ t + t²`. -/
def badPhi (t : ℝ) : ℝ := t + t ^ 2

theorem hasDerivAt_badPhi (t : ℝ) : HasDerivAt badPhi (1 + 2 * t) t := by
  have h : HasDerivAt (fun s : ℝ => s + s ^ 2) (1 + 2 * t ^ 1) t := by
    simpa using! (hasDerivAt_id t).add ((hasDerivAt_id t).pow 2)
  simpa [badPhi] using! h

@[simp] theorem badPhi_zero : badPhi 0 = 0 := by simp [badPhi]

/-- A curve which stays on the shell but is not a geodesic: the geodesic through `1_𝒮` in
the distinguished direction, run with a nonaffine time reparametrisation. -/
def badCurve (t : ℝ) : Spin := shellGeo sOne rapDir (badPhi t)

/-- The curve stays on the unit future shell. -/
theorem badCurve_mem_shell (t : ℝ) : badCurve t ∈ Shell :=
  shellGeo_mem_shell one_mem_shell rapDir_mem_tangent _

/-- Its intrinsic norm is constantly `1`. -/
theorem NS_badCurve (t : ℝ) : NS (badCurve t) = 1 :=
  NS_shellGeo one_mem_shell rapDir_mem_tangent _

/-- The velocity of the reparametrised curve. -/
def badVel (t : ℝ) : Spin := (1 + 2 * t) • shellGeoVel sOne rapDir (badPhi t)

theorem hasDerivAt_badCurve (t : ℝ) : HasDerivAt badCurve (badVel t) t :=
  (hasDerivAt_shellGeo one_mem_shell rapDir_mem_tangent (badPhi t)).scomp t
    (hasDerivAt_badPhi t)

theorem deriv_badCurve : deriv badCurve = badVel :=
  funext fun t => (hasDerivAt_badCurve t).deriv

theorem hasDerivAt_badVel_zero :
    HasDerivAt badVel (sOne + (2 : ℝ) • rapDir) 0 := by
  have hcoef : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have hfield : HasDerivAt (fun t : ℝ => shellGeoVel sOne rapDir (badPhi t))
      ((1 + 2 * (0 : ℝ)) • (shellSpeed rapDir ^ 2 • shellGeo sOne rapDir (badPhi 0))) 0 :=
    (hasDerivAt_shellGeoVel one_mem_shell rapDir_mem_tangent (badPhi 0)).scomp 0
      (hasDerivAt_badPhi 0)
  have h := hcoef.smul hfield
  have hval : (1 + 2 * (0 : ℝ)) •
      ((1 + 2 * (0 : ℝ)) • (shellSpeed rapDir ^ 2 • shellGeo sOne rapDir (badPhi 0)))
      + (2 : ℝ) • shellGeoVel sOne rapDir (badPhi 0) = sOne + (2 : ℝ) • rapDir := by
    simp
  rw [hval] at h
  exact h

/-- **§14, F3.**  The shell-preserving curve `σ` is *not* a geodesic: its covariant
acceleration at `t = 0` equals `2 e ≠ 0`.  Preservation of `N` is therefore not sufficient
for the geodesic equation. -/
theorem badCurve_not_geodesic : covDAlong badCurve (deriv badCurve) 0 ≠ 0 := by
  have hval : covDAlong badCurve (deriv badCurve) 0 = (2 : ℝ) • rapDir := by
    rw [covDAlong, deriv_badCurve, hasDerivAt_badVel_zero.deriv]
    have hb : badCurve 0 = sOne := by simp [badCurve]
    rw [hb, Pr_add, Pr_self one_mem_shell, Pr_smul,
      Pr_of_mem_tangent rapDir_mem_tangent, zero_add]
  rw [hval]
  intro hcon
  have h1 : ((2 : ℝ) • rapDir : Spin).2 0 = 0 := by rw [hcon]; rfl
  have h2 : ((2 : ℝ) • rapDir : Spin).2 0 = 2 := by
    show (2 : ℝ) * (rapDir : Spin).2 0 = 2
    simp [rapDir]
  rw [h2] at h1
  norm_num at h1

end Task20
