import Kinematics.CompatibilityImports
import Kinematics.Task19MetricConnection
import Kinematics.Task19PairingAudit

/-!
# Task 19, Part 4 : the falsification test on the actual carrier

The mandatory falsification test of Task 19 is carried out *before* any attempt at a positive
theorem, and it succeeds: on the carrier the project actually supplies there is a nonzero
endomorphism which commutes with `J = starFormL`, is skew for the canonical `B`-induced
pairing `gForm` **and** for the frame Euclidean pairing `eForm`, and is not a real multiple of
`J` — indeed not even an element of `spanℝ{I, J}`.

The witness is the coordinate operator

```
T : (c₀,…,c₅) ↦ (0, -c₂, c₁, -c₄, c₃, 0)          (`witnessOp`)
```

in the frame coordinates of Part 1.  It is one of the many "extra complex directions"
available because the carrier is *three* complex dimensional.

Moreover, for the canonical pairing the failure is total: `starFormL` is `gForm`-self-adjoint,
so `ℝ·J ∩ Skew(gForm) = 0` (`phaseLine_meets_gForm_skew_trivially`).  With the canonical
pairing, metric compatibility does not merely fail to *force* `Γ = aJ`; it *excludes* every
nonzero phase-valued `Γ`.

Finally `metric_and_J_compat_does_not_force_phase_valued` packages the result at the level of
connections: `Γ(x,u) = tCoord(u) · T` is a direction-linear, `J`-compatible,
metric-compatible connection which is not phase valued.
-/

noncomputable section

namespace Task19

open Task9 Task10 Task15 Task16 Task18
open scoped ContDiff

/-! ## 1. The witness endomorphism -/

/-- The coordinate action of the witness operator. -/
def witnessCoord : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun c := ![0, -c 2, c 1, -c 4, c 3, 0]
  map_add' := by intro a b; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro r a; funext i; fin_cases i <;> simp

@[simp] theorem witnessCoord_apply (c : Fin 6 → ℝ) :
    witnessCoord c = ![0, -c 2, c 1, -c 4, c 3, 0] := rfl

/-- The witness endomorphism of the 2-form carrier. -/
def witnessOp : TwoForm →L[ℝ] TwoForm :=
  LinearMap.toContinuousLinearMap (frameMap.comp (witnessCoord.comp frameCoordLin))

theorem witnessOp_frameMap (c : Fin 6 → ℝ) :
    witnessOp (frameMap c) = frameMap (witnessCoord c) := by
  show frameMap (witnessCoord (frameCoordLin (frameMap c))) = _
  rw [frameCoordLin_apply, frameCoord_frameMap]

/-! ## 2. It commutes with the Hodge complex structure -/

theorem witnessCoord_hodgeCoord (c : Fin 6 → ℝ) :
    witnessCoord (hodgeCoord c) = hodgeCoord (witnessCoord c) := by
  funext i
  fin_cases i <;> simp [hodgeCoord]

/-- **`T` commutes with `J = starFormL`.** -/
theorem witnessOp_mem_cent : witnessOp ∈ Cent starFormL := by
  rw [mem_cent_iff]
  intro psi
  obtain ⟨c, rfl⟩ := frameMap_surjective psi
  rw [starFormL_frameMap, witnessOp_frameMap, witnessOp_frameMap, starFormL_frameMap,
    witnessCoord_hodgeCoord]

/-! ## 3. It is skew for both pairings -/

/-- **`T` is skew for the canonical `B`-induced pairing.** -/
theorem witnessOp_skew_gForm : IsSkewAdj gForm witnessOp := by
  intro phi psi
  obtain ⟨c, rfl⟩ := frameMap_surjective phi
  obtain ⟨d, rfl⟩ := frameMap_surjective psi
  rw [witnessOp_frameMap, witnessOp_frameMap, gForm_frame, gForm_frame]
  simp only [witnessCoord_apply]
  simp
  ring

/-- **`T` is skew for the frame Euclidean pairing as well.** -/
theorem witnessOp_skew_eForm : IsSkewAdj eForm witnessOp := by
  intro phi psi
  obtain ⟨c, rfl⟩ := frameMap_surjective phi
  obtain ⟨d, rfl⟩ := frameMap_surjective psi
  rw [witnessOp_frameMap, witnessOp_frameMap, eForm_frame, eForm_frame]
  simp only [witnessCoord_apply]
  simp
  ring

/-! ## 4. It is nonzero and lies outside the phase algebra -/

/-- Two convenient frame vectors. -/
def e0 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
def e3 : Fin 6 → ℝ := ![0, 0, 0, 1, 0, 0]
def e4 : Fin 6 → ℝ := ![0, 0, 0, 0, 1, 0]
def e5 : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 1]

theorem frameMap_ne_zero {c : Fin 6 → ℝ} (hc : c ≠ 0) : frameMap c ≠ 0 := by
  intro h
  exact hc (frameMap_injective (by rw [h, map_zero]))

theorem e4_ne_zero : e4 ≠ 0 := by
  intro h
  have := congrFun h 4
  simp [e4] at this

theorem e5_ne_zero : e5 ≠ 0 := by
  intro h
  have := congrFun h 5
  simp [e5] at this

theorem witnessOp_e3 : witnessOp (frameMap e3) = frameMap e4 := by
  rw [witnessOp_frameMap]
  congr 1
  funext i
  fin_cases i <;> simp [e3, e4]

theorem witnessOp_e0 : witnessOp (frameMap e0) = 0 := by
  rw [witnessOp_frameMap]
  have : witnessCoord e0 = 0 := by
    funext i
    fin_cases i <;> simp [e0]
  rw [this, map_zero]

theorem starFormL_e0 : starFormL (frameMap e0) = frameMap e5 := by
  rw [starFormL_frameMap]
  congr 1
  funext i
  fin_cases i <;> simp [hodgeCoord, e0, e5]

theorem witnessOp_ne_zero : witnessOp ≠ 0 := by
  intro h
  have h3 : witnessOp (frameMap e3) = 0 := by rw [h]; rfl
  rw [witnessOp_e3] at h3
  exact frameMap_ne_zero e4_ne_zero h3

/-- **`T` is not phase valued.** -/
theorem witnessOp_not_phaseLine : witnessOp ∉ PhaseLine starFormL := by
  rintro ⟨a, ha⟩
  have h0 : witnessOp (frameMap e0) = a • starFormL (frameMap e0) := by
    rw [ha]; rfl
  rw [witnessOp_e0, starFormL_e0] at h0
  have ha0 : a = 0 := by
    rcases smul_eq_zero.1 h0.symm with h | h
    · exact h
    · exact absurd h (frameMap_ne_zero e5_ne_zero)
  rw [ha0, zero_smul] at ha
  exact witnessOp_ne_zero ha

/-- **`T` is not even in `spanℝ{I, J}`**: the centralizer of `J` on this carrier is strictly
larger than the phase algebra. -/
theorem witnessOp_not_phaseAlg : witnessOp ∉ PhaseAlg starFormL := by
  rintro ⟨a, b, hab⟩
  have h0 : witnessOp (frameMap e0)
      = a • frameMap e0 + b • starFormL (frameMap e0) := by
    rw [hab]; rfl
  rw [witnessOp_e0, starFormL_e0] at h0
  have hcomb : frameMap (a • e0 + b • e5) = 0 := by
    rw [map_add, map_smul, map_smul]
    exact h0.symm
  have hzero : a • e0 + b • e5 = 0 := by
    refine frameMap_injective ?_
    rw [hcomb, map_zero]
  have ha : a = 0 := by
    have := congrFun hzero 0
    simpa [e0, e5] using this
  have hb : b = 0 := by
    have := congrFun hzero 5
    simpa [e0, e5] using this
  rw [ha, hb, zero_smul, zero_smul, add_zero] at hab
  exact witnessOp_ne_zero hab

/-! ## 5. The canonical pairing kills the phase line -/

/-- The vector used to witness nondegeneracy of `gForm` against `J`. -/
def eMix : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]

theorem gForm_eMix_star : gForm (frameMap eMix) (starFormL (frameMap eMix)) = 2 := by
  rw [starFormL_frameMap, gForm_frame]
  simp [hodgeCoord, eMix]
  norm_num

/-- **`ℝ·J ∩ Skew(gForm) = 0`.**  With the canonical pairing induced by the frozen Lorentz
form, the only `gForm`-skew phase-valued endomorphism is `0`: metric compatibility with the
canonical pairing *excludes* the nonzero phase connections instead of forcing them. -/
theorem phaseLine_meets_gForm_skew_trivially {a : ℝ}
    (hskew : IsSkewAdj gForm (a • starFormL)) : a = 0 := by
  refine smul_J_skew_eq_zero (J := starFormL) gFormL ?_ (v0 := frameMap eMix)
    (w0 := frameMap eMix) ?_ hskew
  · intro v w
    exact starFormL_selfAdj_gForm v w
  · rw [gFormL_apply, gForm_eMix_star]
    norm_num

/-! ## 6. `Cent(J) ∩ Skew(h)` on the actual carrier -/

/-- **Verdict for the canonical pairing.**  `Cent(J) ∩ Skew(gForm)` contains a nonzero
element outside `spanℝ{I, J}`, while it meets `ℝ·J` only in `0`.  Hence it is
`STRICTLY_LARGER_THAN_RJ` — and does not even contain `ℝ·J`. -/
theorem cent_inter_skew_gForm_strictly_larger :
    (∃ T : TwoForm →L[ℝ] TwoForm,
        T ∈ Cent starFormL ∧ IsSkewAdj gForm T ∧ T ≠ 0 ∧ T ∉ PhaseAlg starFormL)
      ∧ (∀ a : ℝ, IsSkewAdj gForm (a • starFormL) → a = 0) :=
  ⟨⟨witnessOp, witnessOp_mem_cent, witnessOp_skew_gForm, witnessOp_ne_zero,
      witnessOp_not_phaseAlg⟩,
    fun _ h => phaseLine_meets_gForm_skew_trivially h⟩

/-- **Verdict for the frame Euclidean pairing.**  Even with a positive definite pairing for
which `J` *is* skew, the intersection is strictly larger than `ℝ·J`, because the carrier is
three complex dimensional. -/
theorem cent_inter_skew_eForm_strictly_larger :
    ∃ T : TwoForm →L[ℝ] TwoForm,
      T ∈ Cent starFormL ∧ IsSkewAdj eForm T ∧ T ≠ 0 ∧ T ∉ PhaseLine starFormL :=
  ⟨witnessOp, witnessOp_mem_cent, witnessOp_skew_eForm, witnessOp_ne_zero,
    witnessOp_not_phaseLine⟩

/-- Scalar multiples of an `eForm`-skew operator are `eForm`-skew. -/
theorem isSkewAdj_eForm_smul {T : TwoForm →L[ℝ] TwoForm} (hT : IsSkewAdj eForm T) (a : ℝ) :
    IsSkewAdj eForm (a • T) := by
  intro v w
  have e1 : eForm ((a • T) v) w = a * eForm (T v) w := by
    show eForm (a • T v) w = _
    rw [eForm_smul_left]
  have e2 : eForm v ((a • T) w) = a * eForm v (T w) := by
    show eForm v (a • T w) = _
    rw [eForm_smul_right]
  rw [e1, e2, ← mul_add, hT v w, mul_zero]

/-! ## 7. The falsification at the level of connections -/

/-- The witness connection `Γ(x,u) = tCoord(u) · T`. -/
def witnessConn : Spin → Spin → (TwoForm →L[ℝ] TwoForm) :=
  fun _ u => (tCoord u) • witnessOp

theorem witnessConn_dirLinear : DirLinear witnessConn :=
  fun _ => ⟨fun u v => by simp only [witnessConn, map_add]; module,
    fun c u => by simp only [witnessConn, map_smul, smul_eq_mul]; module⟩

theorem witnessConn_jCompat : JCompat starFormL witnessConn := by
  intro x u
  have hv : ∀ v : TwoForm, witnessOp (starFormL v) = starFormL (witnessOp v) :=
    mem_cent_iff.1 witnessOp_mem_cent
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, witnessConn,
    smul_apply, hv, map_smul]

theorem witnessConn_metricCompat : MetricCompat gFormL witnessConn := by
  rw [metricCompat_iff_skew]
  intro x u
  exact isSkewAdj_smul_pairing gFormL witnessOp_skew_gForm _

/-- **Task-19 falsification theorem.**
`J_COMPATIBLE + METRIC_COMPATIBLE ⇏ PHASE_VALUED`.

On the carrier the project actually supplies, there is a direction-linear connection which is
`J`-compatible for `J = starFormL` and compatible with the canonical `B`-induced pairing, yet
is not of the form `Γ = a J` for any real 1-form `a`. -/
theorem metric_and_J_compat_does_not_force_phase_valued :
    ∃ Gam : Spin → Spin → (TwoForm →L[ℝ] TwoForm),
      DirLinear Gam ∧ JCompat starFormL Gam ∧ MetricCompat gFormL Gam ∧
        (∀ a : Spin → Spin →L[ℝ] ℝ, Gam ≠ phaseConn starFormL a) := by
  refine ⟨witnessConn, witnessConn_dirLinear, witnessConn_jCompat, witnessConn_metricCompat,
    ?_⟩
  intro a hcon
  have hval : witnessConn 0 sOne = (a 0 sOne) • starFormL := by rw [hcon]; rfl
  rw [witnessConn, Task18.tCoord_sOne, one_smul] at hval
  exact witnessOp_not_phaseLine ⟨a 0 sOne, hval⟩

/-- The same statement for the frame Euclidean pairing, where `J` is skew: the extra
directions survive there too, so the failure is not an artefact of the Lorentzian signature of
the canonical pairing. -/
theorem euclidean_metric_and_J_compat_does_not_force_phase_valued :
    ∃ Gam : Spin → Spin → (TwoForm →L[ℝ] TwoForm),
      DirLinear Gam ∧ JCompat starFormL Gam ∧
        (∀ x u : Spin, IsSkewAdj eForm (Gam x u)) ∧
        (∀ a : Spin → Spin →L[ℝ] ℝ, Gam ≠ phaseConn starFormL a) := by
  refine ⟨witnessConn, witnessConn_dirLinear, witnessConn_jCompat, ?_, ?_⟩
  · intro x u
    exact isSkewAdj_eForm_smul witnessOp_skew_eForm _
  · intro a hcon
    have hval : witnessConn 0 sOne = (a 0 sOne) • starFormL := by rw [hcon]; rfl
    rw [witnessConn, Task18.tCoord_sOne, one_smul] at hval
    exact witnessOp_not_phaseLine ⟨a 0 sOne, hval⟩

end Task19
