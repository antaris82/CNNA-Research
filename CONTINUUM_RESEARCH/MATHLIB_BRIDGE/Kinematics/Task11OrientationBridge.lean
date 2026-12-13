import Kinematics.CompatibilityImports
import Kinematics.Task11CliffordHodgeBridge
import Kinematics.Task11HodgeEquivariance
import Kinematics.Task11ShellIntrinsic

/-!
# Task 11, Phase IV, obligation E4 : are the two `ℤ₂` ambiguities the same discrete datum?

Task 9 produced `ω` with `ω² = -1`, determined up to `ω ↔ -ω`; Task 10 produced `⋆` with
`⋆² = -I`, determined up to `⋆ ↔ -⋆`.  Phase IV, E3 showed the two are intertwined by
`ι` up to a fixed sign (`Task11.iota_hodgeStar`).  The question here is whether the sign
*ambiguities* are the same discrete choice.  They are **not** identified merely because
both are `ℤ₂`; the two witnesses below decide the matter.

* `Task11.spatialReflI` — a reflection of the spatial part `V` alone.  It has
  `det_𝒮 = -1`, hence flips `⋆` (`Task11.spatialRefl_flips_hodge`), and its induced
  Clifford automorphism flips the pseudoscalar (`Task11.clRefl_omega`).  So on this witness
  the two flips agree.
* `Task11.timeRefl` — the reflection of the time direction alone.  It also has
  `det_𝒮 = -1`, hence flips `⋆` (`Task11.timeRefl_flips_hodge`), but it restricts to the
  **identity** on `V` (`Task11.timeRefl_restrict_V`), so the induced Clifford automorphism
  is the identity and `ω` is unchanged (`Task11.clTimeRefl_omega`).

Consequently the map "reversal of the `𝒮`-orientation ↦ sign of `ω`" is *not* well defined:
the `𝒮`-orientation datum controlling `⋆` is strictly coarser than the `V`-orientation
datum controlling `ω`.  They agree exactly on transformations that leave the time direction
(equivalently the intrinsic unit and the cone) alone, and the intrinsic link between them is
the unit-slice identity `Task11.volS_unit_slice`.

Recorded verdict: `CANONICALLY_LINKED_BUT_DISTINCT`
(`Task11.orientationBridgeStatus`, justified by `Task11.orientation_z2_comparison`).
-/

noncomputable section

open CliffordAlgebra

namespace Task11

open Task9 Task10

/-! ## The spatial reflection as a Clifford automorphism -/

/-- The reflection of `V = ℝ³` negating the second coordinate. -/
def reflV : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0, -v 1, v 2]
  map_add' u v := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by funext i; fin_cases i <;> simp

@[simp] theorem reflV_apply (v : Fin 3 → ℝ) : reflV v = ![v 0, -v 1, v 2] := rfl

/-- `reflV` is an isometry of the Euclidean form. -/
def reflVIsom : q3 →qᵢ q3 where
  toLinearMap := reflV
  map_app' v := by
    show sip (reflV v) (reflV v) = sip v v
    simp [sip, reflV]

/-- The induced automorphism of the Task-9 Clifford algebra. -/
def clRefl : Cl3 →ₐ[ℝ] Cl3 := CliffordAlgebra.map reflVIsom

@[simp] theorem clRefl_cle (i : Fin 3) :
    clRefl (cle i) = ι q3 (reflV (evec i)) := by
  rw [clRefl, cle, CliffordAlgebra.map_apply_ι]
  rfl

theorem clRefl_cle0 : clRefl (cle 0) = cle 0 := by
  rw [clRefl_cle, cle]
  congr 1
  funext j
  fin_cases j <;> simp [reflV, evec]

theorem clRefl_cle1 : clRefl (cle 1) = -cle 1 := by
  rw [clRefl_cle, cle, ← map_neg]
  congr 1
  funext j
  fin_cases j <;> simp [reflV, evec]

theorem clRefl_cle2 : clRefl (cle 2) = cle 2 := by
  rw [clRefl_cle, cle]
  congr 1
  funext j
  fin_cases j <;> simp [reflV, evec]

/-- **E4 (Task-9 side).**  Reversing the orientation of `V` flips the pseudoscalar. -/
theorem clRefl_omega : clRefl omega = -omega := by
  rw [omega, map_mul, map_mul, clRefl_cle0, clRefl_cle1, clRefl_cle2, mul_neg, neg_mul,
    ← omega]

/-! ## The time reflection acts trivially on `V` -/

/-- The time reflection restricts to the identity on the spatial part. -/
theorem timeRefl_restrict_V (v : Fin 3 → ℝ) : (timeRefl ((0 : ℝ), v)).2 = v := rfl

/-- The Clifford automorphism induced by the spatial part of `timeRefl` is the identity, so
the pseudoscalar is unchanged. -/
theorem clTimeRefl_omega :
    CliffordAlgebra.map (QuadraticMap.Isometry.id q3) omega = omega := by
  rw [CliffordAlgebra.map_id]
  rfl

/-! ## Both reflections flip `⋆` -/

theorem spatialRefl_flips_hodge :
    hodgeStar.comp (wedgeMap (spatialReflI : Spin →ₗ[ℝ] Spin))
      = -((wedgeMap (spatialReflI : Spin →ₗ[ℝ] Spin)).comp hodgeStar) :=
  hodge_anti_equivariant
    (BS_of_NS_preserving (F := (spatialReflI : Spin →ₗ[ℝ] Spin)) spatialReflI_NS)
    spatialReflI_det

theorem timeRefl_flips_hodge :
    hodgeStar.comp (wedgeMap (timeRefl : Spin →ₗ[ℝ] Spin))
      = -((wedgeMap (timeRefl : Spin →ₗ[ℝ] Spin)).comp hodgeStar) :=
  hodge_anti_equivariant
    (BS_of_NS_preserving (F := (timeRefl : Spin →ₗ[ℝ] Spin)) timeRefl_NS)
    timeRefl_det

/-! ## E4 : the verdict -/

/-- The four admissible outcomes of the `ℤ₂` comparison, as required by the task. -/
inductive Z2BridgeStatus
  | SAME_DISCRETE_CHOICE
  | CANONICALLY_LINKED_BUT_DISTINCT
  | INDEPENDENT_Z2_CHOICES
  | UNRESOLVED
  deriving DecidableEq, Repr

/-- **E4 (main).**  The comparison, proved on explicit witnesses:

* the spatial reflection flips **both** `⋆` and `ω`;
* the time reflection flips `⋆` while acting as the identity on `V`, so it leaves the
  Task-9 pseudoscalar datum untouched.

Hence the two sign ambiguities are not carried by the same discrete datum. -/
theorem orientation_z2_comparison :
    (hodgeStar.comp (wedgeMap (spatialReflI : Spin →ₗ[ℝ] Spin))
        = -((wedgeMap (spatialReflI : Spin →ₗ[ℝ] Spin)).comp hodgeStar)
      ∧ clRefl omega = -omega)
    ∧ (hodgeStar.comp (wedgeMap (timeRefl : Spin →ₗ[ℝ] Spin))
        = -((wedgeMap (timeRefl : Spin →ₗ[ℝ] Spin)).comp hodgeStar)
      ∧ (∀ v : Fin 3 → ℝ, (timeRefl ((0 : ℝ), v)).2 = v)
      ∧ CliffordAlgebra.map (QuadraticMap.Isometry.id q3) omega = omega) :=
  ⟨⟨spatialRefl_flips_hodge, clRefl_omega⟩,
    timeRefl_flips_hodge, timeRefl_restrict_V, clTimeRefl_omega⟩

/-- The recorded Phase-IV verdict for the `ℤ₂` comparison. -/
def orientationBridgeStatus : Z2BridgeStatus :=
  Z2BridgeStatus.CANONICALLY_LINKED_BUT_DISTINCT

/-- The link, in the direction in which it does hold: once the time direction (equivalently
the intrinsic unit and the cone) is fixed, the `𝒮`-orientation restricts to a
`V`-orientation through `volS(1_𝒮, ·, ·, ·)`, which is the Euclidean volume of `V`. -/
theorem orientation_link_through_unit (a b c : Fin 3 → ℝ) :
    volS sOne ((0 : ℝ), a) ((0 : ℝ), b) ((0 : ℝ), c)
      = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)
        + a 2 * (b 0 * c 1 - b 1 * c 0) :=
  volS_unit_slice a b c

end Task11
