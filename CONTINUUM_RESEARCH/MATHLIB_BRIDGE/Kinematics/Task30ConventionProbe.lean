import Kinematics.CompatibilityImports
import Kinematics.Task11CliffordHodgeBridge

/-!
# Task 30 — convention probes for the comparative construction audit

Task 30 is an analytical comparison of the project's constructions with the corresponding
established constructions.  It adds **no new mathematical layer**.  This module contains only
the few small formal checks that Task 30 needs in order to *locate exactly* where a sign in
the Hodge/Clifford comparison comes from, rather than dismissing it as "just a convention".

The project's bridge theorem (Task 11) reads

`Task11.iota_hodgeStar : ι(⋆α) = -(ω · ι(α))`

with `ι(1 ∧ e_i) = -e_i`, `ι(e_i ∧ e_j) = -(e_i e_j)`, and `ω = e₀e₁e₂`.  Textbook statements
of the same fact ("Hodge duality on bivectors is multiplication by the pseudoscalar") use the
*unsigned* embedding `e_μ ∧ e_ν ↦ e_μ e_ν`.  The probes below decide which of the candidate
conventions is responsible for the minus sign:

* `iotaStd_one_bvec`, `iotaStd_bvec_bvec` — `iotaStd = -ι` is exactly the textbook embedding;
* `iotaStd_hodgeStar` — the bridge sign is **unchanged** by that embedding sign, so the
  embedding convention is *not* the origin of the minus sign;
* `iota_hodgeStar_right` — left versus right multiplication by `ω` is immaterial (`ω` is
  central in `Cl₃`), so the multiplication side is *not* the origin either;
* `iota_negHodgeStar` — reversing the orientation datum (`⋆ ↦ -⋆`, i.e. `volS ↦ -volS`)
  **does** flip the sign.

Conclusion recorded by these probes: the minus sign in the project's Hodge/Clifford bridge is
the *orientation* convention (the sign of `volS` relative to the ordering `ω = e₀e₁e₂`), and
nothing else.
-/

noncomputable section

open Task9 Task10

namespace Task30

/-- The textbook-normalized bivector embedding `Λ²𝒮 → Cl₃(ℝ)`:
`1 ∧ e_i ↦ e_i`, `e_i ∧ e_j ↦ e_i e_j`.  It differs from the project's `ι` by a global sign. -/
def iotaStd : (⋀[ℝ]^2 Spin) →ₗ[ℝ] Cl3 := -Task11.iota

@[simp] theorem iotaStd_apply (z : ⋀[ℝ]^2 Spin) : iotaStd z = -Task11.iota z := rfl

/-- The textbook normalization on boost bivectors. -/
theorem iotaStd_one_bvec (i : Fin 3) : iotaStd (wedge sOne (bvec i)) = cle i := by
  rw [iotaStd_apply, Task11.iota_one_bvec, neg_neg]

/-- The textbook normalization on rotation bivectors. -/
theorem iotaStd_bvec_bvec {i j : Fin 3} (h : i ≠ j) :
    iotaStd (wedge (bvec i) (bvec j)) = cle i * cle j := by
  rw [iotaStd_apply, Task11.iota_bvec_bvec h, neg_neg]

/-- **Probe 1.**  The global sign of the embedding cancels: the bridge relation is the same
for the textbook embedding as for the project's `ι`.  Hence the embedding convention is not
the origin of the minus sign. -/
theorem iotaStd_hodgeStar (z : ⋀[ℝ]^2 Spin) :
    iotaStd (hodgeStar z) = -(omega * iotaStd z) := by
  simp only [iotaStd_apply, Task11.iota_hodgeStar, mul_neg, neg_neg]

/-- **Probe 2.**  Left and right multiplication by the pseudoscalar agree (`ω` is central),
so the multiplication side is not the origin of the minus sign either. -/
theorem iota_hodgeStar_right (z : ⋀[ℝ]^2 Spin) :
    Task11.iota (hodgeStar z) = -(Task11.iota z * omega) := by
  rw [Task11.iota_hodgeStar, omega_central]

/-- **Probe 3.**  Reversing the orientation datum (`⋆ ↦ -⋆`) flips the bridge sign to `+ω`.
This isolates the orientation convention as the exact origin of the sign. -/
theorem iota_negHodgeStar (z : ⋀[ℝ]^2 Spin) :
    Task11.iota ((-hodgeStar) z) = omega * Task11.iota z := by
  show Task11.iota (-(hodgeStar z)) = _
  rw [map_neg, Task11.iota_hodgeStar, neg_neg]

/-- **Probe 4.**  The same statement in the textbook embedding: with the opposite orientation
the textbook relation `ι(⋆α) = ω · ι(α)` holds on the nose. -/
theorem iotaStd_negHodgeStar (z : ⋀[ℝ]^2 Spin) :
    iotaStd ((-hodgeStar) z) = omega * iotaStd z := by
  simp only [iotaStd_apply]
  show -Task11.iota (-(hodgeStar z)) = _
  rw [map_neg, Task11.iota_hodgeStar]
  simp [mul_neg]

end Task30

end

/-! ## Axiom audit for the Task-30 probes -/

#print axioms Task30.iotaStd_one_bvec
#print axioms Task30.iotaStd_bvec_bvec
#print axioms Task30.iotaStd_hodgeStar
#print axioms Task30.iota_hodgeStar_right
#print axioms Task30.iota_negHodgeStar
#print axioms Task30.iotaStd_negHodgeStar
