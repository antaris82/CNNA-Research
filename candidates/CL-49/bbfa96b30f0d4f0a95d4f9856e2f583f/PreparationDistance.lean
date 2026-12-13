import Phase3_0147.PreparationRule

/-!
# CL-49 — quantitative preparation distance from the four-reflection sign defect (P55)

`Phase3_0147.PreparationRule` builds the rank-two preparation `P = p3rqPrepare z` onto the
orthonormal inlet and held modes and the four-reflection word `W = p3rqPrepareWord z`, and shows
that `W` acts as `I - 2P` on pairings (`p3rq_prepare_word_pair`) and that `W x = -x` exactly when
`P x = x` (`p3rq_word_selects_preparation`).  This file makes the selection quantitative in the
native energy completion.

* `p3rq_prepare_pair`: `⟨w, P x⟩ = ⟨x, i₀⟩⟨w, i₀⟩ + ⟨x, h⟩⟨w, h⟩`.
* `p3rq_prepare_selfadjoint` and `p3rq_prepare_idem`: `P` is a self-adjoint idempotent.
* `p3rq_prepare_residual_orth`: `x - P x` is orthogonal to every `y` with `P y = y`.
* `p3rq_sign_defect_vector`: `W x + x = 2 (x - P x)`.
* `p3rq_sign_defect_energy`: `E(W x + x) = 4 E(x - P x)`.
* `p3rq_prepare_pythagoras`: `E(x - y) = E(x - P x) + E(P x - y)` for `P y = y`.
* `p3rq_prepare_nearest`: `E(x - P x) ≤ E(x - y)` for `P y = y`.
* `p3rq_sign_defect_distance`: `P x` lies in `ran P`, it is an energy-nearest point of `ran P`, and
  the sign-defect energy is four times that least squared distance.  So the energy distance from
  `x` to `ran P` is half the energy norm of the sign defect `W x + x`.

`E` is the completion pairing on the diagonal; no square root is taken, and no external Hilbert
realization is used.
-/

open CSR CRing TField TreeR LocalStar.PolyId

namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "i0" => (fun z => p3daBinaryMode (oZ z) [])
local notation "Pp" => p3rqPrepare
local notation "Wp" => p3rqPrepareWord
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "F" => TreeR QStar

private def k0 : TreeN := TreeN.zero
private def k1 : TreeN := TreeN.succ k0
private def k2 : TreeN := TreeN.succ k1
private def k3 : TreeN := TreeN.succ k2

private theorem cl49_defect_ring {K : Type} [CRing K] (a b : K) :
    (a + -((𝟙 + 𝟙) * b)) + a = (𝟙 + 𝟙) * (a + -b) :=
  polyCheck_sound (ρ := lookup [a,b])
    (show polyCheck ((PE.var k0 + -((PE.one + PE.one) * PE.var k1)) + PE.var k0)
      ((PE.one + PE.one) * (PE.var k0 + -(PE.var k1))) = true from by decide +kernel)

private theorem cl49_pyth_ring {K : Type} [CRing K] (a b c d : K) :
    (a + -b) + -(b + -c) = ((a + -d) + -(d + -d)) + ((d + -b) + -(b + -c)) :=
  polyCheck_sound (ρ := lookup [a,b,c,d])
    (show polyCheck ((PE.var k0 + -(PE.var k1)) + -(PE.var k1 + -(PE.var k2)))
      (((PE.var k0 + -(PE.var k3)) + -(PE.var k3 + -(PE.var k3))) +
        ((PE.var k3 + -(PE.var k1)) + -(PE.var k1 + -(PE.var k2)))) = true from by decide +kernel)

private theorem cl49_hold_inlet (z : TreeZ) : ip (oZ z) (hld z) (i0 z) = 𝟘 :=
  p3da_binary_mode_orth _ _ _ (by intro h; cases h)

private theorem cl49_inlet_hold (z : TreeZ) : ip (oZ z) (i0 z) (hld z) = 𝟘 :=
  p3da_binary_mode_orth _ _ _ (by intro h; cases h)

/-- The preparation on pairings: `⟨w, P x⟩ = ⟨x, i₀⟩⟨w, i₀⟩ + ⟨x, h⟩⟨w, h⟩`. -/
theorem p3rq_prepare_pair (z : TreeZ) (w x : H (oZ z)) :
    ip (oZ z) w (Pp z x) =
      ip (oZ z) x (i0 z) * ip (oZ z) w (i0 z) + ip (oZ z) x (hld z) * ip (oZ z) w (hld z) := by
  unfold p3rqPrepare
  rw [cnna_binary_shell_rank_one, cnna_binary_shell_rank_one,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]

/-- `P` is self-adjoint for the completion pairing. -/
theorem p3rq_prepare_selfadjoint (z : TreeZ) (w x : H (oZ z)) :
    ip (oZ z) w (Pp z x) = ip (oZ z) (Pp z w) x := by
  rw [omegaHaarCompletion_pair_comm _ (Pp z w) x, p3rq_prepare_pair, p3rq_prepare_pair,
    mul_comm (ip (oZ z) x (i0 z)), mul_comm (ip (oZ z) x (hld z))]

/-- `P` is idempotent. -/
theorem p3rq_prepare_idem (z : TreeZ) (x : H (oZ z)) : Pp z (Pp z x) = Pp z x := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [p3rq_prepare_pair z w (Pp z x), p3rq_prepare_pair z w x,
    omegaHaarCompletion_pair_comm _ (Pp z x) (i0 z), omegaHaarCompletion_pair_comm _ (Pp z x) (hld z),
    p3rq_prepare_pair z (i0 z) x, p3rq_prepare_pair z (hld z) x, p3da_binary_mode_unit,
    p3da_binary_mode_unit, cl49_hold_inlet, cl49_inlet_hold, mul_one, mul_zero, add_zero,
    mul_zero, mul_one, zero_add]

/-- A vector fixed by `P` pairs with `x` as with `P x`. -/
theorem p3rq_prepare_fixed_pair (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (Pp z x) y = ip (oZ z) x y := by
  rw [← p3rq_prepare_selfadjoint, hy]

/-- The residual `x - P x` is orthogonal to `ran P`. -/
theorem p3rq_prepare_residual_orth (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (D (oZ z) x (Pp z x)) y = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_left, p3rq_prepare_fixed_pair z x y hy, add_neg_cancel]

/-- **Sign defect as a vector.**  `W x + x = 2 (x - P x)`. -/
theorem p3rq_sign_defect_vector (z : TreeZ) (x : H (oZ z)) :
    omegaHaarCompletion_add (oZ z) (Wp z x) x = S (oZ z) omegaRealTwo (D (oZ z) x (Pp z x)) := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [omegaHaarCompletion_pair_add_right, p3rq_prepare_word_pair,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right]
  exact cl49_defect_ring _ _

/-- **Sign-defect energy.**  `E(W x + x) = 4 E(x - P x)`. -/
theorem p3rq_sign_defect_energy (z : TreeZ) (x : H (oZ z)) :
    ip (oZ z) (omegaHaarCompletion_add (oZ z) (Wp z x) x) (omegaHaarCompletion_add (oZ z) (Wp z x) x) =
      (omegaRealTwo * omegaRealTwo) * ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) := by
  rw [p3rq_sign_defect_vector, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, mul_assoc]

/-- **Pythagoras for the preparation.**  For `P y = y`,
`E(x - y) = E(x - P x) + E(P x - y)`. -/
theorem p3rq_prepare_pythagoras (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (D (oZ z) x y) (D (oZ z) x y) =
      ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) +
        ip (oZ z) (D (oZ z) (Pp z x) y) (D (oZ z) (Pp z x) y) := by
  have hPP : ip (oZ z) (Pp z x) (Pp z x) = ip (oZ z) x (Pp z x) := by
    rw [← p3rq_prepare_selfadjoint, p3rq_prepare_idem]
  have hPx : ip (oZ z) (Pp z x) x = ip (oZ z) x (Pp z x) := omegaHaarCompletion_pair_comm _ _ _
  have hPy : ip (oZ z) (Pp z x) y = ip (oZ z) x y := p3rq_prepare_fixed_pair z x y hy
  have hyP : ip (oZ z) y (Pp z x) = ip (oZ z) x y := by
    rw [omegaHaarCompletion_pair_comm, hPy]
  have hyx : ip (oZ z) y x = ip (oZ z) x y := omegaHaarCompletion_pair_comm _ _ _
  simp only [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right]
  rw [hPP, hPx, hPy, hyP, hyx]
  exact cl49_pyth_ring _ _ _ _

/-- **Nearest point.**  `P x` is an energy-nearest point of `ran P`: `E(x - P x) ≤ E(x - y)` for
every `y` with `P y = y`. -/
theorem p3rq_prepare_nearest (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) ≤ ip (oZ z) (D (oZ z) x y) (D (oZ z) x y) := by
  rw [p3rq_prepare_pythagoras z x y hy]
  have h := TreeR.add_le_add_left (ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)))
    (omegaHaarCompletion_pair_nonneg (oZ z) (D (oZ z) (Pp z x) y))
  rw [add_zero] at h
  exact h

/-- **Quantitative preparation distance (CL-49, P55).**  `P x` lies in `ran P`, it is an
energy-nearest point of `ran P` to `x`, and the energy of the sign defect `W x + x` is four times
the least squared energy distance `E(x - P x)`. -/
theorem p3rq_sign_defect_distance (z : TreeZ) (x : H (oZ z)) :
    Pp z (Pp z x) = Pp z x ∧
      (∀ y : H (oZ z), Pp z y = y →
        ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) ≤ ip (oZ z) (D (oZ z) x y) (D (oZ z) x y)) ∧
      ip (oZ z) (omegaHaarCompletion_add (oZ z) (Wp z x) x) (omegaHaarCompletion_add (oZ z) (Wp z x) x) =
        (omegaRealTwo * omegaRealTwo) * ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) :=
  ⟨p3rq_prepare_idem z x, p3rq_prepare_nearest z x, p3rq_sign_defect_energy z x⟩

end LocalStar.Rootless
