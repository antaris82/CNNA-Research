import Rootless_Global.G70FiniteOrthogonality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-! # G244 — State functions and process quantities on Ω

A *state* is a potential; a *process* is a finite list of increments.
The primitive energy on a finite edge list is a **state function**: its
total change along any process depends only on the two end states.
The accumulated step energy (the discrete quadratic variation) is a
**process quantity**: processes with identical end states have different
step energies, and for every bounded-energy target the step energy can
be made smaller than any positive rational by subdividing the process.
All statements are exact identities over `QStar`.  No time parameter and
no dynamical law is assumed. -/

theorem omegaStateDrop_scale (s : QStar)
    (U : OmegaNode TreeN.zero → QStar) (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (fun x => s * U x) e =
      s * omegaEdgeDrop TreeN.zero U e := by
  change s * U e.1 + -(s * U (omegaStep TreeN.zero e.1 e.2)) =
    s * (U e.1 + -U (omegaStep TreeN.zero e.1 e.2))
  rw [left_distrib, mul_neg]

/-- Homogeneity of degree two. -/
theorem omegaStateEnergy_scale (s : QStar)
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun x => s * U x) F =
      (s * s) * omegaEnergyOn TreeN.zero U F := by
  unfold omegaEnergyOn
  rw [← sumL_mul_left]
  apply sumL_congr
  intro e _
  unfold omegaEdgeCost
  rw [omegaStateDrop_scale]
  exact mul_mul_mul_comm s _ s _

theorem omegaStateEnergy_neg
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun x => -U x) F =
      omegaEnergyOn TreeN.zero U F := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e _
  unfold omegaEdgeCost
  change (-U e.1 + - -U (omegaStep TreeN.zero e.1 e.2)) *
      (-U e.1 + - -U (omegaStep TreeN.zero e.1 e.2)) =
    (U e.1 + -U (omegaStep TreeN.zero e.1 e.2)) *
      (U e.1 + -U (omegaStep TreeN.zero e.1 e.2))
  rw [← neg_add, neg_mul_neg]

/-- One step: energy change = twice the cross energy + step energy. -/
theorem omegaStateEnergy_step
    (U D : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun x => U x + D x) F =
      omegaEnergyOn TreeN.zero U F +
        (𝟙 + 𝟙) * omegaFiniteCrossEnergy TreeN.zero F U D +
        omegaEnergyOn TreeN.zero D F := by
  have h := omegaEnergyOn_add_scaled TreeN.zero F U D (𝟙 : QStar)
  have hf : (fun x => U x + 𝟙 * D x) = (fun x => U x + D x) := by
    funext x
    rw [one_mul]
  rw [hf, one_mul, one_mul] at h
  exact h

private theorem omegaStepAlgebra (e a b : QStar) :
    e + a + b + -e = a + b := by
  rw [add_assoc e a b, add_comm e (a + b)]
  exact CRing.add_sub_cancel_right (a + b) e

/-! ## Processes -/

/-- End state of a process: start state plus all increments. -/
def omegaProcessEnd :
    List (OmegaNode TreeN.zero → QStar) →
      (OmegaNode TreeN.zero → QStar) → (OmegaNode TreeN.zero → QStar)
  | [], U => U
  | D :: r, U => omegaProcessEnd r (fun x => U x + D x)

/-- Accumulated step energy (discrete quadratic variation). -/
def omegaProcessStepEnergy (F : List (OmegaOrientedEdge TreeN.zero))
    (steps : List (OmegaNode TreeN.zero → QStar)) : QStar :=
  sumL steps (fun D => omegaEnergyOn TreeN.zero D F)

/-- Accumulated energy change, step by step. -/
def omegaProcessEnergyChange (F : List (OmegaOrientedEdge TreeN.zero)) :
    List (OmegaNode TreeN.zero → QStar) →
      (OmegaNode TreeN.zero → QStar) → QStar
  | [], _ => 𝟘
  | D :: r, U =>
      (omegaEnergyOn TreeN.zero (fun x => U x + D x) F +
        -omegaEnergyOn TreeN.zero U F) +
      omegaProcessEnergyChange F r (fun x => U x + D x)

/-- Accumulated cross energy between the current state and the increment. -/
def omegaProcessCrossWork (F : List (OmegaOrientedEdge TreeN.zero)) :
    List (OmegaNode TreeN.zero → QStar) →
      (OmegaNode TreeN.zero → QStar) → QStar
  | [], _ => 𝟘
  | D :: r, U =>
      omegaFiniteCrossEnergy TreeN.zero F U D +
      omegaProcessCrossWork F r (fun x => U x + D x)

/-- **Energy is a state function.**  The accumulated energy change of any
    process equals the energy difference of its two end states. -/
theorem omegaProcessEnergyChange_endpoints
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∀ (steps : List (OmegaNode TreeN.zero → QStar))
      (U : OmegaNode TreeN.zero → QStar),
      omegaProcessEnergyChange F steps U =
        omegaEnergyOn TreeN.zero (omegaProcessEnd steps U) F +
          -omegaEnergyOn TreeN.zero U F
  | [], U => (add_neg_cancel _).symm
  | D :: r, U => by
      change (omegaEnergyOn TreeN.zero (fun x => U x + D x) F +
          -omegaEnergyOn TreeN.zero U F) +
          omegaProcessEnergyChange F r (fun x => U x + D x) =
        omegaEnergyOn TreeN.zero
          (omegaProcessEnd r (fun x => U x + D x)) F +
          -omegaEnergyOn TreeN.zero U F
      rw [omegaProcessEnergyChange_endpoints F r (fun x => U x + D x),
        add_comm]
      exact CRing.sub_add_sub _ _ _

/-- **Balance.**  Energy change = twice the accumulated cross work
    + accumulated step energy. -/
theorem omegaProcessEnergyChange_balance
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∀ (steps : List (OmegaNode TreeN.zero → QStar))
      (U : OmegaNode TreeN.zero → QStar),
      omegaProcessEnergyChange F steps U =
        (𝟙 + 𝟙) * omegaProcessCrossWork F steps U +
          omegaProcessStepEnergy F steps
  | [], _ => by
      change (𝟘 : QStar) = (𝟙 + 𝟙) * 𝟘 + 𝟘
      rw [mul_zero, add_zero]
  | D :: r, U => by
      change (omegaEnergyOn TreeN.zero (fun x => U x + D x) F +
          -omegaEnergyOn TreeN.zero U F) +
          omegaProcessEnergyChange F r (fun x => U x + D x) =
        (𝟙 + 𝟙) * (omegaFiniteCrossEnergy TreeN.zero F U D +
          omegaProcessCrossWork F r (fun x => U x + D x)) +
        (omegaEnergyOn TreeN.zero D F + omegaProcessStepEnergy F r)
      have hstep : omegaEnergyOn TreeN.zero (fun x => U x + D x) F +
          -omegaEnergyOn TreeN.zero U F =
          (𝟙 + 𝟙) * omegaFiniteCrossEnergy TreeN.zero F U D +
            omegaEnergyOn TreeN.zero D F := by
        rw [omegaStateEnergy_step U D F]
        exact omegaStepAlgebra _ _ _
      rw [hstep, omegaProcessEnergyChange_balance F r (fun x => U x + D x),
        left_distrib]
      exact add_add_add_comm _ _ _ _

/-! ## Step energy is not a state function -/

/-- A detour `W, -W` returns to the same end state. -/
theorem omegaProcess_detour_end
    (U D W : OmegaNode TreeN.zero → QStar) :
    omegaProcessEnd [D, W, fun x => -W x] U = omegaProcessEnd [D] U := by
  funext x
  change U x + D x + W x + -W x = U x + D x
  exact CRing.add_sub_cancel_right _ _

/-- The detour costs exactly twice the step energy of `W`. -/
theorem omegaProcess_detour_stepEnergy
    (F : List (OmegaOrientedEdge TreeN.zero))
    (D W : OmegaNode TreeN.zero → QStar) :
    omegaProcessStepEnergy F [D, W, fun x => -W x] =
      omegaProcessStepEnergy F [D] +
        (omegaEnergyOn TreeN.zero W F + omegaEnergyOn TreeN.zero W F) := by
  change omegaEnergyOn TreeN.zero D F +
      (omegaEnergyOn TreeN.zero W F +
        (omegaEnergyOn TreeN.zero (fun x => -W x) F + 𝟘)) =
    (omegaEnergyOn TreeN.zero D F + 𝟘) +
      (omegaEnergyOn TreeN.zero W F + omegaEnergyOn TreeN.zero W F)
  rw [omegaStateEnergy_neg, add_zero, add_zero]

/-- **Step energy is a process quantity.**  Whenever some increment `W`
    has nonzero energy on `F`, two processes with the same start and the
    same end state have different step energies. -/
theorem omegaProcessStepEnergy_not_state_function
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U D W : OmegaNode TreeN.zero → QStar)
    (hW : omegaEnergyOn TreeN.zero W F ≠ 𝟘) :
    omegaProcessEnd [D, W, fun x => -W x] U = omegaProcessEnd [D] U ∧
    omegaProcessStepEnergy F [D, W, fun x => -W x] ≠
      omegaProcessStepEnergy F [D] := by
  refine ⟨omegaProcess_detour_end U D W, ?_⟩
  intro h
  rw [omegaProcess_detour_stepEnergy F D W] at h
  have h0 : omegaEnergyOn TreeN.zero W F + omegaEnergyOn TreeN.zero W F = 𝟘 := by
    have h' : omegaProcessStepEnergy F [D] +
        (omegaEnergyOn TreeN.zero W F + omegaEnergyOn TreeN.zero W F) =
        omegaProcessStepEnergy F [D] + 𝟘 := by
      rw [add_zero]
      exact h
    exact add_left_cancel h'
  have hnn := omegaEnergyOn_nonneg TreeN.zero W F
  have hle : omegaEnergyOn TreeN.zero W F ≤ 𝟘 := by
    have := TOField.le_add_of_nonneg_right
      (x := omegaEnergyOn TreeN.zero W F) hnn
    rw [h0] at this
    exact this
  exact hW (TOField.le_antisymm hle hnn)

/-! ## The quasi-static limit -/

/-- `n` equal increments. -/
def omegaRepeatSteps :
    TreeN → (OmegaNode TreeN.zero → QStar) →
      List (OmegaNode TreeN.zero → QStar)
  | [], _ => []
  | _ :: n, D => D :: omegaRepeatSteps n D

theorem omegaRepeatSteps_end (D : OmegaNode TreeN.zero → QStar) :
    ∀ (n : TreeN) (U : OmegaNode TreeN.zero → QStar)
      (x : OmegaNode TreeN.zero),
      omegaProcessEnd (omegaRepeatSteps n D) U x = U x + natCast n * D x
  | [], U, x => by
      change U x = U x + 𝟘 * D x
      rw [zero_mul, add_zero]
  | c :: n, U, x => by
      change omegaProcessEnd (omegaRepeatSteps n D) (fun y => U y + D y) x =
        U x + natCast (c :: n) * D x
      rw [omegaRepeatSteps_end D n (fun y => U y + D y) x, natCast_cons,
        right_distrib, one_mul, add_assoc]

theorem omegaRepeatSteps_stepEnergy
    (F : List (OmegaOrientedEdge TreeN.zero))
    (D : OmegaNode TreeN.zero → QStar) :
    ∀ n : TreeN,
      omegaProcessStepEnergy F (omegaRepeatSteps n D) =
        natCast n * omegaEnergyOn TreeN.zero D F
  | [] => by
      change (𝟘 : QStar) = 𝟘 * omegaEnergyOn TreeN.zero D F
      rw [zero_mul]
  | c :: n => by
      change omegaEnergyOn TreeN.zero D F +
          omegaProcessStepEnergy F (omegaRepeatSteps n D) =
        natCast (c :: n) * omegaEnergyOn TreeN.zero D F
      rw [omegaRepeatSteps_stepEnergy F D n, natCast_cons, right_distrib,
        one_mul]

/-- **Quasi-static limit.**  Every bounded-energy state `U` is reached
    from the zero state by an explicit process of equal steps whose
    accumulated step energy is at most any prescribed positive rational
    `δ` on every finite duplicate-free edge list.  The number of steps is
    `archBound (M / δ) + 1`. -/
theorem omegaProcess_quasistatic
    (U : OmegaNode TreeN.zero → QStar) (M δ : QStar)
    (hM : omegaEnergyBound TreeN.zero U M) (hδ : 𝟘 < δ) :
    ∃ steps : List (OmegaNode TreeN.zero → QStar),
      (∀ x, omegaProcessEnd steps (fun _ => 𝟘) x = U x) ∧
      (∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
        omegaProcessStepEnergy F steps ≤ δ) := by
  let n : TreeN := archBound (M * inv δ)
  let t : QStar := natCast (UnitChild.only :: n)
  have ht1 : t = 𝟙 + natCast n := natCast_cons UnitChild.only n
  have hnt : (natCast n : QStar) ≤ t := by
    rw [ht1, add_comm]
    exact TOField.le_add_of_nonneg_right TOField.zero_le_one
  have htpos : 𝟘 < t := by
    rw [ht1]
    exact TOField.lt_of_lt_of_le TOField.zero_lt_one
      (TOField.le_add_of_nonneg_right (TOField.natCast_nonneg n))
  have htne : t ≠ 𝟘 := (TOField.ne_of_lt htpos).symm
  have hδne : δ ≠ 𝟘 := (TOField.ne_of_lt hδ).symm
  have hitnn : 𝟘 ≤ inv t := TOField.le_of_lt (TOField.inv_pos htpos)
  refine ⟨omegaRepeatSteps (UnitChild.only :: n) (fun x => inv t * U x), ?_, ?_⟩
  · intro x
    rw [omegaRepeatSteps_end]
    change 𝟘 + t * (inv t * U x) = U x
    rw [zero_add, ← mul_assoc, LocalStar.mul_inv_self htne, one_mul]
  · intro F hF
    rw [omegaRepeatSteps_stepEnergy, omegaStateEnergy_scale]
    change t * ((inv t * inv t) * omegaEnergyOn TreeN.zero U F) ≤ δ
    have hEq : t * ((inv t * inv t) * omegaEnergyOn TreeN.zero U F) =
        inv t * omegaEnergyOn TreeN.zero U F := by
      rw [mul_assoc (inv t) (inv t), ← mul_assoc t (inv t),
        LocalStar.mul_inv_self htne, one_mul]
    rw [hEq]
    have h1 : inv t * omegaEnergyOn TreeN.zero U F ≤ inv t * M :=
      TOField.mul_le_mul_of_nonneg_left hitnn (hM F hF)
    have hA : M * inv δ ≤ t :=
      TOField.le_trans (TOField.le_archBound (M * inv δ)) hnt
    have hMδ : M ≤ δ * t := by
      have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hδ) hA
      rw [mul_left_comm δ M (inv δ), LocalStar.mul_inv_self hδne,
        mul_one] at h
      exact h
    have h2 := TOField.mul_le_mul_of_nonneg_left hitnn hMδ
    rw [mul_left_comm (inv t) δ t, LocalStar.inv_mul_self htne, mul_one] at h2
    exact TOField.le_trans h1 h2

end Rootless
end LocalStar
