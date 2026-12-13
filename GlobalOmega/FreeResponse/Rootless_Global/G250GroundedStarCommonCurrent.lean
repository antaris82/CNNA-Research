import Rootless_Global.G236FiniteCofiniteSiblingBridge
import Rootless_Global.G237FiniteFullSiblingCurrentBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-! # G250 — Grounded star: common-mode current and power balance

The finite star potential with parent value `m` and child values `g` is read
as a circuit.  `m = mean` is the floating (free) node.  Any other `m` is a
node held by an external source: a common-mode voltage `V = m - mean` drives
the net current `I = k·V` through `k` parallel unit edges.

No dynamics and no time is postulated.  The sibling potential has zero drop
on the parent edge, so for `m ≠ mean` Kirchhoff's node law fails at the
parent: the current `I` is supplied from outside. -/

/-- Common-mode voltage of the held star node. -/
def omegaStarCommonVoltage (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) : QStar :=
  m + -omegaSiblingMean v cs g

/-- Net current from the parent into the observed children. -/
def omegaStarCommonCurrent (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) : QStar :=
  natCast (countL cs) * omegaStarCommonVoltage v cs g m

/-- The common current is the actual sum of the edge drops of the held
    star potential. -/
theorem omegaStarCommonCurrent_eq_edgeSum
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    sumL cs (fun c => omegaEdgeDrop TreeN.zero
      (omegaSiblingFinitePotential v cs
        (fun c => g (omegaStep TreeN.zero v c)) m) (v, c)) =
      omegaStarCommonCurrent v cs g m := by
  have hs : sumL cs (fun c => omegaEdgeDrop TreeN.zero
      (omegaSiblingFinitePotential v cs
        (fun c => g (omegaStep TreeN.zero v c)) m) (v, c)) =
      sumL cs (fun c => m + -g (omegaStep TreeN.zero v c)) := by
    apply sumL_congr
    intro c hc
    rw [omegaSiblingFinitePotential_drop v cs hcs _ m c hc]
    exact CRing.neg_sub' m (g (omegaStep TreeN.zero v c))
  rw [hs]
  exact omegaFiniteFullSibling_netCurrent_meanShift v cs hne g m

/-- **Floating node ⇔ no net current.** -/
theorem omegaStarCommonCurrent_zero_iff
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    omegaStarCommonCurrent v cs g m = 𝟘 ↔ m = omegaSiblingMean v cs g := by
  constructor
  · intro h
    have hk : (natCast (countL cs) : QStar) ≠ 𝟘 :=
      LocalStar.ne_zero_of_pos (omegaFiniteCountPositive cs hne)
    exact (sub_eq_zero_iff m (omegaSiblingMean v cs g)).mp
      (eq_zero_of_mul_eq_zero_left hk h)
  · intro h
    unfold omegaStarCommonCurrent omegaStarCommonVoltage
    rw [h, add_neg_cancel, mul_zero]

/-- **Power balance.**  Held energy = free (differential-mode) energy plus
    the common-mode power `V·I`. -/
theorem omegaStarPowerBalance
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    sumL cs (fun c =>
      (m + -g (omegaStep TreeN.zero v c)) *
      (m + -g (omegaStep TreeN.zero v c))) =
      omegaSiblingMeanEnergy v cs g +
        omegaStarCommonVoltage v cs g m * omegaStarCommonCurrent v cs g m := by
  rw [omegaFiniteCofiniteSibling_variance v cs hne g m]
  unfold omegaStarCommonCurrent omegaStarCommonVoltage
  rw [mul_left_comm (natCast (countL cs))]

/-- `I² = k · (V·I)`: the common-mode power is `I²/k`, the loss of the
    current `I` in the parallel resistance `1/k`. -/
theorem omegaStarCommonCurrent_sq
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    omegaStarCommonCurrent v cs g m * omegaStarCommonCurrent v cs g m =
      natCast (countL cs) *
        (omegaStarCommonVoltage v cs g m * omegaStarCommonCurrent v cs g m) := by
  unfold omegaStarCommonCurrent
  rw [mul_assoc, mul_left_comm (omegaStarCommonVoltage v cs g m)]

/-- **Energy bounds the current only up to the factor `k`:**
    `I² ≤ k · E`. -/
theorem omegaStarCommonCurrent_sq_le
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    omegaStarCommonCurrent v cs g m * omegaStarCommonCurrent v cs g m ≤
      natCast (countL cs) *
        sumL cs (fun c =>
          (m + -g (omegaStep TreeN.zero v c)) *
          (m + -g (omegaStep TreeN.zero v c))) := by
  rw [omegaStarCommonCurrent_sq, omegaStarPowerBalance v cs hne g m]
  apply mul_le_mul_of_nonneg_left (natCast_nonneg (countL cs))
  have hfree : 𝟘 ≤ omegaSiblingMeanEnergy v cs g := by
    unfold omegaSiblingMeanEnergy
    apply sumL_nonneg
    intro c _
    exact mul_self_nonneg _
  have h := add_le_add_left
    (omegaStarCommonVoltage v cs g m * omegaStarCommonCurrent v cs g m) hfree
  rw [add_zero, add_comm] at h
  exact h

/-- **The factor `k` is sharp: bounded energy, unbounded current.**
    With zero boundary values, `k = q²` observed children and held value
    `m = 1/q`, the energy is exactly `1` and the net current is exactly
    `q`. -/
theorem omegaStarUnitEnergy_current
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (q : QStar) (hq : q ≠ 𝟘)
    (hk : (natCast (countL cs) : QStar) = q * q) :
    sumL cs (fun _ =>
      (inv q + -(𝟘 : QStar)) *
      (inv q + -(𝟘 : QStar))) = 𝟙 ∧
    omegaStarCommonCurrent v cs (fun _ => 𝟘) (inv q) = q := by
  have hmean : omegaSiblingMean v cs (fun _ => (𝟘 : QStar)) = 𝟘 := by
    unfold omegaSiblingMean omegaFiniteMean
    rw [omegaFiniteSumConstant, mul_zero, mul_zero]
  constructor
  · have hs : sumL cs (fun _ =>
        (inv q + -(𝟘 : QStar)) *
        (inv q + -(𝟘 : QStar))) =
        sumL cs (fun _ => inv q * inv q) := by
      apply sumL_congr
      intro _ _
      rw [neg_zero, add_zero]
    rw [hs, omegaFiniteSumConstant, hk, mul_mul_mul_comm,
      LocalStar.mul_inv_self hq, mul_one]
  · unfold omegaStarCommonCurrent omegaStarCommonVoltage
    rw [hmean, neg_zero, add_zero, hk, mul_assoc,
      LocalStar.mul_inv_self hq, mul_one]

end Rootless
end LocalStar
