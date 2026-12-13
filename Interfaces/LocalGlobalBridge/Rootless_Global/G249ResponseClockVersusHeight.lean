import Rootless_Global.G227GreenDipoleAnchorInvariance
import Rootless_Global.G247ObserverRelativeHeight
import Rootless_Global.G160HeightDualProgress
import Rootless_Global.G17SiblingFreeResponse
import Rootless_Ends.H1e5aBackwardRaySimple

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-! # G249 — Response clock versus longitudinal height

Three candidate notions of "time" are tested against each other.

* **H (height)**: the primitive longitudinal height `omegaHeight`.
* **R (response clock)**: the anchor-independent Green two-pole resistance,
  which equals the primitive distance (G227).
* **C (cycles)**: the effective couplings created by the response between
  observed siblings.

Every pair of nodes has two step counts: `down` (parent steps from the first
node to the confluent) and `up` (parent steps from the second).  The response
clock is `down + up`, the height interval is `up - down`.  Along forward
rays the two agree; inside a height slice they differ.  The response creates
effective cycles between siblings, but a potential has zero circulation
around every cycle.  No physical time is postulated. -/

/-- Parent steps from the first node down to the confluent. -/
def omegaDownSteps (x y : OmegaNode TreeN.zero) : TreeN :=
  (omegaComputedConfluentPath x y).leftLength

/-- Parent steps from the second node down to the confluent. -/
def omegaUpSteps (x y : OmegaNode TreeN.zero) : TreeN :=
  (omegaComputedConfluentPath x y).rightLength

/-- **R = down + up.** -/
theorem omegaResponseClock_steps (x y : OmegaNode TreeN.zero) :
    omegaComputedDistance x y = omegaDownSteps x y + omegaUpSteps x y := rfl

/-- The response clock is the actual anchor-independent Green two-pole
    resistance. -/
theorem omegaResponseClock_green (a x y : OmegaNode TreeN.zero) :
    omegaGreenDipoleQuadratic a x y =
      natCast (omegaDownSteps x y + omegaUpSteps x y) :=
  omegaGreenDipoleQuadratic_eq_distance a x y

/-- **H = up − down**, written without subtraction. -/
theorem omegaHeight_steps (x y : OmegaNode TreeN.zero) :
    omegaHeight TreeN.zero x + TreeZ.ofN (omegaUpSteps x y) =
      omegaHeight TreeN.zero y + TreeZ.ofN (omegaDownSteps x y) := by
  have hl := omegaHeight_parentIter TreeN.zero x (omegaDownSteps x y)
  have hr := omegaHeight_parentIter TreeN.zero y (omegaUpSteps x y)
  have hL : omegaParentIter TreeN.zero x (omegaDownSteps x y) =
      (omegaComputedConfluentPath x y).meet :=
    (omegaComputedConfluentPath x y).leftAt
  have hR : omegaParentIter TreeN.zero y (omegaUpSteps x y) =
      (omegaComputedConfluentPath x y).meet :=
    (omegaComputedConfluentPath x y).rightAt
  rw [hL] at hl
  rw [hR] at hr
  rw [← hl, ← hr, CSR.add_assoc, CSR.add_assoc,
    CSR.add_comm (TreeZ.ofN (omegaDownSteps x y))]

/-- **Causal defect.**  The response clock exceeds the height interval by
    exactly twice the number of down steps:
    `h(x) + R(x,y) = h(y) + 2·down(x,y)`. -/
theorem omegaResponseClock_height_defect (x y : OmegaNode TreeN.zero) :
    omegaHeight TreeN.zero x + TreeZ.ofN (omegaComputedDistance x y) =
      omegaHeight TreeN.zero y +
        TreeZ.ofN (omegaDownSteps x y + omegaDownSteps x y) := by
  rw [omegaResponseClock_steps, TreeN.add_comm (omegaDownSteps x y),
    TreeZ.ofN_add, TreeZ.ofN_add, ← CSR.add_assoc, omegaHeight_steps x y,
    CSR.add_assoc]

/-- **Forward rays: R = H.**  If no down step is needed, the height
    interval equals the response clock. -/
theorem omegaResponseClock_eq_height_forward (x y : OmegaNode TreeN.zero)
    (h : omegaDownSteps x y = TreeN.zero) :
    omegaHeight TreeN.zero y =
      omegaHeight TreeN.zero x + TreeZ.ofN (omegaComputedDistance x y) := by
  have hd := omegaResponseClock_height_defect x y
  rw [h] at hd
  rw [hd]
  change omegaHeight TreeN.zero y =
    omegaHeight TreeN.zero y + TreeZ.ofN (TreeN.zero + TreeN.zero)
  exact (CSR.add_zero _).symm

/-- **Converse: R = H only on forward rays.**  If the response clock equals
    the height interval, then no down step occurs: the second node lies on
    the forward ray of the first.  Together with the previous theorem,
    height is a clock exactly along forward rays. -/
theorem omegaResponseClock_eq_height_only_forward (x y : OmegaNode TreeN.zero)
    (h : omegaHeight TreeN.zero y =
      omegaHeight TreeN.zero x + TreeZ.ofN (omegaComputedDistance x y)) :
    omegaDownSteps x y = TreeN.zero := by
  have hd := omegaResponseClock_height_defect x y
  rw [← h] at hd
  have h0 : TreeZ.ofN TreeN.zero =
      TreeZ.ofN (omegaDownSteps x y + omegaDownSteps x y) := by
    apply CRing.add_left_cancel (a := omegaHeight TreeN.zero y)
    rw [← hd]
    exact CSR.add_zero _
  exact TreeN.eq_zero_of_add_eq_zero_left (TreeZ.ofN_injective h0).symm

/-- **Inside a height slice: H = 0 but R > 0.**  Two different children of
    one node have the same height and positive response clock. -/
theorem omegaSiblings_same_height_positive_clock
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d) :
    omegaHeight TreeN.zero (omegaStep TreeN.zero v c) =
      omegaHeight TreeN.zero (omegaStep TreeN.zero v d) ∧
    (𝟘 : QStar) < natCast (omegaComputedDistance
      (omegaStep TreeN.zero v c) (omegaStep TreeN.zero v d)) :=
  ⟨omegaSiblingSameHeight TreeN.zero v c d,
    omegaComputedDistance_cast_positive _ _
      (omegaHeightOpposition_has_two_matches TreeN.zero v c d hcd).2.2⟩

/-! ## Cycles created by the response -/

/-- **Effective sibling coupling.**  In the finite free star response with
    unit boundary value at child `d` and zero at the other observed
    children, the current on the edge to any other observed child `c` is
    `1/k`.  Every pair of observed siblings is therefore joined by an
    effective edge, although the primitive tree has none. -/
theorem omegaSiblingEffectiveCoupling
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (c d : TreeN) (hc : InL c cs) (hd : InL d cs) (hcd : c ≠ d) :
    omegaEdgeDrop TreeN.zero
      (omegaSiblingFinitePotential v cs (pt d) (omegaFiniteMean cs (pt d)))
      (v, c) = inv (natCast (countL cs)) := by
  have hsum : sumL cs (pt d) = 𝟙 := by
    have h := sumL_pt_mem hcs hd (fun _ => (𝟙 : QStar))
    have he : sumL cs (pt d) = sumL cs (fun x => pt d x * 𝟙) := by
      apply sumL_congr
      intro x _
      rw [mul_one]
    rw [he]
    exact h
  rw [omegaSiblingFinitePotential_drop v cs hcs (pt d) _ c hc,
    CRing.neg_sub' (omegaFiniteMean cs (pt d)) (pt d c), pt_ne hcd,
    neg_zero, add_zero]
  unfold omegaFiniteMean
  rw [hsum, mul_one]

/-- The effective coupling is not zero. -/
theorem omegaSiblingEffectiveCoupling_ne_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (c d : TreeN) (hc : InL c cs) (hd : InL d cs) (hcd : c ≠ d) :
    omegaEdgeDrop TreeN.zero
      (omegaSiblingFinitePotential v cs (pt d) (omegaFiniteMean cs (pt d)))
      (v, c) ≠ 𝟘 := by
  rw [omegaSiblingEffectiveCoupling v cs hcs c d hc hd hcd]
  exact (TOField.ne_of_lt (TOField.inv_pos
    (omegaFiniteCountPositive cs ⟨c, hc⟩))).symm

/-- **No rotation sense.**  The potential drops around any three nodes sum
    to zero: a potential response has zero circulation on every effective
    cycle.  A tick that counts turns therefore cannot be read from
    potentials alone. -/
theorem omegaPotential_cycle_circulation_zero
    (U : OmegaNode TreeN.zero → QStar) (x y z : OmegaNode TreeN.zero) :
    (U x + -U y) + (U y + -U z) + (U z + -U x) = 𝟘 := by
  rw [CRing.sub_add_sub (U x) (U y) (U z), CRing.sub_add_sub (U x) (U z) (U x)]
  exact add_neg_cancel _

end Rootless
end LocalStar
