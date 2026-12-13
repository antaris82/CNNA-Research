import Rootless_Global.G193TerminalImpulseCompleteness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Each unit-current Green column is anchored at potential zero.
    The anchor is a choice of quotient representative, not a grounded
    primitive vertex. -/
theorem omegaGreenUnitColumn_anchor_zero
    (anchor target : OmegaNode TreeN.zero) (hne : anchor ≠ target) :
    omegaGreenUnitColumn anchor target anchor = 𝟘 := by
  have htrace := (omegaComputedPair_isFreeResponse anchor target
    (omegaTerminalImpulse target)).1 anchor (Or.inl rfl)
  have hzero : omegaComputedPairPotential anchor target
      (omegaTerminalImpulse target) anchor = 𝟘 := by
    rw [omegaTerminalImpulse_other target anchor hne] at htrace
    exact htrace
  change natCast (omegaComputedDistance anchor target) *
    omegaComputedPairPotential anchor target
      (omegaTerminalImpulse target) anchor = 𝟘
  rw [hzero, mul_zero]

/-- A finite superposition of Green columns is also zero at its anchor.
    Repeated target entries are permitted; only target ≠ anchor matters. -/
theorem omegaGreenFiniteSuperposition_anchor_zero
    (anchor : OmegaNode TreeN.zero)
    (charges : List (OmegaNode TreeN.zero × QStar))
    (hvalid : ∀ target current, InL (target, current) charges → target ≠ anchor) :
    omegaGreenFiniteSuperposition anchor charges anchor = 𝟘 := by
  revert hvalid
  induction charges with
  | nil =>
      intro hvalid
      rfl
  | cons pair rest ih =>
      intro hvalid
      cases pair with
      | mk target current =>
          have ht : target ≠ anchor := hvalid target current (Or.inl rfl)
          have hr : ∀ t c, InL (t, c) rest → t ≠ anchor := by
            intro t c h
            exact hvalid t c (Or.inr h)
          change omegaGreenFiniteSuperposition anchor rest anchor +
            current * omegaGreenUnitColumn anchor target anchor = 𝟘
          rw [ih hr, omegaGreenUnitColumn_anchor_zero anchor target
            (Ne.symm ht), mul_zero, add_zero]

/-- A direct, anchored right-inverse criterion. Its hypotheses are
    concrete NONANCHOR current values, not a new assumed inverse matrix.
    G191 supplies the current of the Green superposition, and G193
    proves that such tests determine the anchored boundary trace. -/
theorem omegaGreenFiniteSuperposition_right_inverse_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs)
    (g : OmegaNode TreeN.zero → QStar) (hg : g anchor = 𝟘)
    (charges : List (OmegaNode TreeN.zero × QStar))
    (hvalid : ∀ target current, InL (target, current) charges →
      target ≠ anchor ∧ InL target vs)
    (hcharge : ∀ x, InL x vs → x ≠ anchor →
      omegaGreenChargeEvaluation x charges =
        omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse x)) :
    ∀ x, InL x vs →
      omegaGreenFiniteSuperposition anchor charges x = g x := by
  have hgreen : omegaGreenFiniteSuperposition anchor charges anchor = 𝟘 :=
    omegaGreenFiniteSuperposition_anchor_zero anchor charges
      (fun t c h => (hvalid t c h).1)
  apply omegaCurrentValue_nonanchor_equal_anchored anchor vs ha hn
    (omegaGreenFiniteSuperposition anchor charges) g hgreen hg
  intro x hx hne
  rw [omegaGreenFiniteSuperposition_nonanchor_current anchor vs ha
    charges hvalid x hne]
  exact hcharge x hx hne

/-- The same right-inverse criterion expressed as an equality of actual
    quotient classes, independent of the chosen representatives off vs. -/
theorem omegaGreenFiniteSuperposition_right_inverse_quotient
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs)
    (g : OmegaNode TreeN.zero → QStar) (hg : g anchor = 𝟘)
    (charges : List (OmegaNode TreeN.zero × QStar))
    (hvalid : ∀ target current, InL (target, current) charges →
      target ≠ anchor ∧ InL target vs)
    (hcharge : ∀ x, InL x vs → x ≠ anchor →
      omegaGreenChargeEvaluation x charges =
        omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse x)) :
    omegaRelativeBoundaryClass vs (omegaGreenFiniteSuperposition anchor charges) =
      omegaRelativeBoundaryClass vs g := by
  apply omegaRelativeBoundary_gauge_sound
  refine ⟨𝟘, ?_⟩
  intro x hx
  have heq := omegaGreenFiniteSuperposition_right_inverse_trace anchor
    vs ha hn g hg charges hvalid hcharge x hx
  rw [heq, add_zero]

end Rootless
end LocalStar
