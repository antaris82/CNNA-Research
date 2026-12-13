import Rootless_Global.G194AnchoredGreenDualReconstruction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Explicit enumeration of all NONANCHOR currents. No choice is made,
    and no inverse matrix or Gaussian elimination is assumed. -/
def omegaGreenChargesBy
    (anchor : OmegaNode TreeN.zero)
    (current : OmegaNode TreeN.zero → QStar) :
    List (OmegaNode TreeN.zero) → List (OmegaNode TreeN.zero × QStar)
  | [] => []
  | v :: rest =>
      if v = anchor then omegaGreenChargesBy anchor current rest
      else (v, current v) :: omegaGreenChargesBy anchor current rest

/-- Every enumerated charge lies in its input list and off the anchor. -/
theorem omegaGreenChargesBy_valid
    (anchor : OmegaNode TreeN.zero)
    (current : OmegaNode TreeN.zero → QStar)
    (ts : List (OmegaNode TreeN.zero)) :
    ∀ v c, InL (v, c) (omegaGreenChargesBy anchor current ts) →
      v ≠ anchor ∧ InL v ts := by
  induction ts with
  | nil =>
      intro v c h
      exact h.elim
  | cons t rest ih =>
      intro v c hmem
      by_cases ht : t = anchor
      · rw [omegaGreenChargesBy, ite_eq_left ht] at hmem
        have hv := ih v c hmem
        exact ⟨hv.1, Or.inr hv.2⟩
      · rw [omegaGreenChargesBy, ite_eq_right ht] at hmem
        cases hmem with
        | inl he =>
            have hv : v = t := congrArg Prod.fst he
            subst v
            exact ⟨ht, Or.inl rfl⟩
        | inr hr =>
            have hv := ih v c hr
            exact ⟨hv.1, Or.inr hv.2⟩

/-- No spurious charge is produced at a vertex absent from the list. -/
theorem omegaGreenChargesBy_eval_outside
    (anchor : OmegaNode TreeN.zero)
    (current : OmegaNode TreeN.zero → QStar)
    (ts : List (OmegaNode TreeN.zero))
    (x : OmegaNode TreeN.zero) (hx : ¬ InL x ts) :
    omegaGreenChargeEvaluation x (omegaGreenChargesBy anchor current ts) = 𝟘 := by
  revert hx
  induction ts with
  | nil =>
      intro hx
      rfl
  | cons t rest ih =>
      intro hx
      by_cases ht : t = anchor
      · rw [omegaGreenChargesBy, ite_eq_left ht]
        exact ih (fun h => hx (Or.inr h))
      · rw [omegaGreenChargesBy, ite_eq_right ht]
        change omegaGreenChargeEvaluation x (omegaGreenChargesBy anchor current rest) +
          current t * omegaTerminalImpulse t x = 𝟘
        rw [ih (fun h => hx (Or.inr h)),
          omegaTerminalImpulse_other t x (fun e => hx (Or.inl e)),
          mul_zero, add_zero]

/-- On a duplicate-free list, the charge at a nonanchor terminal is
    exactly its prescribed value. The induction excludes repeated
    contributions from subsequent occurrences of the same vertex. -/
theorem omegaGreenChargesBy_eval_nonanchor
    (anchor : OmegaNode TreeN.zero)
    (current : OmegaNode TreeN.zero → QStar)
    (ts : List (OmegaNode TreeN.zero)) (hn : NodupL ts)
    (x : OmegaNode TreeN.zero) (hx : InL x ts) (hxa : x ≠ anchor) :
    omegaGreenChargeEvaluation x (omegaGreenChargesBy anchor current ts) =
      current x := by
  revert hn hx hxa
  induction ts with
  | nil =>
      intro hn hx hxa
      exact hx.elim
  | cons t rest ih =>
      intro hn hx hxa
      by_cases ht : t = anchor
      · rw [omegaGreenChargesBy, ite_eq_left ht]
        have hxrest : InL x rest := by
          cases hx with
          | inl he =>
              exact (hxa (he.trans ht)).elim
          | inr hr => exact hr
        exact ih hn.2 hxrest hxa
      · rw [omegaGreenChargesBy, ite_eq_right ht]
        change omegaGreenChargeEvaluation x (omegaGreenChargesBy anchor current rest) +
          current t * omegaTerminalImpulse t x = current x
        cases hx with
        | inl he =>
            subst x
            rw [omegaGreenChargesBy_eval_outside anchor current rest t hn.1,
              omegaTerminalImpulse_self, mul_one, zero_add]
        | inr hxrest =>
            have hxt : x ≠ t := by
              intro he
              subst x
              exact hn.1 hxrest
            rw [ih hn.2 hxrest hxa,
              omegaTerminalImpulse_other t x hxt, mul_zero, add_zero]

/-- The Green reconstruction of an anchored boundary source, built
    entirely from the computed DtN currents and unit-current columns. -/
def omegaGreenFromDtNCurrents
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaGreenFiniteSuperposition anchor
    (omegaGreenChargesBy anchor
      (fun v => omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v)) vs)

/-- The general reverse inverse G Λ = I on the finite anchored trace
    space. This theorem does NOT require a metric Green kernel formula.
    Duplicate-free inputs are required for the direct charge enumeration. -/
theorem omegaGreenFromDtNCurrents_right_inverse_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs)
    (g : OmegaNode TreeN.zero → QStar) (hg : g anchor = 𝟘) :
    ∀ x, InL x vs → omegaGreenFromDtNCurrents anchor vs ha g x = g x := by
  unfold omegaGreenFromDtNCurrents
  apply omegaGreenFiniteSuperposition_right_inverse_trace anchor vs ha hn g hg
  · intro t c h
    have hv := omegaGreenChargesBy_valid anchor
      (fun v => omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v)) vs t c h
    exact hv
  · intro x hx hxa
    exact omegaGreenChargesBy_eval_nonanchor anchor
      (fun v => omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v)) vs hn x hx hxa

/-- The actual inverse identity on the Gauge quotient, for each anchored
    representative; the result is independent of its values off vs. -/
theorem omegaGreenFromDtNCurrents_right_inverse_quotient
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs)
    (g : OmegaNode TreeN.zero → QStar) (hg : g anchor = 𝟘) :
    omegaRelativeBoundaryClass vs (omegaGreenFromDtNCurrents anchor vs ha g) =
      omegaRelativeBoundaryClass vs g := by
  apply omegaRelativeBoundary_gauge_sound
  refine ⟨𝟘, ?_⟩
  intro x hx
  rw [omegaGreenFromDtNCurrents_right_inverse_trace anchor vs ha hn g hg x hx,
    add_zero]

end Rootless
end LocalStar
