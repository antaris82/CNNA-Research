import Rootless_Global.G186RefinedTerminalCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaGreenUnitColumn
    (anchor target : OmegaNode TreeN.zero) : OmegaNode TreeN.zero → QStar :=
  fun x => natCast (omegaComputedDistance anchor target) *
    omegaComputedPairPotential anchor target (omegaTerminalImpulse target) x

theorem omegaGreenUnitColumn_current_target
    (anchor target : OmegaNode TreeN.zero) (hne : anchor ≠ target)
    (vs : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [anchor, target] → InL x vs) :
    omegaIndependentBoundaryCurrentValue anchor vs (hsub anchor (Or.inl rfl))
      (omegaGreenUnitColumn anchor target) (omegaTerminalImpulse target) = 𝟙 := by
  exact omegaComputedPair_refined_unit_endpoint_current anchor target hne vs hsub

theorem omegaGreenUnitColumn_current_anchor
    (anchor target : OmegaNode TreeN.zero) (hne : anchor ≠ target)
    (vs : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [anchor, target] → InL x vs) :
    omegaIndependentBoundaryCurrentValue anchor vs (hsub anchor (Or.inl rfl))
      (omegaGreenUnitColumn anchor target) (omegaTerminalImpulse anchor) = -𝟙 := by
  exact omegaComputedPair_refined_unit_anchor_current anchor target hne vs hsub

theorem omegaGreenUnitColumn_current_other
    (anchor target : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [anchor, target] → InL x vs)
    (x : OmegaNode TreeN.zero) (hx : ¬ InL x [anchor, target]) :
    omegaIndependentBoundaryCurrentValue anchor vs (hsub anchor (Or.inl rfl))
      (omegaGreenUnitColumn anchor target) (omegaTerminalImpulse x) = 𝟘 := by
  exact omegaComputedPair_refined_unit_new_terminal_zero anchor target vs hsub x hx

theorem omegaCurrentValue_linear_source
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h k : OmegaNode TreeN.zero → QStar) (a : QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha
      (fun x => g x + a * h x) k =
    omegaIndependentBoundaryCurrentValue anchor vs ha g k +
      a * omegaIndependentBoundaryCurrentValue anchor vs ha h k := by
  rw [omegaCurrentValue_symmetric anchor vs ha (fun x => g x + a * h x) k]
  rw [omegaCurrentValue_symmetric anchor vs ha g k]
  rw [omegaCurrentValue_symmetric anchor vs ha h k]
  exact omegaCurrentValue_linear_test anchor vs ha k g h a

theorem omegaCurrentValue_zero_source
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (test : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha (fun _ => 𝟘) test = 𝟘 := by
  rw [omegaCurrentValue_symmetric anchor vs ha (fun _ => 𝟘) test]
  exact omegaCurrentValue_constant_test_zero anchor vs ha test
    (fun _ => 𝟘) 𝟘 (fun _ _ => rfl)

def omegaGreenFiniteSuperposition (anchor : OmegaNode TreeN.zero) :
    List (OmegaNode TreeN.zero × QStar) → OmegaNode TreeN.zero → QStar
  | [] => fun _ => 𝟘
  | (target, current) :: rest =>
      fun x => omegaGreenFiniteSuperposition anchor rest x +
        current * omegaGreenUnitColumn anchor target x

def omegaGreenFormalCurrent
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (test : OmegaNode TreeN.zero → QStar) :
    List (OmegaNode TreeN.zero × QStar) → QStar
  | [] => 𝟘
  | (target, current) :: rest =>
      omegaGreenFormalCurrent anchor vs ha test rest +
        current * omegaIndependentBoundaryCurrentValue anchor vs ha
          (omegaGreenUnitColumn anchor target) test

theorem omegaGreenFiniteSuperposition_current
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (test : OmegaNode TreeN.zero → QStar)
    (charges : List (OmegaNode TreeN.zero × QStar)) :
    omegaIndependentBoundaryCurrentValue anchor vs ha
      (omegaGreenFiniteSuperposition anchor charges) test =
      omegaGreenFormalCurrent anchor vs ha test charges := by
  induction charges with
  | nil =>
      change omegaIndependentBoundaryCurrentValue anchor vs ha
        (fun _ => 𝟘) test = 𝟘
      exact omegaCurrentValue_zero_source anchor vs ha test
  | cons pair rest ih =>
      cases pair with
      | mk target current =>
          change omegaIndependentBoundaryCurrentValue anchor vs ha
              (fun x => omegaGreenFiniteSuperposition anchor rest x +
                current * omegaGreenUnitColumn anchor target x) test =
            omegaGreenFormalCurrent anchor vs ha test rest +
              current * omegaIndependentBoundaryCurrentValue anchor vs ha
                (omegaGreenUnitColumn anchor target) test
          rw [omegaCurrentValue_linear_source, ih]

theorem omegaGreenUnitColumn_current_nonanchor
    (anchor target : OmegaNode TreeN.zero) (hne : anchor ≠ target)
    (vs : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [anchor, target] → InL x vs)
    (x : OmegaNode TreeN.zero) (hx : x ≠ anchor) :
    omegaIndependentBoundaryCurrentValue anchor vs (hsub anchor (Or.inl rfl))
      (omegaGreenUnitColumn anchor target) (omegaTerminalImpulse x) =
      omegaTerminalImpulse target x := by
  by_cases hxt : x = target
  · subst x
    rw [omegaTerminalImpulse_self]
    exact omegaGreenUnitColumn_current_target anchor target hne vs hsub
  · have houtside : ¬ InL x [anchor, target] := by
      intro hm
      cases hm with
      | inl h => exact hx h
      | inr h =>
          cases h with
          | inl h => exact hxt h
          | inr h => exact h.elim
    calc
      omegaIndependentBoundaryCurrentValue anchor vs (hsub anchor (Or.inl rfl))
          (omegaGreenUnitColumn anchor target) (omegaTerminalImpulse x) = 𝟘 :=
        omegaGreenUnitColumn_current_other anchor target vs hsub x houtside
      _ = omegaTerminalImpulse target x :=
        (omegaTerminalImpulse_other target x hxt).symm

def omegaGreenChargeEvaluation (x : OmegaNode TreeN.zero) :
    List (OmegaNode TreeN.zero × QStar) → QStar
  | [] => 𝟘
  | (target, current) :: rest =>
      omegaGreenChargeEvaluation x rest + current * omegaTerminalImpulse target x

def omegaGreenAnchorEvaluation :
    List (OmegaNode TreeN.zero × QStar) → QStar
  | [] => 𝟘
  | (_, current) :: rest => omegaGreenAnchorEvaluation rest + current * (-𝟙)

theorem omegaGreenFormalCurrent_nonanchor
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (charges : List (OmegaNode TreeN.zero × QStar))
    (hvalid : ∀ target current, InL (target, current) charges →
      target ≠ anchor ∧ InL target vs)
    (x : OmegaNode TreeN.zero) (hx : x ≠ anchor) :
    omegaGreenFormalCurrent anchor vs ha (omegaTerminalImpulse x) charges =
      omegaGreenChargeEvaluation x charges := by
  revert hvalid
  induction charges with
  | nil =>
      intro hvalid
      rfl
  | cons pair rest ih =>
      intro hvalid
      cases pair with
      | mk target current =>
          have hv := hvalid target current (Or.inl rfl)
          have hrest : ∀ t c, InL (t, c) rest → t ≠ anchor ∧ InL t vs := by
            intro t c ht
            exact hvalid t c (Or.inr ht)
          have hsub : ∀ z, InL z [anchor, target] → InL z vs := by
            intro z hz
            cases hz with
            | inl h =>
                rw [h]
                exact ha
            | inr h =>
                cases h with
                | inl e =>
                    rw [e]
                    exact hv.2
                | inr e => exact e.elim
          change omegaGreenFormalCurrent anchor vs ha (omegaTerminalImpulse x) rest +
              current * omegaIndependentBoundaryCurrentValue anchor vs ha
                (omegaGreenUnitColumn anchor target) (omegaTerminalImpulse x) =
            omegaGreenChargeEvaluation x rest +
              current * omegaTerminalImpulse target x
          rw [omegaGreenUnitColumn_current_nonanchor anchor target
            (Ne.symm hv.1) vs hsub x hx, ih hrest]

theorem omegaGreenFiniteSuperposition_nonanchor_current
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (charges : List (OmegaNode TreeN.zero × QStar))
    (hvalid : ∀ target current, InL (target, current) charges →
      target ≠ anchor ∧ InL target vs)
    (x : OmegaNode TreeN.zero) (hx : x ≠ anchor) :
    omegaIndependentBoundaryCurrentValue anchor vs ha
      (omegaGreenFiniteSuperposition anchor charges) (omegaTerminalImpulse x) =
      omegaGreenChargeEvaluation x charges := by
  rw [omegaGreenFiniteSuperposition_current]
  exact omegaGreenFormalCurrent_nonanchor anchor vs ha charges hvalid x hx

theorem omegaGreenFormalCurrent_anchor
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (charges : List (OmegaNode TreeN.zero × QStar))
    (hvalid : ∀ target current, InL (target, current) charges →
      target ≠ anchor ∧ InL target vs) :
    omegaGreenFormalCurrent anchor vs ha (omegaTerminalImpulse anchor) charges =
      omegaGreenAnchorEvaluation charges := by
  revert hvalid
  induction charges with
  | nil =>
      intro hvalid
      rfl
  | cons pair rest ih =>
      intro hvalid
      cases pair with
      | mk target current =>
          have hv := hvalid target current (Or.inl rfl)
          have hrest : ∀ t c, InL (t, c) rest → t ≠ anchor ∧ InL t vs := by
            intro t c ht
            exact hvalid t c (Or.inr ht)
          have hsub : ∀ z, InL z [anchor, target] → InL z vs := by
            intro z hz
            cases hz with
            | inl h =>
                rw [h]
                exact ha
            | inr h =>
                cases h with
                | inl e =>
                    rw [e]
                    exact hv.2
                | inr e => exact e.elim
          change omegaGreenFormalCurrent anchor vs ha
              (omegaTerminalImpulse anchor) rest +
              current * omegaIndependentBoundaryCurrentValue anchor vs ha
                (omegaGreenUnitColumn anchor target) (omegaTerminalImpulse anchor) =
            omegaGreenAnchorEvaluation rest + current * (-𝟙)
          rw [omegaGreenUnitColumn_current_anchor anchor target
            (Ne.symm hv.1) vs hsub, ih hrest]

theorem omegaGreenFiniteSuperposition_anchor_current
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (charges : List (OmegaNode TreeN.zero × QStar))
    (hvalid : ∀ target current, InL (target, current) charges →
      target ≠ anchor ∧ InL target vs) :
    omegaIndependentBoundaryCurrentValue anchor vs ha
      (omegaGreenFiniteSuperposition anchor charges)
      (omegaTerminalImpulse anchor) = omegaGreenAnchorEvaluation charges := by
  rw [omegaGreenFiniteSuperposition_current]
  exact omegaGreenFormalCurrent_anchor anchor vs ha charges hvalid

end Rootless
end LocalStar
