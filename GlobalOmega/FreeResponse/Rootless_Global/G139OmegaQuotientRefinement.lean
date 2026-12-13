import Rootless_Global.G135OmegaGaugeQuotientCarrier
import Rootless_Global.G117IndependentDualNaturality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Restriction between finite relative Ω-terminal carriers is well-defined:
changing the global potential by a constant on the larger terminal set
changes it by the same constant on the smaller terminal set. This is a
constructive Quot.lift, not a choice of a representative. -/
def omegaRelativeRestriction
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws) :
    OmegaRelativeBoundary ws → OmegaRelativeBoundary vs :=
  Quot.lift
    (fun g => omegaRelativeBoundaryClass vs g)
    (by
      intro g h hgh
      apply omegaRelativeBoundary_gauge_sound
      obtain ⟨a, ha⟩ := hgh
      exact ⟨a, fun v hv => ha v (hsub v hv)⟩)

/-- Relative restriction has the expected action on every represented
potential and does not use a chosen gauge fixing. -/
theorem omegaRelativeRestriction_class
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaRelativeRestriction vs ws hsub (omegaRelativeBoundaryClass ws g) =
      omegaRelativeBoundaryClass vs g := rfl

/-- Identity restriction on relative traces. -/
theorem omegaRelativeRestriction_id
    (vs : List (OmegaNode TreeN.zero))
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeRestriction vs vs (fun _ h => h) x = x := by
  induction x using Quot.ind
  rfl

/-- Terminal restriction is functorial over any three nested finite sets.
The quotient has been constructed before any nonconstructive DtN inverse. -/
theorem omegaRelativeRestriction_compose
    (vs ws ts : List (OmegaNode TreeN.zero))
    (hVW : ∀ v, InL v vs → InL v ws)
    (hWT : ∀ v, InL v ws → InL v ts)
    (x : OmegaRelativeBoundary ts) :
    omegaRelativeRestriction vs ws hVW
      (omegaRelativeRestriction ws ts hWT x) =
    omegaRelativeRestriction vs ts (fun v hv => hWT v (hVW v hv)) x := by
  induction x using Quot.ind
  rfl

end Rootless
end LocalStar
