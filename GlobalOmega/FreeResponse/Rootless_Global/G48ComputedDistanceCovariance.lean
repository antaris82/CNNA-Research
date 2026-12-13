import Rootless_Global.G47FiniteTerminalPairwiseBounds
import Rootless_Global.G34ConfluentTranslationCovariance
import Rootless_Global.G42ConfluentResponseCanonicity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Computed graph distance is symmetric, even though the numerical
    search budgets used from the two endpoints may be different. -/
theorem omegaComputedDistance_symmetric
    (u v : OmegaNode TreeN.zero) :
    omegaComputedDistance v u = omegaComputedDistance u v := by
  have h := omegaComputedDistance_certificateIndependent v u
    (omegaConfluentPath_reverse u v (omegaComputedConfluentPath u v))
  have hs := omegaConfluentDistance_symmetric u v
    (omegaComputedConfluentPath u v)
  exact h.trans hs

/-- A nontrivial primitive geodesic has positive rational length. -/
theorem omegaComputedDistance_cast_positive
    (u v : OmegaNode TreeN.zero) (h : u ≠ v) :
    (𝟘 : QStar) < natCast (omegaComputedDistance u v) := by
  exact omegaConfluentDistance_cast_pos u v
    (omegaComputedConfluentPath u v) h

/-- Spine-coordinate translation preserves the computed primitive distance.
    This does not assert full invariance under arbitrary graph automorphisms. -/
theorem omegaComputedDistance_translate
    (t : TreeZ) (u v : OmegaNode TreeN.zero) :
    omegaComputedDistance (omegaTranslate TreeN.zero t u)
      (omegaTranslate TreeN.zero t v) =
      omegaComputedDistance u v := by
  calc
    omegaComputedDistance (omegaTranslate TreeN.zero t u)
        (omegaTranslate TreeN.zero t v) =
        omegaConfluentDistance
          (omegaTranslateConfluentPath t (omegaComputedConfluentPath u v)) :=
      omegaComputedDistance_certificateIndependent _ _ _
    _ = omegaConfluentDistance (omegaComputedConfluentPath u v) :=
      omegaConfluentDistance_translate t _
    _ = omegaComputedDistance u v := rfl

end Rootless
end LocalStar
