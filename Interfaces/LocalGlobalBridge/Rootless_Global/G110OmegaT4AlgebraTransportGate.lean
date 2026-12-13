import Rootless_Global.G107AbstractResponseDualAlgebra
import LocalStar.ComplexObstruction

/-! Explicit carrier-transfer contract: an actual Omega terminal quotient
and a linear isomorphism to T4 are NOT constructed here.  The result says
exactly which proposed transport would conflict with no_complex_T4. -/

namespace LocalStar
namespace Rootless

structure OmegaT4CarrierEquivalence (V : Type) where
  toLocal : V → CV four
  fromLocal : CV four → V
  from_to : ∀ v, fromLocal (toLocal v) = v
  to_from : ∀ x, toLocal (fromLocal x) = x

/-- Conditional obstruction: no linear Ω-carrier operator transported to
    all of T4 can square to negative identity.  It does not forbid a complex
    structure on the doubled potential-current carrier. -/
theorem omegaT4Transport_no_complex
    {V : Type} (e : OmegaT4CarrierEquivalence V)
    (J : V → V)
    (hlin : IsLinS (fun x => e.toLocal (J (e.fromLocal x))))
    (hsq : ∀ v : V, ∀ i : Child four,
      e.toLocal (J (J v)) i = -(e.toLocal v i)) : False := by
  apply no_complex_T4 (fun x => e.toLocal (J (e.fromLocal x))) hlin
  intro x _ i
  change e.toLocal (J (e.fromLocal
      (e.toLocal (J (e.fromLocal x))))) i = -x i
  rw [e.from_to]
  have h := hsq (e.fromLocal x) i
  rw [e.to_from] at h
  exact h

end Rootless
end LocalStar
