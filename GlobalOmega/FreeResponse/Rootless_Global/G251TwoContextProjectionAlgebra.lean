import Rootless_Global.G14RationalMidpoint

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

/-! G251. Finite two-edge coordinate model for the algebra of two observation
projections. The scalar carrier is the existing constructive QStar. These
coordinate maps have the values expected from the two-edge Green profiles
(1,0) and (1,1), but their equality with the actual global Omega response
reconstruction maps is a separate, still open theorem. In particular there is
no endogenous transition or physical time in this module. -/

/-- Projection to the first primitive edge coordinate. -/
def omegaTwoContextFirst (x : QStar × QStar) : QStar × QStar :=
  (x.1, 𝟘)

/-- Projection to the diagonal direction, with the actual rational half. -/
def omegaTwoContextDiagonal (x : QStar × QStar) : QStar × QStar :=
  let m : QStar := inv (𝟙 + 𝟙) * (x.1 + x.2)
  (m, m)

/-- The first context is idempotent. -/
theorem omegaTwoContextFirst_idempotent (x : QStar × QStar) :
    omegaTwoContextFirst (omegaTwoContextFirst x) = omegaTwoContextFirst x := by
  cases x
  rfl

/-- The diagonal context is idempotent, by derived arithmetic of QStar. -/
theorem omegaTwoContextDiagonal_idempotent (x : QStar × QStar) :
    omegaTwoContextDiagonal (omegaTwoContextDiagonal x) =
      omegaTwoContextDiagonal x := by
  cases x with
  | mk u v =>
    let z : QStar := inv (𝟙 + 𝟙) * (u + v)
    have hz : inv (𝟙 + 𝟙) * (z + z) = z := by
      rw [← LocalStar.two_mul' z]
      exact LocalStar.inv_mul_mul_self (LocalStar.two_ne_zero' (K := QStar))
    change (inv (𝟙 + 𝟙) * (z + z), inv (𝟙 + 𝟙) * (z + z)) = (z, z)
    rw [hz]

/-- Oriented difference of the two orders of observation and reconstruction. -/
def omegaTwoContextCommutator (x : QStar × QStar) : QStar × QStar :=
  let a := omegaTwoContextFirst (omegaTwoContextDiagonal x)
  let b := omegaTwoContextDiagonal (omegaTwoContextFirst x)
  (a.1 + -b.1, a.2 + -b.2)

/-- Exact commutator coordinates, no imported complex numbers. -/
theorem omegaTwoContextCommutator_formula (x : QStar × QStar) :
    omegaTwoContextCommutator x =
      (inv (𝟙 + 𝟙) * x.2, -(inv (𝟙 + 𝟙) * x.1)) := by
  cases x with
  | mk u v =>
    apply Prod.ext
    · change inv (𝟙 + 𝟙) * (u + v) +
        -(inv (𝟙 + 𝟙) * (u + 𝟘)) = inv (𝟙 + 𝟙) * v
      rw [add_zero, left_distrib,
        add_comm (inv (𝟙 + 𝟙) * u) (inv (𝟙 + 𝟙) * v),
        add_assoc, add_neg_cancel, add_zero]
    · change (𝟘 : QStar) + -(inv (𝟙 + 𝟙) * (u + 𝟘)) =
        -(inv (𝟙 + 𝟙) * u)
      rw [add_zero, zero_add]

/-- The rescaled commutator; the normalization is fixed by the two unit edges. -/
def omegaTwoContextComplexCandidate (x : QStar × QStar) : QStar × QStar :=
  let c := omegaTwoContextCommutator x
  ((𝟙 + 𝟙) * c.1, (𝟙 + 𝟙) * c.2)

/-- The rescaled commutator is the rational quarter-turn on this plane. -/
theorem omegaTwoContextComplexCandidate_formula (x : QStar × QStar) :
    omegaTwoContextComplexCandidate x = (x.2, -x.1) := by
  change ((𝟙 + 𝟙) * (omegaTwoContextCommutator x).1,
    (𝟙 + 𝟙) * (omegaTwoContextCommutator x).2) = (x.2, -x.1)
  rw [omegaTwoContextCommutator_formula x]
  apply Prod.ext
  · change (𝟙 + 𝟙) * (inv (𝟙 + 𝟙) * x.2) = x.2
    rw [← mul_assoc,
      LocalStar.mul_inv_self (LocalStar.two_ne_zero' (K := QStar)), one_mul]
  · change (𝟙 + 𝟙) * (-(inv (𝟙 + 𝟙) * x.1)) = -x.1
    rw [mul_neg, ← mul_assoc,
      LocalStar.mul_inv_self (LocalStar.two_ne_zero' (K := QStar)), one_mul]

/-- Its square is minus the identity, only on the chosen two-edge plane. -/
theorem omegaTwoContextComplexCandidate_square (x : QStar × QStar) :
    omegaTwoContextComplexCandidate (omegaTwoContextComplexCandidate x) =
      (-x.1, -x.2) := by
  rw [omegaTwoContextComplexCandidate_formula,
    omegaTwoContextComplexCandidate_formula]

/-- The two contexts genuinely fail to commute, witnessed by the second
coordinate basis vector. No classical decidability is invoked. -/
theorem omegaTwoContext_order_sensitive :
    omegaTwoContextFirst (omegaTwoContextDiagonal (𝟘, 𝟙)) ≠
      omegaTwoContextDiagonal (omegaTwoContextFirst (𝟘, 𝟙)) := by
  intro h
  have hf := congrArg (fun p : QStar × QStar => p.1) h
  change inv (𝟙 + 𝟙) * (𝟘 + 𝟙) =
    inv (𝟙 + 𝟙) * (𝟘 + 𝟘) at hf
  rw [zero_add, mul_one, add_zero, mul_zero] at hf
  exact TOField.inv_ne_zero (LocalStar.two_ne_zero' (K := QStar)) hf

end Rootless
end LocalStar
