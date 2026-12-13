import Rootless_Global.G106IndependentNestedResponse

/-! A conditional carrier theorem.  `SignedResponseIso` is NOT instantiated
by an Omega DtN map in this module; this avoids assuming an unproved global
isomorphism or importing the finite-chart bridge into GlobalOmega. -/

namespace LocalStar
namespace Rootless

/-- Inverse potential/current maps with compatible additive negatives.
    No basis, numerical dimension, orientation or physical interpretation
    is built into the structure. -/
structure SignedResponseIso (V D : Type) where
  negV : V → V
  negD : D → D
  negV_involutive : ∀ v, negV (negV v) = v
  toDual : V → D
  fromDual : D → V
  from_to : ∀ v, fromDual (toDual v) = v
  to_from : ∀ d, toDual (fromDual d) = d
  to_neg : ∀ v, toDual (negV v) = negD (toDual v)

namespace SignedResponseIso

variable {V D : Type} (R : SignedResponseIso V D)

def negPair (p : V × D) : V × D := (R.negV p.1, R.negD p.2)

def complex (p : V × D) : V × D :=
  (R.negV (R.fromDual p.2), R.toDual p.1)

def split (p : V × D) : V × D :=
  (R.fromDual p.2, R.toDual p.1)

/-- The potential/current double carries a complex square. -/
theorem complex_square (p : V × D) :
    R.complex (R.complex p) = R.negPair p := by
  cases p with
  | mk v a =>
      change (R.negV (R.fromDual (R.toDual v)),
        R.toDual (R.negV (R.fromDual a))) =
        (R.negV v, R.negD a)
      rw [R.from_to, R.to_neg, R.to_from]

/-- The companion involution is split-complex. -/
theorem split_square (p : V × D) :
    R.split (R.split p) = p := by
  cases p with
  | mk v a =>
      change (R.fromDual (R.toDual v), R.toDual (R.fromDual a)) = (v, a)
      rw [R.from_to, R.to_from]

theorem negD_involutive (a : D) : R.negD (R.negD a) = a := by
  have h1 := R.to_neg (R.fromDual a)
  have h2 := R.to_neg (R.negV (R.fromDual a))
  rw [R.negV_involutive, R.to_from] at h2
  rw [h1, R.to_from] at h2
  exact h2.symm

/-- The complex and split-complex operators anticommute. -/
theorem complex_split_anticommute (p : V × D) :
    R.complex (R.split p) = R.negPair (R.split (R.complex p)) := by
  cases p with
  | mk v a =>
      change (R.negV (R.fromDual (R.toDual v)), R.toDual (R.fromDual a)) =
        (R.negV (R.fromDual (R.toDual v)),
          R.negD (R.toDual (R.negV (R.fromDual a))))
      rw [R.from_to, R.to_from, R.to_neg, R.to_from,
        R.negD_involutive]

/-- The actual response graph is exactly the +1 eigenspace of `split`. -/
theorem split_fixed_iff_graph (v : V) (a : D) :
    R.split (v, a) = (v, a) ↔ a = R.toDual v := by
  constructor
  · intro h
    have hv : R.fromDual a = v := congrArg Prod.fst h
    have he := congrArg R.toDual hv
    rw [R.to_from] at he
    exact he
  · intro ha
    rw [ha]
    change (R.fromDual (R.toDual v), R.toDual v) = (v, R.toDual v)
    rw [R.from_to]

end SignedResponseIso
end Rootless
end LocalStar
