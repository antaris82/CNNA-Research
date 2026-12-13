import Rootless_Global.G253SelectedArityHarmonicRoot

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-! The local algebra of equal b-fold note subdivision.  These equations
    characterize a potential's harmonic mean at an *interior* node of a
    selected equal-branching tree.  No infinite extension or root source
    theorem is claimed here. -/

/-- A selected nonzero arity expressed in the intrinsic rational carrier. -/
def omegaNoteArity (n : TreeN) : QStar :=
  natCast (TreeN.succ n)

/-- The equal part of an `omegaNoteArity n`-fold subdivision. -/
def omegaNoteChildValue (n : TreeN) (u : QStar) : QStar :=
  inv (omegaNoteArity n) * u

theorem omegaNoteArity_ne_zero (n : TreeN) :
    omegaNoteArity n ≠ 𝟘 :=
  TField.natCast_succ_ne_zero (K := QStar) n

/-- At a node, the sum of the equal child-values equals the value itself. -/
theorem omegaNoteSubdivide_conserves (n : TreeN) (u : QStar) :
    omegaNoteArity n * omegaNoteChildValue n u = u := by
  change omegaNoteArity n * (inv (omegaNoteArity n) * u) = u
  rw [← mul_assoc, LocalStar.mul_inv_self (omegaNoteArity_ne_zero n), one_mul]

/-- With parent value `b*u`, the chosen `b` equal child values `u/b`
    obey the unit-edge Kirchhoff mean rule at an interior node. -/
theorem omegaNoteInterior_harmonic (n : TreeN) (u : QStar) :
    (omegaNoteArity n + 𝟙) * u =
      omegaNoteArity n * u +
        omegaNoteArity n * omegaNoteChildValue n u := by
  rw [omegaNoteSubdivide_conserves n u, right_distrib, one_mul]

end Rootless
end LocalStar
