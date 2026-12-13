import Rootless_Global.G218LayerFixedPointDerived
import Rootless_Global.G255NoteSectorProfiles

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

theorem omegaNoteDecay_eq_layerPower (arity depth : TreeN) :
    omegaNoteDecay arity depth =
      omegaRationalLayerPower (inv (omegaNoteArity arity)) depth := by
  induction depth with
  | nil => rfl
  | cons c depth ih =>
    cases c
    change inv (omegaNoteArity arity) * omegaNoteDecay arity depth =
      inv (omegaNoteArity arity) *
        omegaRationalLayerPower (inv (omegaNoteArity arity)) depth
    rw [ih]

theorem omegaNoteLayerResistance_exact_residual
    (arity depth : TreeN)
    (hden : (𝟙 + -inv (omegaNoteArity arity)) ≠ 𝟘) :
    omegaLayerDerivedFixedPoint (inv (omegaNoteArity arity)) +
      -omegaRationalLayerResistance (inv (omegaNoteArity arity)) depth =
        omegaNoteDecay arity depth *
          omegaLayerDerivedFixedPoint (inv (omegaNoteArity arity)) := by
  rw [omegaNoteDecay_eq_layerPower]
  exact omegaLayerDerivedFixedPoint_exact_residual _ hden depth

theorem omegaNoteArity_branching_den_ne_zero (n : TreeN) :
    (𝟙 + -inv (omegaNoteArity (TreeN.succ n))) ≠ 𝟘 := by
  intro h
  have hi : inv (omegaNoteArity (TreeN.succ n)) = 𝟙 :=
    (CRing.eq_of_add_neg_eq_zero h).symm
  have hb : omegaNoteArity (TreeN.succ n) = 𝟙 := by
    calc
      omegaNoteArity (TreeN.succ n) =
          omegaNoteArity (TreeN.succ n) * inv (omegaNoteArity (TreeN.succ n)) := by
            rw [hi, mul_one]
      _ = 𝟙 := LocalStar.mul_inv_self (omegaNoteArity_ne_zero (TreeN.succ n))
  change (𝟙 : QStar) + natCast (TreeN.succ n) = 𝟙 at hb
  have hz : natCast (K := QStar) (TreeN.succ n) = 𝟘 := by
    apply CRing.add_left_cancel (a := (𝟙 : QStar))
    rw [hb, add_zero]
  exact (TField.natCast_succ_ne_zero (K := QStar) n) hz

theorem omegaNoteLayerResistance_branching_exact_residual
    (n depth : TreeN) :
    omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ n))) +
      -omegaRationalLayerResistance (inv (omegaNoteArity (TreeN.succ n))) depth =
        omegaNoteDecay (TreeN.succ n) depth *
          omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ n))) :=
  omegaNoteLayerResistance_exact_residual (TreeN.succ n) depth
    (omegaNoteArity_branching_den_ne_zero n)

end Rootless
end LocalStar
