import Rootless_Global.G264SectorShellAccounting
import Rootless_Global.G260NoteLayerResistanceBridge

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaLayerResistance_succ_add_power (beta : QStar) (n : TreeN) :
    omegaRationalLayerResistance beta (TreeN.succ n) =
      omegaRationalLayerResistance beta n +
        omegaRationalLayerPower beta (TreeN.succ n) := by
  induction n with
  | nil =>
      change omegaRationalLayerResistance beta (TreeN.succ TreeN.zero) =
        omegaRationalLayerResistance beta TreeN.zero +
          omegaRationalLayerPower beta (TreeN.succ TreeN.zero)
      rw [omegaLayerResistance_one, omegaLayerResistance_zero,
        omegaLayerPower_succ, omegaLayerPower_zero, mul_one, zero_add]
  | cons c n ih =>
      cases c
      change omegaRationalLayerResistance beta (TreeN.succ (TreeN.succ n)) =
        omegaRationalLayerResistance beta (TreeN.succ n) +
          omegaRationalLayerPower beta (TreeN.succ (TreeN.succ n))
      calc
        omegaRationalLayerResistance beta (TreeN.succ (TreeN.succ n)) =
            beta * (𝟙 + omegaRationalLayerResistance beta (TreeN.succ n)) := rfl
        _ = beta * ((𝟙 + omegaRationalLayerResistance beta n) +
              omegaRationalLayerPower beta (TreeN.succ n)) := by rw [ih, ← add_assoc]
        _ = beta * (𝟙 + omegaRationalLayerResistance beta n) +
              beta * omegaRationalLayerPower beta (TreeN.succ n) := by rw [left_distrib]
        _ = omegaRationalLayerResistance beta (TreeN.succ n) +
              omegaRationalLayerPower beta (TreeN.succ (TreeN.succ n)) := rfl

def omegaMatchedSidePartialShellEnergy (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) : TreeN → QStar
  | [] => 𝟘
  | _ :: n => omegaMatchedSideShellEnergy b z label hl amplitude n +
      omegaMatchedSidePartialShellEnergy b z label hl amplitude n

theorem omegaMatchedSidePartialShellEnergy_resistance
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (n : TreeN) :
    omegaMatchedSidePartialShellEnergy b z label hl amplitude n =
      (omegaNoteArity b * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero) *
        omegaRationalLayerResistance (inv (omegaNoteArity b)) n := by
  induction n with
  | nil =>
      change (𝟘 : QStar) = _ * omegaRationalLayerResistance (inv (omegaNoteArity b)) TreeN.zero
      rw [omegaLayerResistance_zero, mul_zero]
  | cons c n ih =>
      cases c
      change omegaMatchedSideShellEnergy b z label hl amplitude n +
        omegaMatchedSidePartialShellEnergy b z label hl amplitude n =
        (omegaNoteArity b * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero) *
          omegaRationalLayerResistance (inv (omegaNoteArity b)) (TreeN.succ n)
      rw [ih, omegaMatchedSideShellEnergy_decay, omegaLayerResistance_succ_add_power,
        omegaLayerPower_succ, ← omegaNoteDecay_eq_layerPower, left_distrib]
      have hc : omegaNoteArity b * inv (omegaNoteArity b) = 𝟙 :=
        LocalStar.mul_inv_self (omegaNoteArity_ne_zero b)
      have he : (omegaNoteArity b * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero) *
          (inv (omegaNoteArity b) * omegaNoteDecay b n) =
          omegaNoteDecay b n * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero := by
        rw [mul_mul_mul_comm, hc, one_mul, mul_comm]
      rw [he, add_comm]


def omegaMatchedSideShellTotal (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) : QStar :=
  (omegaNoteArity b * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero) *
    omegaLayerDerivedFixedPoint (inv (omegaNoteArity b))

theorem omegaMatchedSideShellTotal_exact_residual
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (n : TreeN)
    (hden : (𝟙 + -inv (omegaNoteArity b)) ≠ 𝟘) :
    omegaMatchedSideShellTotal b z label hl amplitude +
      -omegaMatchedSidePartialShellEnergy b z label hl amplitude n =
      (omegaNoteArity b * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero) *
        (omegaNoteDecay b n * omegaLayerDerivedFixedPoint (inv (omegaNoteArity b))) := by
  unfold omegaMatchedSideShellTotal
  rw [omegaMatchedSidePartialShellEnergy_resistance, ← CRing.mul_sub,
    omegaNoteLayerResistance_exact_residual b n hden]

theorem omegaMatchedSideShellTotal_branching_residual
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude +
      -omegaMatchedSidePartialShellEnergy (TreeN.succ b) z label hl amplitude n =
      (omegaNoteArity (TreeN.succ b) * omegaMatchedSideShellEnergy
        (TreeN.succ b) z label hl amplitude TreeN.zero) *
        (omegaNoteDecay (TreeN.succ b) n *
          omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b)))) :=
  omegaMatchedSideShellTotal_exact_residual (TreeN.succ b) z label hl amplitude n
    (omegaNoteArity_branching_den_ne_zero b)

end Rootless
end LocalStar
