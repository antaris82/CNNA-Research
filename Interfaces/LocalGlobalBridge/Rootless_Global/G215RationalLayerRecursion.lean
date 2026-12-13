import Rootless_Global.G205RelativeDualBoostObstruction

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

def omegaRationalLayerResistance (beta : QStar) : TreeN → QStar
  | [] => 𝟘
  | _ :: n => beta * (𝟙 + omegaRationalLayerResistance beta n)

def omegaRationalLayerPower (beta : QStar) : TreeN → QStar
  | [] => 𝟙
  | _ :: n => beta * omegaRationalLayerPower beta n

theorem omegaLayerResistance_zero (beta : QStar) :
    omegaRationalLayerResistance beta TreeN.zero = 𝟘 := rfl

theorem omegaLayerResistance_succ (beta : QStar) (n : TreeN) :
    omegaRationalLayerResistance beta (TreeN.succ n) =
      beta * (𝟙 + omegaRationalLayerResistance beta n) := rfl

theorem omegaLayerResistance_one (beta : QStar) :
    omegaRationalLayerResistance beta (TreeN.succ TreeN.zero) = beta := by
  change beta * (𝟙 + (𝟘 : QStar)) = beta
  rw [add_zero, mul_one]

theorem omegaLayerResistance_two (beta : QStar) :
    omegaRationalLayerResistance beta (TreeN.succ (TreeN.succ TreeN.zero)) =
      beta * (𝟙 + beta) := by
  rw [omegaLayerResistance_succ, omegaLayerResistance_one]

theorem omegaLayerPower_zero (beta : QStar) :
    omegaRationalLayerPower beta TreeN.zero = 𝟙 := rfl

theorem omegaLayerPower_succ (beta : QStar) (n : TreeN) :
    omegaRationalLayerPower beta (TreeN.succ n) =
      beta * omegaRationalLayerPower beta n := rfl

theorem omegaLayerResistance_exact_residual
    (beta r : QStar) (hfix : r = beta * (𝟙 + r)) :
    ∀ n : TreeN,
      r + -omegaRationalLayerResistance beta n =
        omegaRationalLayerPower beta n * r := by
  intro n
  induction n with
  | nil =>
      change r + -(𝟘 : QStar) = (𝟙 : QStar) * r
      rw [neg_zero, add_zero, one_mul]
  | cons c n ih =>
      cases c
      change r + -(beta * (𝟙 + omegaRationalLayerResistance beta n)) =
        (beta * omegaRationalLayerPower beta n) * r
      calc
        r + -(beta * (𝟙 + omegaRationalLayerResistance beta n)) =
            beta * (𝟙 + r) + -(beta * (𝟙 + omegaRationalLayerResistance beta n)) := by
          rw [← hfix]
        _ = beta * ((𝟙 + r) + -(𝟙 + omegaRationalLayerResistance beta n)) := by
          rw [CRing.mul_sub]
        _ = beta * (r + -omegaRationalLayerResistance beta n) := by
          rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add]
        _ = beta * (omegaRationalLayerPower beta n * r) := by rw [ih]
        _ = (beta * omegaRationalLayerPower beta n) * r := (mul_assoc _ _ _).symm

end Rootless
end LocalStar
