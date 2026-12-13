import Rootless_Global.G215RationalLayerRecursion

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

def omegaLayerDerivedFixedPoint (beta : QStar) : QStar :=
  inv (𝟙 + -beta) * beta

theorem omegaLayerDerivedFixedPoint_equation
    (beta : QStar) (hden : (𝟙 + -beta) ≠ 𝟘) :
    omegaLayerDerivedFixedPoint beta =
      beta * (𝟙 + omegaLayerDerivedFixedPoint beta) := by
  have hmain : (𝟙 + -beta) * omegaLayerDerivedFixedPoint beta = beta := by
    unfold omegaLayerDerivedFixedPoint
    rw [← mul_assoc, LocalStar.mul_inv_self hden, one_mul]
  have hrel : omegaLayerDerivedFixedPoint beta +
      -(beta * omegaLayerDerivedFixedPoint beta) = beta := by
    calc
      omegaLayerDerivedFixedPoint beta +
          -(beta * omegaLayerDerivedFixedPoint beta) =
          (𝟙 + -beta) * omegaLayerDerivedFixedPoint beta := by
        rw [right_distrib, one_mul, neg_mul]
      _ = beta := hmain
  calc
    omegaLayerDerivedFixedPoint beta =
        (omegaLayerDerivedFixedPoint beta +
          -(beta * omegaLayerDerivedFixedPoint beta)) +
            beta * omegaLayerDerivedFixedPoint beta :=
      (LocalStar.sub_add_cancel' _ _).symm
    _ = beta + beta * omegaLayerDerivedFixedPoint beta := by rw [hrel]
    _ = beta * (𝟙 + omegaLayerDerivedFixedPoint beta) := by
      rw [left_distrib, mul_one]

theorem omegaLayerDerivedFixedPoint_exact_residual
    (beta : QStar) (hden : (𝟙 + -beta) ≠ 𝟘) (n : TreeN) :
    omegaLayerDerivedFixedPoint beta + -omegaRationalLayerResistance beta n =
      omegaRationalLayerPower beta n * omegaLayerDerivedFixedPoint beta :=
  omegaLayerResistance_exact_residual beta (omegaLayerDerivedFixedPoint beta)
    (omegaLayerDerivedFixedPoint_equation beta hden) n

end Rootless
end LocalStar
