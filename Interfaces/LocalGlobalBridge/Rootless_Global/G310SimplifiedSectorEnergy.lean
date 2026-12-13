import Rootless_Global.G303BalancedEnergyFormula

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaUnitSectorDrop_zero (b : TreeN) :
    omegaSectorLevelDrop b TreeN.zero 𝟙 = -(𝟙 + -inv (omegaNoteArity b)) := by
  unfold omegaSectorLevelDrop
  rw [omegaNoteSectorProfile_zero]
  change (𝟘 : QStar) + -(𝟙 * (𝟙 + -omegaNoteDecay b (TreeN.succ TreeN.zero))) = _
  rw [zero_add, one_mul, omegaNoteDecay_succ, omegaNoteDecay_zero]
  unfold omegaNoteChildValue
  rw [mul_one]

theorem omegaMatchedSideUnitTotal_closed
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙 =
      omegaNoteArity (TreeN.succ b) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))) := by
  let q := omegaNoteArity (TreeN.succ b)
  let d := (𝟙 : QStar) + -inv q
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero _
  have hd : d ≠ 𝟘 := omegaNoteArity_branching_den_ne_zero b
  unfold omegaMatchedSideShellTotal
  rw [omegaMatchedSideShellEnergy_exact]
  change (q * (𝟙 * (q * (omegaSectorLevelDrop (TreeN.succ b) TreeN.zero 𝟙 *
    omegaSectorLevelDrop (TreeN.succ b) TreeN.zero 𝟙)))) *
      omegaLayerDerivedFixedPoint (inv q) = q * d
  rw [one_mul, omegaUnitSectorDrop_zero, neg_mul_neg]
  change (q * (q * (d * d))) * (inv d * inv q) = q * d
  calc
    (q * (q * (d * d))) * (inv d * inv q) =
        (q * inv q) * (q * ((d * d) * inv d)) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = q * d := by
      rw [mul_comm q (inv q), LocalStar.inv_mul_self hq, one_mul,
        mul_assoc d d (inv d), LocalStar.mul_inv_self hd, mul_one]

theorem omegaBalancedSide_global_energy_simple
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) :
    (omegaBalancedSideEnergySupData b z label hl amplitude).sup =
      TreeR.ofQ (omegaBalancedAmplitudeNorm (TreeN.succ b) amplitude *
        (𝟙 + -inv (omegaNoteArity (TreeN.succ b)))) := by
  rw [omegaBalancedSide_global_energy_formula, omegaMatchedSideUnitTotal_closed]
  have hq := omegaNoteArity_ne_zero (TreeN.succ b)
  rw [mul_assoc, ← mul_assoc (inv (omegaNoteArity (TreeN.succ b)))
    (omegaNoteArity (TreeN.succ b)), LocalStar.inv_mul_self hq, one_mul]

end Rootless
end LocalStar
