import Rootless_Global.G0j41PinnedRealEnergyScaling

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaPinnedReal_ext
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (h : ∀ v, A.potential v = B.potential v) : A = B := by
  have hp : A.potential = B.potential := funext h
  cases A with
  | mk potentialA gaugeA finiteA =>
      cases B with
      | mk potentialB gaugeB finiteB =>
          cases hp
          rfl

theorem omegaPinnedReal_eq_iff_potential
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor) :
    A = B ↔ ∀ v, A.potential v = B.potential v := by
  constructor
  · intro h v
    rw [h]
  · exact omegaPinnedReal_ext A B

theorem omegaPinnedRealAdd_comm
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealAdd A B = omegaPinnedRealAdd B A := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealAdd_comm_potential A B v

theorem omegaPinnedRealAdd_assoc
    {anchor : OmegaNode TreeN.zero}
    (A B C : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealAdd (omegaPinnedRealAdd A B) C =
      omegaPinnedRealAdd A (omegaPinnedRealAdd B C) := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealAdd_assoc_potential A B C v

theorem omegaPinnedRealAdd_zero_right
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealAdd A (omegaPinnedRealZero anchor) = A := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealAdd_zero_potential A v

theorem omegaPinnedRealAdd_zero_left
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealAdd (omegaPinnedRealZero anchor) A = A := by
  apply omegaPinnedReal_ext
  intro v
  exact zero_add (A.potential v)

theorem omegaPinnedRealAdd_neg_right
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealAdd A (omegaPinnedRealNeg A) =
      omegaPinnedRealZero anchor := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealAdd_neg_potential A v

theorem omegaPinnedRealAdd_neg_left
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealAdd (omegaPinnedRealNeg A) A =
      omegaPinnedRealZero anchor := by
  apply omegaPinnedReal_ext
  intro v
  exact neg_add_cancel (A.potential v)

theorem omegaPinnedRealNeg_invol
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealNeg (omegaPinnedRealNeg A) = A := by
  apply omegaPinnedReal_ext
  intro v
  exact neg_neg (A.potential v)

theorem omegaPinnedRealScale_one
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealScale (𝟙 : TreeR QStar) A = A := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealScale_one_potential A v

theorem omegaPinnedRealScale_zero
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealScale (𝟘 : TreeR QStar) A =
      omegaPinnedRealZero anchor := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealScale_zero_potential A v

theorem omegaPinnedRealScale_mul
    {anchor : OmegaNode TreeN.zero}
    (r s : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealScale r (omegaPinnedRealScale s A) =
      omegaPinnedRealScale (r * s) A := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealScale_mul_potential r s A v

theorem omegaPinnedRealScale_add_scalar
    {anchor : OmegaNode TreeN.zero}
    (r s : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealScale (r + s) A =
      omegaPinnedRealAdd (omegaPinnedRealScale r A)
        (omegaPinnedRealScale s A) := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealScale_add_scalar_potential r s A v

theorem omegaPinnedRealScale_distrib_add
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar) (A B : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealScale r (omegaPinnedRealAdd A B) =
      omegaPinnedRealAdd (omegaPinnedRealScale r A)
        (omegaPinnedRealScale r B) := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealScale_add_potential r A B v

theorem omegaPinnedRealScale_zero_carrier
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar) :
    omegaPinnedRealScale r (omegaPinnedRealZero anchor) =
      omegaPinnedRealZero anchor := by
  apply omegaPinnedReal_ext
  intro v
  exact CSR.mul_zero r

theorem omegaPinnedRealNeg_zero
    (anchor : OmegaNode TreeN.zero) :
    omegaPinnedRealNeg (omegaPinnedRealZero anchor) =
      omegaPinnedRealZero anchor := by
  apply omegaPinnedReal_ext
  intro v
  exact neg_zero

theorem omegaPinnedRealScale_neg_scalar
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor) :
    omegaPinnedRealScale (-r) A =
      omegaPinnedRealNeg (omegaPinnedRealScale r A) := by
  apply omegaPinnedReal_ext
  intro v
  exact omegaPinnedRealScale_neg_potential r A v

end Rootless
end LocalStar
