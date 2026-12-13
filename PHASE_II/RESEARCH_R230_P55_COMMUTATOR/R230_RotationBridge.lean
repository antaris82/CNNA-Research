import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r230_witness_energyQ_one : r229WitnessEnergyQ = 𝟙 := by
  change ((𝟘 : QStar) + 𝟙*𝟙 + (-𝟙)*(-𝟙)) * (𝟙 + -inv (omegaNoteArity TreeN.one)) = 𝟙
  rw [one_mul,zero_add,neg_mul_neg,one_mul]
  have htwo : omegaNoteArity TreeN.one = (𝟙 : QStar) + 𝟙 := by
    change (𝟙 : QStar) + (𝟙 + 𝟘) = 𝟙 + 𝟙
    rw [add_zero]
  rw [← htwo,left_distrib,mul_one,mul_neg,LocalStar.mul_inv_self (omegaNoteArity_ne_zero TreeN.one)]
  rw [htwo,add_assoc,add_neg_cancel,add_zero]

theorem r230_W_pair_one (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair o (r229Witness o) (r229Witness o) = 𝟙 := by
  rw [omegaHaarCompletion_pair_self,r229_witness_energy_rational,r230_witness_energyQ_one,TreeR.ofQ_one]

theorem r230_V_pair_one (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair o (r230V o) (r230V o) = 𝟙 :=
  (omegaHaarSpectralComplex_pair_isometry o _ _ _ (r229Witness o) (r229Witness o)
    (omegaHaarSpectralComplex_square o _ _ _ _ _ (r96E_P55 o).1 r163BinaryNormalizer_normalizes)).trans (r230_W_pair_one o)

theorem r230_reversed_frame (o : OmegaNode TreeN.zero) : r170OrthonormalFrame o (r230V o) (r229Witness o) := by
  refine ⟨r230_V_pair_one o,r230_W_pair_one o,?_⟩
  exact (omegaHaarCompletion_pair_comm o (r229Witness o) (r230V o)).trans
    (omegaHaarSpectralComplex_diagonal_zero o _ _ _ _)

theorem r230_inverse_energy_one : TreeR.ofQ (inv r229WitnessEnergyQ) = 𝟙 := by
  rw [r230_witness_energyQ_one,inv_one,TreeR.ofQ_one]

theorem r230_J_simple_action (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o X = r175SimpleAction o (r230V o) (r229Witness o) X := by
  rw [r230_J_formula]
  unfold r230Plane omegaHaarSpectralPlane r229MiddleCoefficient r230SecondCoefficient r175SimpleAction r169Frame
  rw [r230_inverse_energy_one,one_mul,one_mul,omegaHaarCompletion_add_comm]

theorem r230_rotation_bridge (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (X : OmegaHaarNamedEnergyCompletion o) :
    r174AmbientRotation o (r230V o) (r229Witness o) q X = r176RotationPolynomial o (r230J o) q X := by
  refine (r176AmbientRotation_polynomial o _ _ X (r230_reversed_frame o) q).trans ?_
  have h : r175SimpleAction o (r230V o) (r229Witness o) = r230J o := funext (fun Y => (r230_J_simple_action o Y).symm)
  rw [h]

theorem r230_rotation_pair (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (hq : r173RotationUnit q)
    (X Y : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r176RotationPolynomial o (r230J o) q X)
      (r176RotationPolynomial o (r230J o) q Y) = omegaHaarCompletion_pair o X Y := by
  rw [← r230_rotation_bridge o q X,← r230_rotation_bridge o q Y]
  exact r174AmbientRotation_pair o _ _ X Y (r230_reversed_frame o) q hq

theorem r230_rotation_comp (o : OmegaNode TreeN.zero) (q t : r173RotationCoord) (X : OmegaHaarNamedEnergyCompletion o) :
    r176RotationPolynomial o (r230J o) q (r176RotationPolynomial o (r230J o) t X) =
      r176RotationPolynomial o (r230J o) (r173RotationMul q t) X := by
  rw [← r230_rotation_bridge o t X,
    ← r230_rotation_bridge o q (r174AmbientRotation o (r230V o) (r229Witness o) t X),
    ← r230_rotation_bridge o (r173RotationMul q t) X]
  exact r174AmbientRotation_comp o _ _ X (r230_reversed_frame o) q t

theorem r230_rotation_inverse (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (hq : r173RotationUnit q)
    (X : OmegaHaarNamedEnergyCompletion o) :
    r176RotationPolynomial o (r230J o) (r173RotationInv q) (r176RotationPolynomial o (r230J o) q X) = X := by
  rw [← r230_rotation_bridge o q X,
    ← r230_rotation_bridge o (r173RotationInv q) (r174AmbientRotation o (r230V o) (r229Witness o) q X)]
  exact r174AmbientRotation_inverse o _ _ X (r230_reversed_frame o) q hq

theorem r230_rotation_commutes_J (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o (r176RotationPolynomial o (r230J o) q X) = r176RotationPolynomial o (r230J o) q (r230J o X) :=
  r176RotationPolynomial_commute o _ _ (r230_J_skew o) (fun _ => rfl) q X

end LocalStar.Rootless
