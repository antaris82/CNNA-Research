import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r229C_eigen_zero_iff (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o U = omegaHaarCompletion_scale o 𝟘 U ↔ r229E_zero o U = U := by
  constructor
  · exact r229_E_zero_on_zero o U
  · intro h
    have e := r229_E_zero_eigen o U
    rw [h] at e
    exact e

theorem r229C_eigen_middle_iff (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o U = omegaHaarCompletion_scale o r229L U ↔ r229E_middle o U = U := by
  constructor
  · exact r229_E_middle_on_middle o U
  · intro h
    have e := r229_E_middle_eigen o U
    rw [h] at e
    exact e

theorem r229C_eigen_one_iff (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o U = omegaHaarCompletion_scale o 𝟙 U ↔ r229E_one o U = U := by
  constructor
  · exact r229_E_one_on_one o U
  · intro h
    have e := r229_E_one_eigen o U
    rw [h] at e
    exact e

theorem r229C_middle_eigenspace_line (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r229A o U = omegaHaarCompletion_scale o r229L U ↔
      ∃ r : TreeR QStar, U = omegaHaarCompletion_scale o r (r229Witness o) :=
  (r229C_eigen_middle_iff o U).trans (r229_middle_image_iff o U)

end LocalStar.Rootless
