import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaEnergyBound_pos_of_different_values
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hM : omegaEnergyBound TreeN.zero U M)
    (u v : OmegaNode TreeN.zero) (hne : U u ≠ U v) :
    𝟘 < M := by
  apply TOField.lt_of_le_of_ne (omegaEnergyBound_nonneg TreeN.zero U M hM)
  intro hzero
  have hb : omegaEnergyBound TreeN.zero U 𝟘 := by
    rw [hzero]
    exact hM
  exact hne (omegaEnergyBound_zero_reachable TreeN.zero U hb
    (omega_primitive_connected u v))

theorem omegaFiniteFreeResponse_energy_pos_of_distinct_data
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (u v : OmegaNode TreeN.zero) (hu : InL u vs) (hv : InL v vs)
    (hne : g u ≠ g v) :
    𝟘 < E := by
  apply omegaEnergyBound_pos_of_different_values U E hU.2.1 u v
  intro he
  apply hne
  exact (hU.1 u hu).symm.trans (he.trans (hU.1 v hv))

theorem omegaFiniteFreeResponse_energy_pos_of_unit_data
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (u v : OmegaNode TreeN.zero) (hu : InL u vs) (hv : InL v vs)
    (hu1 : g u = 𝟙) (hv0 : g v = 𝟘) :
    𝟘 < E := by
  apply omegaFiniteFreeResponse_energy_pos_of_distinct_data vs g U E hU u v hu hv
  intro he
  have hone : (𝟙 : QStar) = 𝟘 := hu1.symm.trans (he.trans hv0)
  exact TField.zero_ne_one hone.symm

end Rootless
end LocalStar
