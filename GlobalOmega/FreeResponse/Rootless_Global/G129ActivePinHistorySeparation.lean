import Rootless_Global.G124PassiveHistoryDiamond
import Rootless_Global.G104PinnedExteriorResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaActivePin_strictEnergyAndChange
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h U : OmegaNode TreeN.zero → QStar)
    (E : QStar)
    (hagree : ∀ z, InL z vs → h z = g z)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (x : OmegaNode TreeN.zero)
    (hmismatch : h x ≠ U x) :
    ∃ V F, OmegaFiniteFreeResponse (x :: vs) h V F ∧
      E < F ∧ V ≠ U := by
  obtain ⟨V, F, hV⟩ := omegaFiniteFreeResponse_exists_independent
    x (x :: vs) (Or.inl rfl) h
  have hlt := omegaPinnedTerminal_energy_lt_of_mismatch_primitive
    anchor vs ha g h U V E F hagree hU x hV hmismatch
  refine ⟨V, F, hV, hlt, ?_⟩
  intro hVU
  have hx : U x = h x := by
    have hv : V x = h x := hV.1 x (Or.inl rfl)
    rw [hVU] at hv
    exact hv
  exact hmismatch hx.symm

end Rootless
end LocalStar
