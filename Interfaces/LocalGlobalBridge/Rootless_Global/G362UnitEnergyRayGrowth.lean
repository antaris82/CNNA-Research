import Rootless_Global.G347SelectedTraceCutObstruction
import Rootless_Global.G0j15IntrinsicScaling

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaUnitEnergyRayGrowth (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    OmegaNode TreeN.zero → QStar :=
  omegaScale TreeN.zero (natCast (K := QStar) (twoPow k))
    (omegaRayDyadicCutPotential ρ (k + k))

theorem omegaUnitEnergyRayGrowth_energyOne (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    omegaEnergyBound TreeN.zero (omegaUnitEnergyRayGrowth ρ k) 𝟙 := by
  have h := omegaEnergyBound_scale TreeN.zero (natCast (K := QStar) (twoPow k))
    (omegaRayDyadicCutPotential ρ (k + k)) (eps (K := QStar) (k + k))
    (omegaRayDyadicCutPotential_exact_energy ρ (k + k)).1
  have hs : (natCast (K := QStar) (twoPow k) * natCast (K := QStar) (twoPow k)) *
      eps (K := QStar) (k + k) = 𝟙 := by
    rw [eps_add, mul_mul_mul_comm, natCast_twoPow_mul_eps, mul_one]
  rw [hs] at h
  exact h

theorem omegaUnitEnergyRayGrowth_tail (ρ : OmegaForwardRay TreeN.zero) (k n : TreeN)
    (hn : TreeN.PathLE (twoPow (k + k)) n) :
    omegaUnitEnergyRayGrowth ρ k (omegaForwardVertex ρ n) =
      natCast (K := QStar) (twoPow k) := by
  change natCast (K := QStar) (twoPow k) *
    omegaRayDyadicCutPotential ρ (k + k) (omegaForwardVertex ρ n) = _
  rw [omegaRayDyadicCutPotential_tail_one ρ (k + k) n hn, mul_one]

theorem omegaUnitEnergyRayGrowth_arbitrarilyLarge (ρ : OmegaForwardRay TreeN.zero)
    (B : QStar) :
    ∃ V : OmegaNode TreeN.zero → QStar,
      omegaEnergyBound TreeN.zero V 𝟙 ∧
      ∃ N : TreeN, ∀ n, TreeN.PathLE N n → B < V (omegaForwardVertex ρ n) := by
  let k := archBound B
  refine ⟨omegaUnitEnergyRayGrowth ρ k, omegaUnitEnergyRayGrowth_energyOne ρ k,
    twoPow (k + k), ?_⟩
  intro n hn
  rw [omegaUnitEnergyRayGrowth_tail ρ k n hn]
  exact lt_of_le_of_lt (le_archBound B) (natCast_lt (lt_twoPow k))

end Rootless
end LocalStar
