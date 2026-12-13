import Rootless_Global.G352UnaryTraceCompletion
import Rootless_Global.G432RadialCapacitySharpness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaUnaryTraceApprox_valid (root : OmegaNode TreeN.zero) (c k : TreeN) :
    OmegaFiniteSelectedVariation root [c] (omegaUnaryTraceApprox root c k) :=
  omegaUnaryTraceApprox_finiteCoMoving root c k

theorem omegaUnaryConeError_energy_exact (root : OmegaNode TreeN.zero) (c k : TreeN) :
    OmegaExactPrimitiveEnergy TreeN.zero (fun x => omegaRootConeIndicator root x + -omegaUnaryTraceApprox root c k x)
      (eps (K := QStar) k) := by
  have he := omegaUnaryTraceApprox_difference_exact_energy root c k
  have hf : (fun x => omegaRootConeIndicator root x + -omegaUnaryTraceApprox root c k x) =
      (fun x => -(omegaUnaryTraceApprox root c k x + -omegaRootConeIndicator root x)) := by
    funext x
    calc
      omegaRootConeIndicator root x + -omegaUnaryTraceApprox root c k x =
          -omegaUnaryTraceApprox root c k x + omegaRootConeIndicator root x := add_comm _ _
      _ = -(omegaUnaryTraceApprox root c k x + -omegaRootConeIndicator root x) := by rw [neg_add, neg_neg]
  rw [hf]
  constructor
  · intro F hF
    rw [omegaUnary_energyOn_neg]
    exact he.1 F hF
  · intro M hM
    apply he.2 M
    intro F hF
    have hh := hM F hF
    rw [omegaUnary_energyOn_neg] at hh
    exact hh

theorem omegaUnaryConeCapacity_least (root : OmegaNode TreeN.zero) (c : TreeN) :
    let S := fun E : QStar => ∃ V : OmegaNode TreeN.zero → QStar,
      OmegaFiniteSelectedVariation root [c] V ∧
      OmegaExactPrimitiveEnergy TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) E
    (∀ E, S E → 𝟘 ≤ E) ∧ ∀ M : QStar, (∀ E, S E → M ≤ E) → M ≤ 𝟘 := by
  constructor
  · intro E hE
    obtain ⟨V,_,h⟩ := hE
    exact omegaEnergyBound_nonneg _ _ _ h.1
  · intro M hM
    apply TOField.le_of_forall_le_add_eps
    intro k
    have hh := hM _ ⟨omegaUnaryTraceApprox root c k,omegaUnaryTraceApprox_valid root c k,omegaUnaryConeError_energy_exact root c k⟩
    rw [zero_add]
    exact hh

end Rootless
end LocalStar
