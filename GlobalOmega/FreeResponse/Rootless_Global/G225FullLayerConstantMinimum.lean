import Rootless_Global.G220FullForwardLayerPinning
import Rootless_Global.G0j2GlobalEnergyCore

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Constant cylinder data have a canonical zero-energy extension. -/
theorem omegaFullLayer_constant_realization
    (n : TreeN) (v : OmegaNode TreeN.zero) (c : QStar) :
    ∀ x, omegaFullForwardLayer v n x → (fun _ : OmegaNode TreeN.zero => c) x = c := by
  intro x _
  rfl

/-- The global constant realization is energetically minimal on every
    finite primitive edge list, with no finiteness assumption on the layer. -/
theorem omegaFullLayer_constant_le_every_extension
    (c : QStar) (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun _ => c) F ≤
      omegaEnergyOn TreeN.zero U F := by
  rw [omegaEnergyOn_const]
  exact omegaEnergyOn_nonneg TreeN.zero U F

/-- If another realization attains the same *global zero-energy minimum*,
    the full-layer pinning theorem fixes its gauge and gives uniqueness. -/
theorem omegaFullLayer_constant_zeroEnergy_unique
    (n : TreeN) (v : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (c : QStar)
    (hzero : omegaEnergyBound TreeN.zero U 𝟘)
    (hlayer : ∀ x, omegaFullForwardLayer v n x → U x = c) :
    U = (fun _ => c) := by
  have hv : U v = c := omegaFullForwardLayer_forces_root n v U c 𝟘 hzero hlayer
  funext x
  calc
    U x = U v := omegaEnergyBound_zero_reachable TreeN.zero U hzero
      (omega_primitive_connected x v)
    _ = c := hv

/-- Uniqueness of the zero-energy minimizer is independent of the chosen
    nonempty full observation layer. -/
theorem omegaFullLayer_constant_zeroEnergy_unique_pair
    (n m : TreeN) (v w : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar) (c : QStar)
    (hU : omegaEnergyBound TreeN.zero U 𝟘)
    (hV : omegaEnergyBound TreeN.zero V 𝟘)
    (hUn : ∀ x, omegaFullForwardLayer v n x → U x = c)
    (hVm : ∀ x, omegaFullForwardLayer w m x → V x = c) :
    U = V := by
  rw [omegaFullLayer_constant_zeroEnergy_unique n v U c hU hUn,
      omegaFullLayer_constant_zeroEnergy_unique m w V c hV hVm]

end Rootless
end LocalStar
