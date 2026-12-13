import Rootless_Global.G20SiblingKirchhoff
import Rootless_Global.G219InfiniteSiblingPinning

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-! The finite selected-child response on the *primitive* Ω tree.  Selection
    is external context data and does not construct a canonical branching
    structure or claim global harmonicity on every Ω vertex. -/

/-- Explicit nonempty finite selection with `succ n` primitive Ω-child labels. -/
def omegaSelectedChildArity (n : TreeN) : List TreeN :=
  omegaChildPrefix (TreeN.succ n)

theorem omegaSelectedChildArity_count (n : TreeN) :
    countL (omegaSelectedChildArity n) = TreeN.succ n :=
  omegaChildPrefix_count (TreeN.succ n)

theorem omegaSelectedChildArity_nodup (n : TreeN) :
    NodupL (omegaSelectedChildArity n) :=
  omegaChildPrefix_nodup (TreeN.succ n)

theorem omegaSelectedChildArity_nonempty (n : TreeN) :
    ∃ c, InL c (omegaSelectedChildArity n) := by
  exact ⟨n, Or.inl rfl⟩

/-- At the selected root, the actual globally minimized finite-sibling
    potential obeys the finite Kirchhoff law on the chosen children. -/
theorem omegaSelectedChildRoot_Kirchhoff
    (v : OmegaNode TreeN.zero) (n : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    sumL (omegaSelectedChildArity n)
      (fun c => omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v (omegaSelectedChildArity n) g) c) = 𝟘 :=
  omegaSiblingMeanPotential_Kirchhoff v (omegaSelectedChildArity n)
    (omegaSelectedChildArity_nodup n)
    (omegaSelectedChildArity_nonempty n) g

/-- The unselected infinitely many children have exactly zero outgoing drop.
    No infinite Kirchhoff series is used in this claim. -/
theorem omegaSelectedChildRoot_unobserved_zero
    (v : OmegaNode TreeN.zero) (n : TreeN)
    (g : OmegaNode TreeN.zero → QStar) (c : TreeN)
    (hc : ¬ InL c (omegaSelectedChildArity n)) :
    omegaOutFlux TreeN.zero v
      (omegaSiblingMeanPotential v (omegaSelectedChildArity n) g) c = 𝟘 :=
  omegaSiblingMeanPotential_flux_out v (omegaSelectedChildArity n) g c hc

/-- The actual selected-root free potential has a primitive global energy
    bound, not just an energy bound within the selected finite star. -/
theorem omegaSelectedChildRoot_global_energy
    (v : OmegaNode TreeN.zero) (n : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaEnergyBound TreeN.zero
      (omegaSiblingMeanPotential v (omegaSelectedChildArity n) g)
      (omegaSiblingMeanEnergy v (omegaSelectedChildArity n) g) :=
  omegaSiblingMeanPotential_globalBound v (omegaSelectedChildArity n)
    (omegaSelectedChildArity_nodup n) g

/-- This selected finite-root response is the actual global Ω free response
    for its selected finite terminal data. -/
theorem omegaSelectedChildRoot_global_free_response
    (v : OmegaNode TreeN.zero) (n : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse
      (omegaSiblingTerminals v (omegaSelectedChildArity n)) g
      (omegaSiblingMeanPotential v (omegaSelectedChildArity n) g)
      (omegaSiblingMeanEnergy v (omegaSelectedChildArity n) g) :=
  omegaFiniteFreeResponse_finiteSiblings v (omegaSelectedChildArity n)
    (omegaSelectedChildArity_nodup n)
    (omegaSelectedChildArity_nonempty n) g

end Rootless
end LocalStar
