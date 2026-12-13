import Rootless_Global.G101IndependentMultiTerminalUniqueness

open ListOps

namespace LocalStar
namespace Rootless

/-- Direct primitive-Omega refinement, using no chart-response existence.
    Every competitor pinned at the larger terminal set is also a competitor
    for the original terminal data. -/
theorem omegaIndependent_refinesTrace
    (vs ws : List (OmegaNode TreeN.zero))
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse ws U U E := by
  refine ⟨?_, hU.2.1, ?_⟩
  · intro _ _
    rfl
  · intro V M hV hM
    apply hU.2.2 V M
    · intro v hv
      exact (hV v (hsubset v hv)).trans (hU.1 v hv)
    · exact hM

/-- One-step terminal refinement has the same unique primitive minimiser
    when newly pinned data are read from that minimiser. -/
theorem omegaIndependent_nestedRigidity
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws U V F) :
    V = U ∧ F = E := by
  have hRef := omegaIndependent_refinesTrace vs ws hsubset g U E hU
  exact omegaFiniteFreeResponse_unique_independent anchor ws
    (hsubset anchor ha) U V U F E hV hRef

/-- The independent global solution remains unchanged through two nested
    refinements; the middle and final responses have their own constraints. -/
theorem omegaIndependent_threeStage
    (anchor : OmegaNode TreeN.zero)
    (vs ws zs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hST : ∀ v, InL v vs → InL v ws)
    (hTZ : ∀ v, InL v ws → InL v zs)
    (g U V W : OmegaNode TreeN.zero → QStar) (E F G : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws U V F)
    (hW : OmegaFiniteFreeResponse zs V W G) :
    V = U ∧ W = U ∧ F = E ∧ G = E := by
  have hUV := omegaIndependent_nestedRigidity anchor vs ws ha hST
    g U V E F hU hV
  have hVW := omegaIndependent_nestedRigidity anchor ws zs
    (hST anchor ha) hTZ U V W F G hV hW
  exact ⟨hUV.1, hVW.1.trans hUV.1, hUV.2, hVW.2.trans hUV.2⟩

end Rootless
end LocalStar
