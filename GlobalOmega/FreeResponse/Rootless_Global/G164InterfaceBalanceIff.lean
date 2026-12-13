import Rootless_Global.G156InterfaceGluing

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A primitive gluing minimum forces its regional currents to cancel
against EVERY variation with zero prescribed outer boundary trace.
Unlike an infinite Kirchhoff sum, both pairings are exact finite sums.
The hypothesis that regional traces agree is indispensable. -/
theorem omegaRegionGlue_current_balance_of_least
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (g U V : OmegaNode axis → QStar)
    (hshared : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hLeast : omegaFiniteDirichletLeast axis (appL F G) B g
      (omegaRegionGlue axis F U V)) :
    ∀ W : OmegaNode axis → QStar, (∀ x, B x → W x = 𝟘) →
      omegaFiniteCrossEnergy axis F U W +
        omegaFiniteCrossEnergy axis G V W = 𝟘 := by
  intro W hW
  have hOrth := omegaFiniteDirichletLeast_orthogonal axis (appL F G)
    B g (omegaRegionGlue axis F U V) W hLeast hW
  rw [omegaFiniteCrossEnergy_appL] at hOrth
  have hf := omegaFiniteCrossEnergy_endpoints_congr_left axis F
    (omegaRegionGlue axis F U V) U W
    (omegaRegionGlue_left axis F U V)
  have hg := omegaFiniteCrossEnergy_endpoints_congr_left axis G
    (omegaRegionGlue axis F U V) V W
    (omegaRegionGlue_right axis F G U V hshared)
  rw [hf, hg] at hOrth
  exact hOrth

/-- Necessary AND sufficient weak-dual gluing criterion. With a common
outer trace and matching interface values, a glued finite primitive
potential is globally minimal exactly if the summed regional currents
vanish on all admissible variations. This is about the concatenated edge
list; genuine disjoint primitive region decompositions require a separate
no-overlap proof. -/
theorem omegaRegionGlue_least_iff_current_balance
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U V : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x)
    (hV : ∀ x, B x → V x = g x)
    (hshared : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x) :
    omegaFiniteDirichletLeast axis (appL F G) B g
      (omegaRegionGlue axis F U V) ↔
    ∀ W : OmegaNode axis → QStar, (∀ x, B x → W x = 𝟘) →
      omegaFiniteCrossEnergy axis F U W +
        omegaFiniteCrossEnergy axis G V W = 𝟘 := by
  constructor
  · intro hLeast
    exact omegaRegionGlue_current_balance_of_least axis F G B g U V
      hshared hLeast
  · intro hBalance
    exact omegaRegionGlue_finiteLeast_of_current_balance axis F G
      B g U V hU hV hshared hBalance

end Rootless
end LocalStar
