import Rootless_Global.G119FiniteResponseLinearCore
import Rootless_Global.G0yFiniteCutSuperposition

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Every finite rational primitive cut profile, regardless of its number
    of active edges, is already a global free Ω response for some nonempty
    finite terminal list. This uses G112; no chosen b is built into Ω. -/
theorem omegaAnyFiniteCutProfile_is_freeResponse
    (anchor : OmegaNode TreeN.zero)
    (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar)) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs (omegaFiniteCutSum a L)
        (omegaFiniteCutSum a L) E := by
  exact omegaFiniteGradient_nonemptyFreeResponse anchor
    (omegaFiniteCutSum a L) (omegaFiniteCutSum_finiteGradient a L)

/-- The assigned gradient is exactly realised on every prescribed edge,
    provided the edge list has no repeated primitive edge. -/
theorem omegaFiniteCutProfile_prescribedDrops
    (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L))
    (e : OmegaOrientedEdge TreeN.zero) (d : QStar)
    (he : InL (e, d) L) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a L) e = -d := by
  exact omegaFiniteCutSum_drop_unique a L hL e d he

/-- Off the prescribed finite support the global response gradient vanishes. -/
theorem omegaFiniteCutProfile_zeroElsewhere
    (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (mapL Prod.fst L)) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a L) e = 𝟘 := by
  exact omegaFiniteCutSum_noExterior a L e he

end Rootless
end LocalStar
