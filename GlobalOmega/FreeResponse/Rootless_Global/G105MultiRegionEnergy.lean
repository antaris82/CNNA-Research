import Rootless_Global.G102AdjacentStarOverlap

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Primitive energy adds on a disjoint union of finite, duplicate-free edge lists.
    Shared vertices are permitted; no star centre is chosen. -/
theorem omegaDisjointRegions_energyBound
    (axis : TreeN) (U : OmegaNode axis → QStar) (E : QStar)
    (F G : List (OmegaOrientedEdge axis))
    (hU : omegaEnergyBound axis U E)
    (hF : NodupL F) (hG : NodupL G)
    (hdisj : ∀ e, InL e F → InL e G → False) :
    omegaEnergyOn axis U F + omegaEnergyOn axis U G ≤ E := by
  rw [← omegaEnergyOn_appL]
  exact hU (appL F G) (nodup_appL_of_disj F G hF hG hdisj)

/-- Three adjacent region descriptions which all contain the same primitive
    edge have two surplus copies.  This is an identity of lists, independent
    of any variational minimiser. -/
theorem omegaTripleSharedEdge_correction
    (axis : TreeN) (U : OmegaNode axis → QStar)
    (e : OmegaOrientedEdge axis)
    (F G H : List (OmegaOrientedEdge axis)) :
    (omegaEnergyOn axis U (e :: F) + omegaEnergyOn axis U (e :: G)) +
      omegaEnergyOn axis U (e :: H) =
      omegaEnergyOn axis U (e :: appL F (appL G H)) +
        (omegaEdgeCost axis U e + omegaEdgeCost axis U e) := by
  let A := omegaEnergyOn axis U (e :: appL F G)
  let B := omegaEdgeCost axis U e
  let C := omegaEnergyOn axis U (e :: H)
  calc
    (omegaEnergyOn axis U (e :: F) + omegaEnergyOn axis U (e :: G)) +
        omegaEnergyOn axis U (e :: H) = (A + B) + C := by
          exact congrArg (fun x => x + C)
            (omegaSharedEdge_doubleCount axis U e F G)
    _ = (A + C) + B := by
      calc
        (A + B) + C = A + (B + C) := add_assoc A B C
        _ = A + (C + B) := congrArg (fun x => A + x) (add_comm B C)
        _ = (A + C) + B := (add_assoc A C B).symm
    _ = (omegaEnergyOn axis U (e :: appL (appL F G) H) + B) + B := by
      exact congrArg (fun x => x + B)
        (omegaSharedEdge_doubleCount axis U e (appL F G) H)
    _ = omegaEnergyOn axis U (e :: appL F (appL G H)) + (B + B) := by
      rw [appL_assoc, add_assoc]

end Rootless
end LocalStar
