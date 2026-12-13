import Rootless_Global.G0rFiniteEnergyLists
import Rootless_Global.G0xTwoEdgeEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaIncidentEdge (axis : TreeN) (v : OmegaNode axis)
    (e : OmegaOrientedEdge axis) : Prop :=
  e.1 = v ∨ omegaStep axis e.1 e.2 = v

theorem omegaAdjacentStars_sharedEdge (axis : TreeN)
    (v : OmegaNode axis) (c : TreeN) :
    omegaIncidentEdge axis v (v, c) ∧
      omegaIncidentEdge axis (omegaStep axis v c) (v, c) := by
  constructor
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem omegaChildStar_parentEdge (axis : TreeN)
    (v : OmegaNode axis) (c : TreeN) :
    (omegaParent axis (omegaStep axis v c),
      omegaIncoming axis (omegaStep axis v c)) = (v, c) := by
  rw [omegaParent_step, omegaIncoming_step]

theorem omegaAdjacentOutgoingStars_distinct (axis : TreeN)
    (v : OmegaNode axis) (c d : TreeN) :
    (v, c) ≠ (omegaStep axis v c, d) :=
  omega_two_forward_edges_distinct axis v c d

theorem omegaSharedEdge_union_nodup (axis : TreeN)
    (e : OmegaOrientedEdge axis) (F G : List (OmegaOrientedEdge axis))
    (heF : ¬ InL e F) (heG : ¬ InL e G)
    (hF : NodupL F) (hG : NodupL G)
    (hdisj : ∀ f, InL f F → InL f G → False) :
    NodupL (e :: appL F G) := by
  constructor
  · intro he
    cases inL_appL_cases F G he with
    | inl h => exact heF h
    | inr h => exact heG h
  · exact nodup_appL_of_disj F G hF hG hdisj

theorem omegaSharedEdge_doubleCount (axis : TreeN)
    (U : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis)
    (F G : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis U (e :: F) + omegaEnergyOn axis U (e :: G) =
      omegaEnergyOn axis U (e :: appL F G) + omegaEdgeCost axis U e := by
  change (omegaEdgeCost axis U e + omegaEnergyOn axis U F) +
      (omegaEdgeCost axis U e + omegaEnergyOn axis U G) =
    (omegaEdgeCost axis U e + omegaEnergyOn axis U (appL F G)) +
      omegaEdgeCost axis U e
  rw [omegaEnergyOn_appL]
  let C := omegaEdgeCost axis U e
  let A := omegaEnergyOn axis U F
  let B := omegaEnergyOn axis U G
  change (C + A) + (C + B) = (C + (A + B)) + C
  calc
    (C + A) + (C + B) = C + (A + (C + B)) := add_assoc C A (C + B)
    _ = C + (C + (A + B)) := congrArg (fun x => C + x) (add_left_comm A C B)
    _ = (C + (A + B)) + C := add_comm C (C + (A + B))

theorem omegaAdjacentStars_doubleCount (axis : TreeN)
    (v : OmegaNode axis) (c : TreeN) (U : OmegaNode axis → QStar)
    (F G : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis U ((v, c) :: F) +
        omegaEnergyOn axis U ((v, c) :: G) =
      omegaEnergyOn axis U ((v, c) :: appL F G) + omegaEdgeCost axis U (v, c) :=
  omegaSharedEdge_doubleCount axis U (v, c) F G

end Rootless
end LocalStar
