import LocalGlobalBridge.WordConeEmbedding
import Rootless_Global.G0rFiniteEnergyLists
import LocalStar.TreeStars

open CSR CRing ListOps

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- Map a concrete local primitive edge to the oriented Ω-edge consisting
of its embedded parent and its original primitive letter. -/
def wordToOmegaEdge (axis : Child b) (e : Word.Edge (Child b)) :
    OmegaOrientedEdge axis.idx :=
  (wordToOmega axis e.parent, e.sym.idx)

/-- The child of the image edge is exactly the image of the local child.
This needs no invented global inverse map or effective edge weighting. -/
theorem wordToOmegaEdge_step (axis : Child b) (e : Word.Edge (Child b)) :
    omegaStep axis.idx (wordToOmegaEdge axis e).1 (wordToOmegaEdge axis e).2 =
      wordToOmega axis e.child := by
  change omegaStep axis.idx (wordToOmega axis e.parent) e.sym.idx =
    wordToOmega axis e.child
  calc
    omegaStep axis.idx (wordToOmega axis e.parent) e.sym.idx =
        wordToOmega axis (e.sym :: e.parent) :=
      (wordToOmega_cons axis e.sym e.parent).symm
    _ = wordToOmega axis e.child :=
      congrArg (wordToOmega axis) e.incid.symm

/-- The Ω-oriented voltage drop is the negative of the local edge voltage;
this orientation difference disappears only after squaring. -/
theorem wordToOmegaEdge_drop (axis : Child b)
    (U : OmegaNode axis.idx → QStar) (e : Word.Edge (Child b)) :
    omegaEdgeDrop axis.idx U (wordToOmegaEdge axis e) =
      U (wordToOmega axis e.parent) + -U (wordToOmega axis e.child) := by
  change U (wordToOmega axis e.parent) +
      -(U (omegaStep axis.idx (wordToOmega axis e.parent) e.sym.idx)) =
    U (wordToOmega axis e.parent) + -U (wordToOmega axis e.child)
  have hstep : omegaStep axis.idx (wordToOmega axis e.parent) e.sym.idx =
      wordToOmega axis e.child := wordToOmegaEdge_step axis e
  rw [hstep]

/-- Equality of a single primitive unit-edge cost under the concrete
word-to-cone map; this is not a Schur/DtN identity. -/
theorem wordToOmegaEdge_cost (axis : Child b)
    (U : OmegaNode axis.idx → QStar) (e : Word.Edge (Child b)) :
    omegaEdgeCost axis.idx U (wordToOmegaEdge axis e) =
      LocalStar.FTree.dE e (fun w => U (wordToOmega axis w)) *
      LocalStar.FTree.dE e (fun w => U (wordToOmega axis w)) := by
  unfold omegaEdgeCost
  rw [wordToOmegaEdge_drop axis U e]
  let p : QStar := U (wordToOmega axis e.parent)
  let q : QStar := U (wordToOmega axis e.child)
  change (p + -q) * (p + -q) = (q + -p) * (q + -p)
  have flip : p + -q = -(q + -p) := by
    rw [neg_add, neg_neg]
    exact add_comm _ _
  rw [flip, neg_mul_neg]

/-- Concrete finite lists of embedded primitive edges. Duplicates are not
introduced by image mapping because the word-to-Ω map is injective. -/
def omegaFiniteTreeEdges (axis : Child b) (T : LocalStar.FTree b) :
    List (OmegaOrientedEdge axis.idx) :=
  mapL (wordToOmegaEdge axis) T.edges

/-- The oriented edge image is injective. This is stronger than the
existence of individual ambient Ω-edges and yields unique edge transport. -/
theorem wordToOmegaEdge_injective (axis : Child b) :
    Function.Injective (wordToOmegaEdge axis) := by
  intro e f he
  have hc : wordToOmega axis e.child = wordToOmega axis f.child := by
    calc
      wordToOmega axis e.child =
          omegaStep axis.idx (wordToOmegaEdge axis e).1
            (wordToOmegaEdge axis e).2 := (wordToOmegaEdge_step axis e).symm
      _ = omegaStep axis.idx (wordToOmegaEdge axis f).1
            (wordToOmegaEdge axis f).2 := by rw [he]
      _ = wordToOmega axis f.child := wordToOmegaEdge_step axis f
  exact Word.Edge.eq_of_child (wordToOmega_injective axis hc)

/-- Embedded finite-tree edges form a duplicate-free Ω-edge enumeration. -/
theorem omegaFiniteTreeEdges_nodup (axis : Child b) (T : LocalStar.FTree b) :
    NodupL (omegaFiniteTreeEdges axis T) := by
  unfold omegaFiniteTreeEdges
  exact LocalStar.nodup_mapL_inj (wordToOmegaEdge axis)
    (fun e f he => wordToOmegaEdge_injective axis he)
    T.edges (LocalStar.FTree.edges_nodup T)

/-- Exact derived-only unit-energy bridge on *the selected finite edges*.
It neither bounds energy on all of Ω nor identifies local/Ω responses. -/
theorem finiteTree_energy_eq_omega (axis : Child b)
    (T : LocalStar.FTree b) (U : OmegaNode axis.idx → QStar) :
    omegaEnergyOn axis.idx U (omegaFiniteTreeEdges axis T) =
      LocalStar.FTree.energyT T (fun w => U (wordToOmega axis w)) := by
  unfold omegaEnergyOn omegaFiniteTreeEdges
  unfold LocalStar.FTree.energyT LocalStar.FTree.ebilT
  rw [LocalStar.FTree.sumL_mapL]
  exact LocalStar.sumL_congr
    (fun e _ => wordToOmegaEdge_cost axis U e)

end LocalGlobalBridge
