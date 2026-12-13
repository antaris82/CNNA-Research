import Rootless_Global.G0lFiniteSliceEdges
import LocalStar.FiniteGlueChains
import LocalGlobalBridge.GraphComparison

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- Concrete map from the ambient local `b`-ary word tree to the
forward cone of the global homogeneous Ω-tree at one *chosen* spine origin.
It does not identify a whole local assembly with the whole global graph. -/
def wordToOmega (axis : Child b) (w : Word (Child b)) :
    OmegaNode axis.idx :=
  omegaNode axis (descend axis (Node.spine TreeZ.zeroZ) w)

theorem wordToOmega_cons (axis : Child b) (c : Child b)
    (w : Word (Child b)) :
    wordToOmega axis (c :: w) =
      omegaStep axis.idx (wordToOmega axis w) c.idx := by
  change omegaNode axis (step axis
      (descend axis (Node.spine TreeZ.zeroZ) w) c) =
    omegaStep axis.idx
      (omegaNode axis (descend axis (Node.spine TreeZ.zeroZ) w)) c.idx
  exact omegaNode_step axis _ c

theorem wordToOmega_injective (axis : Child b) :
    Function.Injective (wordToOmega axis) := by
  intro u v h
  apply descend_injective axis (Node.spine TreeZ.zeroZ)
  exact omegaNode_injective axis h

theorem wordToOmega_in_finiteSlice (axis : Child b)
    (w : Word (Child b)) : InFiniteSlice axis (wordToOmega axis w) :=
  ⟨descend axis (Node.spine TreeZ.zeroZ) w, rfl⟩

/-- The full one-step *ambient* edge relations, not an assumed graph
isomorphism of LocalStar and Ω. -/
def wordEdge (p q : Word (Child b)) : Prop :=
  ∃ c : Child b, q = c :: p

def omegaEdge (axis : Child b)
    (v w : OmegaNode axis.idx) : Prop :=
  ∃ k : TreeN, omegaStep axis.idx v k = w

/-- The chosen forward word cone is an induced subgraph of the ambient
Ω-graph: every Ω-edge between two word images comes from one local letter. -/
theorem wordOmega_edge_iff (axis : Child b)
    (p q : Word (Child b)) :
    wordEdge p q ↔
      omegaEdge axis (wordToOmega axis p) (wordToOmega axis q) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h
    cases hc
    exact ⟨c.idx, (wordToOmega_cons axis c p).symm⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    have hb : TreeN.PathLT k b :=
      finiteSlice_edge_label_bounded axis
        (wordToOmega axis p) (wordToOmega axis q) k
        (wordToOmega_in_finiteSlice axis q) hk
    let c : Child b := ⟨k, hb⟩
    have he : wordToOmega axis q = wordToOmega axis (c :: p) := by
      rw [wordToOmega_cons]
      exact hk.symm
    exact ⟨c, wordToOmega_injective axis he⟩

/-- A concrete forward graph map is derived (not postulated), but no
inverse map or equivalence of the whole trees is claimed. -/
def wordOmegaForwardMap (axis : Child b) :
    ForwardGraphMap (Word (Child b)) (OmegaNode axis.idx)
      wordEdge (omegaEdge axis) := by
  refine ⟨wordToOmega axis, ?_⟩
  intro p q h
  exact (wordOmega_edge_iff axis p q).mp h

/-- The image of each finite local word-subtree lies inside the finite
slice; vertex selection is still supplied by the local FTree data. -/
def finiteTreeVertexImage (axis : Child b) (T : LocalStar.FTree b)
    (v : OmegaNode axis.idx) : Prop :=
  ∃ w : Word (Child b), ListOps.InL w T.verts ∧ wordToOmega axis w = v

theorem finiteTreeVertexImage_in_slice (axis : Child b)
    (T : LocalStar.FTree b) (v : OmegaNode axis.idx)
    (h : finiteTreeVertexImage axis T v) : InFiniteSlice axis v := by
  obtain ⟨w, _, hw⟩ := h
  rw [← hw]
  exact wordToOmega_in_finiteSlice axis w

/-- Actual primitive edges of a finite local subtree map to Ω-edges.
This proves no identification of local Schur/DtN response matrices. -/
theorem finiteTreeEdge_to_omegaEdge (axis : Child b)
    (T : LocalStar.FTree b) (e : Word.Edge (Child b))
    (_he : ListOps.InL e T.edges) :
    omegaEdge axis (wordToOmega axis e.parent) (wordToOmega axis e.child) := by
  apply (wordOmega_edge_iff axis e.parent e.child).mp
  exact ⟨e.sym, e.incid⟩

end LocalGlobalBridge
