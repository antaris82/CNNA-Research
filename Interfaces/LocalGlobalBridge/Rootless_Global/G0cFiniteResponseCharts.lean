import Rootless_F2.F2b4ResponseTransport
import Rootless_F0_A0.FiniteSubgraphSchurRealization
import LocalStar.AbstractTerminalComplex

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

structure OmegaFiniteResponseChart (b : TreeN) (axis : Child b) where
  origin : TreeZ
  terminals : Ground.Terminals b

def omegaChartVertex (C : OmegaFiniteResponseChart b axis)
    (w : Word (Child b)) : OmegaNode axis.idx :=
  omegaNode axis (descend axis (Node.spine C.origin) w)

def omegaChartResponse (C : OmegaFiniteResponseChart b axis)
    (x y : Word (Child b)) : QStar :=
  FTree.freeResp C.terminals x y

theorem omegaChartVertex_injective (C : OmegaFiniteResponseChart b axis) :
    Function.Injective (omegaChartVertex C) := by
  intro x y h
  exact omegaAddressHull_coordinate_injective axis C.origin h

theorem omegaChartVertex_edge (C : OmegaFiniteResponseChart b axis)
    (w : Word (Child b)) (c : Child b) :
    omegaChartVertex C (c :: w) =
      omegaStep axis.idx (omegaChartVertex C w) c.idx := by
  unfold omegaChartVertex
  exact omegaNode_step axis (descend axis (Node.spine C.origin) w) c

theorem omegaChartResponse_trace (C : OmegaFiniteResponseChart b axis)
    (T : FTree b)
    (hterm : ∀ u, ListOps.InL u C.terminals.list → ListOps.InL u T.verts)
    (x y : Word (Child b)) :
    FTree.dtnMat T C.terminals.memB x y = omegaChartResponse C x y :=
  FTree.dtnMat_eq_freeResp C.terminals hterm x y

theorem omegaChartResponse_two_trees (C : OmegaFiniteResponseChart b axis)
    (T S : FTree b)
    (hT : ∀ u, ListOps.InL u C.terminals.list → ListOps.InL u T.verts)
    (hS : ∀ u, ListOps.InL u C.terminals.list → ListOps.InL u S.verts)
    (x y : Word (Child b)) :
    FTree.dtnMat T C.terminals.memB x y =
      FTree.dtnMat S C.terminals.memB x y :=
  FTree.dtnMat_two_trees C.terminals hT hS x y

theorem omegaChartResponse_enum_independent
    (C D : OmegaFiniteResponseChart b axis)
    (h : ∀ u, ListOps.InL u C.terminals.list ↔
      ListOps.InL u D.terminals.list)
    (x y : Word (Child b)) :
    omegaChartResponse C x y = omegaChartResponse D x y :=
  SComplex.freeResp_enum_indep h x y

def omegaChartSucc (C : OmegaFiniteResponseChart b axis) :
    OmegaFiniteResponseChart (TreeN.succ b) (Child.inclSucc axis) where
  origin := C.origin
  terminals := liftTerminalsSucc C.terminals

theorem omegaChartSucc_vertex (C : OmegaFiniteResponseChart b axis)
    (w : Word (Child b)) :
    omegaChartVertex (omegaChartSucc C) (ArityEmbedding.wordSucc w) =
      omegaChartVertex C w := by
  unfold omegaChartVertex omegaChartSucc
  change omegaNode (Child.inclSucc axis)
      (descend (Child.inclSucc axis) (Node.spine C.origin)
        (ArityEmbedding.wordSucc w)) =
    omegaNode axis (descend axis (Node.spine C.origin) w)
  have hdesc :
      omegaNode (Child.inclSucc axis)
        (descend (Child.inclSucc axis) (Node.spine C.origin)
          (ArityEmbedding.wordSucc w)) =
      omegaNode (Child.inclSucc axis)
        (inclNodeSucc axis (descend axis (Node.spine C.origin) w)) :=
    congrArg (omegaNode (Child.inclSucc axis))
      ((inclNodeSucc_descend axis (Node.spine C.origin) w).symm)
  have hcoherent :
      omegaNode (Child.inclSucc axis)
        (inclNodeSucc axis (descend axis (Node.spine C.origin) w)) =
      omegaNode axis (descend axis (Node.spine C.origin) w) :=
    omegaNode_succ_coherent axis (descend axis (Node.spine C.origin) w)
  exact Eq.trans hdesc hcoherent

theorem omegaChartSucc_response (C : OmegaFiniteResponseChart b axis)
    (x y : Word (Child b)) :
    omegaChartResponse (omegaChartSucc C)
      (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
    omegaChartResponse C x y :=
  freeResp_wordSucc C.terminals x y

end Rootless
end LocalStar

