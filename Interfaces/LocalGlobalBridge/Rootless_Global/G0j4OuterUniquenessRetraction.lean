import Rootless_Global.G0j3GlobalFreeVariation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

theorem omegaEqualAtStep_iff (axis : TreeN)
    (U V : OmegaNode axis → QStar)
    (v : OmegaNode axis) (c : TreeN)
    (hd : omegaEdgeDrop axis U (v, c) = omegaEdgeDrop axis V (v, c)) :
    (U v = V v ↔ U (omegaStep axis v c) = V (omegaStep axis v c)) := by
  change U v + -U (omegaStep axis v c) =
    V v + -V (omegaStep axis v c) at hd
  constructor
  · intro hv
    rw [hv] at hd
    have hn : -U (omegaStep axis v c) = -V (omegaStep axis v c) :=
      CRing.add_left_cancel hd
    have he := congrArg (fun x : QStar => -x) hn
    rw [neg_neg, neg_neg] at he
    exact he
  · intro hc
    rw [hc] at hd
    exact CRing.add_right_cancel hd

theorem omegaEqualOnReach (axis : TreeN)
    (U V : OmegaNode axis → QStar)
    (hdrop : ∀ e : OmegaOrientedEdge axis,
      omegaEdgeDrop axis U e = omegaEdgeDrop axis V e)
    {u v : OmegaNode axis} (hr : OmegaReach axis u v)
    (hu : U u = V u) : U v = V v := by
  have hcompat : ∀ {x y : OmegaNode axis}, OmegaReach axis x y →
      (U x = V x ↔ U y = V y) := by
    intro x y h
    induction h with
    | refl w => exact Iff.rfl
    | forward w c => exact omegaEqualAtStep_iff axis U V w c (hdrop (w, c))
    | reverse _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hcompat hr).mp hu

theorem omegaChartOuterCertificate_drops_equal
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X Y : OmegaChartOuterCertificate C T f)
    (e : OmegaOrientedEdge axis.idx) :
    omegaEdgeDrop axis.idx X.global e = omegaEdgeDrop axis.idx Y.global e := by
  cases hm : memB e (mapL (omegaChartOrientedEdge C) T.edges) with
  | true =>
    have he : InL e (mapL (omegaChartOrientedEdge C) T.edges) :=
      (memB_iff _ _).mp hm
    obtain ⟨d, hd, hEq⟩ := inL_mapL_inv he
    have hp : InL d.parent T.verts := FTree.edge_parent_mem hd
    have hc : InL d.child T.verts := FTree.edge_child_mem hd
    rw [hEq]
    unfold omegaEdgeDrop omegaOutFlux
    rw [omegaChartOrientedEdge_child C d]
    change X.global (omegaChartVertex C d.parent) +
        -X.global (omegaChartVertex C d.child) =
      Y.global (omegaChartVertex C d.parent) +
        -Y.global (omegaChartVertex C d.child)
    rw [X.agrees d.parent hp, X.agrees d.child hc,
      Y.agrees d.parent hp, Y.agrees d.child hc]
  | false =>
    have he : ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges) :=
      (memB_false_iff _ _).mp hm
    rw [X.noExteriorDrop e he, Y.noExteriorDrop e he]

theorem omegaChartOuterCertificate_unique_reachable
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X Y : OmegaChartOuterCertificate C T f)
    (v : OmegaNode axis.idx)
    (hr : OmegaReach axis.idx (omegaChartVertex C T.anchor) v) :
    X.global v = Y.global v := by
  have hbase : X.global (omegaChartVertex C T.anchor) =
      Y.global (omegaChartVertex C T.anchor) :=
    (X.agrees T.anchor T.anchor_mem).trans
      (Y.agrees T.anchor T.anchor_mem).symm
  exact omegaEqualOnReach axis.idx X.global Y.global
    (omegaChartOuterCertificate_drops_equal C T f X Y) hr hbase

theorem omegaChartOuterCertificate_unique_zero
    {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X Y : OmegaChartOuterCertificate C T f)
    (v : OmegaNode TreeN.zero) : X.global v = Y.global v :=
  omegaChartOuterCertificate_unique_reachable C T f X Y v
    (omega_primitive_connected (omegaChartVertex C T.anchor) v)

structure OmegaChartHullRetraction (C : OmegaFiniteResponseChart b axis) where
  project : OmegaNode axis.idx → Word (Child b)
  lands : ∀ v, InL (project v) (FTree.hull C.terminals).verts
  fixes : ∀ w, InL w (FTree.hull C.terminals).verts →
    project (omegaChartVertex C w) = w
  collapsesExterior : ∀ e : OmegaOrientedEdge axis.idx,
    ¬ InL e
      (mapL (omegaChartOrientedEdge C) (FTree.hull C.terminals).edges) →
    project e.1 = project (omegaStep axis.idx e.1 e.2)

def omegaCertificateOfHullRetraction
    (C : OmegaFiniteResponseChart b axis)
    (R : OmegaChartHullRetraction C)
    (f : Word (Child b) → QStar) :
    OmegaChartOuterCertificate C (FTree.hull C.terminals) f where
  global := fun v => FTree.harm (FTree.hull C.terminals)
    C.terminals.memB f (R.project v)
  terminalCover := by
    intro w hw
    exact FTree.hull_contains C.terminals hw
  agrees := by
    intro w hw
    change FTree.harm (FTree.hull C.terminals) C.terminals.memB f
      (R.project (omegaChartVertex C w)) =
        FTree.harm (FTree.hull C.terminals) C.terminals.memB f w
    rw [R.fixes w hw]
  noExteriorDrop := by
    intro e he
    unfold omegaEdgeDrop omegaOutFlux
    change FTree.harm (FTree.hull C.terminals) C.terminals.memB f
      (R.project e.1) +
      -(FTree.harm (FTree.hull C.terminals) C.terminals.memB f
        (R.project (omegaStep axis.idx e.1 e.2))) = 𝟘
    rw [← R.collapsesExterior e he]
    exact add_neg_cancel _

theorem omegaCertificateOfHullRetraction_global_minimal
    (C : OmegaFiniteResponseChart b axis)
    (R : OmegaChartHullRetraction C)
    (f : Word (Child b) → QStar)
    (V : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w (FTree.hull C.terminals).verts →
      C.terminals.memB w = true → V (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx V M) :
    omegaEnergyBound axis.idx (omegaCertificateOfHullRetraction C R f).global
      (FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB f)) ∧
    FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB f) ≤ M :=
  omegaChartOuterCertificate_global_minimal C (FTree.hull C.terminals) f
    (omegaCertificateOfHullRetraction C R f) V M hTrace hBound

end Rootless
end LocalStar
