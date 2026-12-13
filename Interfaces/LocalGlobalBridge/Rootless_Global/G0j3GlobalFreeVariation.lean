import Rootless_Global.G0j2GlobalEnergyCore
import Rootless_Global.G0j1ArityInfinityGate
import Rootless_Global.G0cFiniteResponseCharts

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

def omegaChartOrientedEdge (C : OmegaFiniteResponseChart b axis)
    (e : Word.Edge (Child b)) : OmegaOrientedEdge axis.idx :=
  (omegaChartVertex C e.parent, e.sym.idx)

theorem omegaChartOrientedEdge_injective
    (C : OmegaFiniteResponseChart b axis) :
    Function.Injective (omegaChartOrientedEdge C) := by
  intro e f h
  apply Word.Edge.ext
  · exact omegaChartVertex_injective C (congrArg Prod.fst h)
  · exact Child.ext (congrArg Prod.snd h)

theorem omegaChartOrientedEdge_child
    (C : OmegaFiniteResponseChart b axis) (e : Word.Edge (Child b)) :
    omegaStep axis.idx (omegaChartOrientedEdge C e).1
        (omegaChartOrientedEdge C e).2 = omegaChartVertex C e.child := by
  change omegaStep axis.idx (omegaChartVertex C e.parent) e.sym.idx =
    omegaChartVertex C e.child
  rw [e.incid]
  exact (omegaChartVertex_edge C e.parent e.sym).symm

theorem omegaChartOrientedEdge_cost
    (C : OmegaFiniteResponseChart b axis) (U : OmegaNode axis.idx → QStar)
    (e : Word.Edge (Child b)) :
    omegaEdgeCost axis.idx U (omegaChartOrientedEdge C e) =
      FTree.dE e (fun w => U (omegaChartVertex C w)) *
        FTree.dE e (fun w => U (omegaChartVertex C w)) := by
  unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
  rw [omegaChartOrientedEdge_child C e]
  change
    (U (omegaChartVertex C e.parent) + -U (omegaChartVertex C e.child)) *
        (U (omegaChartVertex C e.parent) + -U (omegaChartVertex C e.child)) =
      (U (omegaChartVertex C e.child) + -U (omegaChartVertex C e.parent)) *
        (U (omegaChartVertex C e.child) + -U (omegaChartVertex C e.parent))
  have hd :
      U (omegaChartVertex C e.parent) + -U (omegaChartVertex C e.child) =
        -(U (omegaChartVertex C e.child) + -U (omegaChartVertex C e.parent)) :=
    (neg_sub_eq (U (omegaChartVertex C e.child))
      (U (omegaChartVertex C e.parent))).symm
  exact (congrArg (fun x : QStar => x * x) hd).trans (neg_mul_neg _ _)

theorem omegaChartOrientedEdges_nodup
    (C : OmegaFiniteResponseChart b axis) (T : FTree b) :
    NodupL (mapL (omegaChartOrientedEdge C) T.edges) :=
  nodup_mapL_inj (omegaChartOrientedEdge C)
    (fun _ _ h => omegaChartOrientedEdge_injective C h)
    T.edges (FTree.edges_nodup T)

theorem omegaChartEnergy_eq
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (U : OmegaNode axis.idx → QStar) :
    omegaEnergyOn axis.idx U (mapL (omegaChartOrientedEdge C) T.edges) =
      FTree.energyT T (fun w => U (omegaChartVertex C w)) := by
  unfold omegaEnergyOn FTree.energyT FTree.ebilT
  rw [Ground.sumL_mapL]
  exact sumL_congr (fun e _ => omegaChartOrientedEdge_cost C U e)

theorem omegaChartEnergy_le_global_bound
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (U : OmegaNode axis.idx → QStar) (M : QStar)
    (h : omegaEnergyBound axis.idx U M) :
    FTree.energyT T (fun w => U (omegaChartVertex C w)) ≤ M := by
  rw [← omegaChartEnergy_eq C T U]
  exact h (mapL (omegaChartOrientedEdge C) T.edges)
    (omegaChartOrientedEdges_nodup C T)

theorem omegaChartHarm_le_global_bound
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U M) :
    FTree.energyT T (FTree.harm T C.terminals.memB f) ≤ M :=
  le_trans (FTree.harm_energy_min T hB f
    (fun w => U (omegaChartVertex C w)) hTrace)
    (omegaChartEnergy_le_global_bound C T U M hBound)

structure OmegaChartOuterCertificate
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar) where
  global : OmegaNode axis.idx → QStar
  terminalCover : ∀ w, InL w C.terminals.list → InL w T.verts
  agrees : ∀ w, InL w T.verts →
    global (omegaChartVertex C w) = FTree.harm T C.terminals.memB f w
  noExteriorDrop : ∀ e, ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges) →
    omegaEdgeDrop axis.idx global e = 𝟘

theorem omegaChartOuterCertificate_terminal_values
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X : OmegaChartOuterCertificate C T f)
    (w : Word (Child b)) (hw : InL w C.terminals.list) :
    X.global (omegaChartVertex C w) = f w := by
  have hB : T.BNonempty C.terminals.memB := by
    obtain ⟨z, hz⟩ := C.terminals.nonempty
    exact ⟨z, X.terminalCover z hz, memB_true hz⟩
  exact (X.agrees w (X.terminalCover w hw)).trans
    ((FTree.harm_spec T hB f).1 w (X.terminalCover w hw) (memB_true hw))

theorem omegaChartOuterCertificate_finiteGradient
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X : OmegaChartOuterCertificate C T f) :
    omegaFiniteGradient axis.idx X.global :=
  ⟨mapL (omegaChartOrientedEdge C) T.edges, X.noExteriorDrop⟩

theorem omegaChartOuterCertificate_energy_eq
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X : OmegaChartOuterCertificate C T f) :
    omegaEnergyOn axis.idx X.global
        (mapL (omegaChartOrientedEdge C) T.edges) =
      FTree.energyT T (FTree.harm T C.terminals.memB f) := by
  calc
    omegaEnergyOn axis.idx X.global
        (mapL (omegaChartOrientedEdge C) T.edges) =
      FTree.energyT T (fun w => X.global (omegaChartVertex C w)) :=
        omegaChartEnergy_eq C T X.global
    _ = FTree.energyT T (FTree.harm T C.terminals.memB f) :=
      FTree.energyT_congr_fun T X.agrees

theorem omegaChartOuterCertificate_energyBound
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X : OmegaChartOuterCertificate C T f) :
    omegaEnergyBound axis.idx X.global
      (FTree.energyT T (FTree.harm T C.terminals.memB f)) := by
  intro F hF
  have hz : ∀ e, ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges) →
      omegaEdgeCost axis.idx X.global e = 𝟘 := by
    intro e he
    unfold omegaEdgeCost
    rw [X.noExteriorDrop e he]
    exact zero_mul _
  have hle := omegaSupportedSum_le
    (mapL (omegaChartOrientedEdge C) T.edges) F
    (omegaChartOrientedEdges_nodup C T) hF
    (omegaEdgeCost axis.idx X.global)
    (fun e => mul_self_nonneg _) hz
  change omegaEnergyOn axis.idx X.global F ≤
    sumL (mapL (omegaChartOrientedEdge C) T.edges)
      (omegaEdgeCost axis.idx X.global) at hle
  rw [← omegaChartOuterCertificate_energy_eq C T f X]
  exact hle

theorem omegaChartOuterCertificate_boundedEnergy
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X : OmegaChartOuterCertificate C T f) :
    omegaBoundedEnergy axis.idx X.global :=
  ⟨FTree.energyT T (FTree.harm T C.terminals.memB f),
    omegaChartOuterCertificate_energyBound C T f X⟩

theorem omegaChartOuterCertificate_global_minimal
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (f : Word (Child b) → QStar)
    (X : OmegaChartOuterCertificate C T f)
    (V : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w T.verts → C.terminals.memB w = true →
      V (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx V M) :
    omegaEnergyBound axis.idx X.global
      (FTree.energyT T (FTree.harm T C.terminals.memB f)) ∧
      FTree.energyT T (FTree.harm T C.terminals.memB f) ≤ M := by
  have hB : T.BNonempty C.terminals.memB := by
    obtain ⟨w, hw⟩ := C.terminals.nonempty
    exact ⟨w, X.terminalCover w hw, memB_true hw⟩
  exact ⟨omegaChartOuterCertificate_energyBound C T f X,
    omegaChartHarm_le_global_bound C T hB f V M hTrace hBound⟩

theorem omegaZeroEnergy_global_constant (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaEnergyBound TreeN.zero U 𝟘)
    (v : OmegaNode TreeN.zero) :
    U v = U (OmegaNode.spine TreeZ.zeroZ) :=
  omegaEnergyBound_zero_reachable TreeN.zero U hU (omega_reaches_origin v)

theorem omegaZeroEnergy_unique_at_terminal (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaEnergyBound TreeN.zero U 𝟘)
    (v₀ : OmegaNode TreeN.zero) (a : QStar)
    (hv₀ : U v₀ = a) (v : OmegaNode TreeN.zero) : U v = a :=
  (omegaEnergyBound_zero_reachable TreeN.zero U hU
    (omega_primitive_connected v v₀)).trans hv₀

theorem omegaChartHullHarm_le_global_bound
    (C : OmegaFiniteResponseChart b axis)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U M) :
    FTree.energyT (FTree.hull C.terminals)
      (FTree.harm (FTree.hull C.terminals) C.terminals.memB f) ≤ M := by
  apply omegaChartHarm_le_global_bound C (FTree.hull C.terminals)
    (FTree.hull_bnonempty C.terminals) f U M
  · intro w _ hb
    exact hTrace w (FTree.terminal_mem_list hb)
  · exact hBound

theorem omegaChartHull_energy_eq_dtn
    (C : OmegaFiniteResponseChart b axis)
    (f : Word (Child b) → QStar) :
    FTree.energyT (FTree.hull C.terminals)
      (FTree.harm (FTree.hull C.terminals) C.terminals.memB f) =
    sumL (FTree.hull C.terminals).verts
      (fun w => ind (C.terminals.memB w) *
        (f w * FTree.dtn (FTree.hull C.terminals) C.terminals.memB f w)) :=
  (FTree.dtn_energy (FTree.hull C.terminals)
    (FTree.hull_bnonempty C.terminals) f).symm

theorem omegaChartHull_dtn_le_global_bound
    (C : OmegaFiniteResponseChart b axis)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U M) :
    sumL (FTree.hull C.terminals).verts
      (fun w => ind (C.terminals.memB w) *
        (f w * FTree.dtn (FTree.hull C.terminals) C.terminals.memB f w)) ≤ M := by
  rw [← omegaChartHull_energy_eq_dtn C f]
  exact omegaChartHullHarm_le_global_bound C f U M hTrace hBound

def omegaConstantHullCertificate
    (C : OmegaFiniteResponseChart b axis) (a : QStar) :
    OmegaChartOuterCertificate C (FTree.hull C.terminals) (fun _ => a) where
  global := fun _ => a
  terminalCover := by
    intro w hw
    exact FTree.hull_contains C.terminals hw
  agrees := by
    intro w hw
    exact (FTree.harm_const (FTree.hull C.terminals)
      (FTree.hull_bnonempty C.terminals) (f := fun _ => a) (t := a)
      (fun _ _ _ => rfl) w hw).symm
  noExteriorDrop := by
    intro e _
    exact omegaEdgeDrop_const axis.idx a e

theorem omegaConstantHullCertificate_energyBound
    (C : OmegaFiniteResponseChart b axis) (a : QStar) :
    omegaEnergyBound axis.idx
      (omegaConstantHullCertificate C a).global
      (FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB
          (fun _ => a))) :=
  omegaChartOuterCertificate_energyBound C (FTree.hull C.terminals)
    (fun _ => a) (omegaConstantHullCertificate C a)

theorem omegaConstant_global_free_minimal (a : QStar) :
    omegaEnergyBound TreeN.zero (fun _ => a) 𝟘 ∧
      (∀ U : OmegaNode TreeN.zero → QStar, ∀ M : QStar,
        omegaEnergyBound TreeN.zero U M → 𝟘 ≤ M) := by
  constructor
  · intro F _
    rw [omegaEnergyOn_const TreeN.zero a F]
    exact TOField.le_refl _
  · intro U M h
    exact omegaEnergyBound_nonneg TreeN.zero U M h

end Rootless
end LocalStar
