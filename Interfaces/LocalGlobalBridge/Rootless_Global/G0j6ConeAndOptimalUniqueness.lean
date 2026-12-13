import Rootless_Global.G0j5OptimalExteriorRigidity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCone_step_iff_or_root (axis : TreeN)
    (root v : OmegaNode axis) (c : TreeN) :
    OmegaInCone axis root (omegaStep axis v c) ↔
      OmegaInCone axis root v ∨ omegaStep axis v c = root := by
  constructor
  · exact omega_inCone_step_back_or_root axis root v c
  · intro h
    cases h with
    | inl hv => exact omega_inCone_step axis root v c hv
    | inr he =>
        rw [he]
        exact ⟨[], rfl⟩

theorem omegaCone_entry_is_root (axis : TreeN)
    (root v : OmegaNode axis) (c : TreeN)
    (hout : ¬ OmegaInCone axis root v)
    (hin : OmegaInCone axis root (omegaStep axis v c)) :
    omegaStep axis v c = root := by
  cases (omegaCone_step_iff_or_root axis root v c).mp hin with
  | inl hv => exact (hout hv).elim
  | inr h => exact h

end Rootless

namespace FTree

variable {b : TreeN}

theorem harm_energy_eq_unique (T : FTree b)
    {B : Word (Child b) → Bool} (hB : T.BNonempty B)
    (f U : Word (Child b) → QStar)
    (hTrace : ∀ w, InL w T.verts → B w = true → U w = f w)
    (hEq : energyT T U = energyT T (harm T B f)) :
    ∀ w, InL w T.verts → U w = harm T B f w := by
  have hs := harm_spec T hB f
  have hcross : ebilT T (harm T B f)
      (fun y => U y + -harm T B f y) = 𝟘 := by
    rw [ebilT_comm, ← green]
    refine sumL_eq_zero fun x hx => ?_
    cases hb : B x with
    | true =>
        show (U x + -harm T B f x) * actT T (harm T B f) x = 𝟘
        rw [hTrace x hx hb, hs.1 x hx hb, add_neg_cancel, zero_mul]
    | false => exact (congrArg _ (hs.2 x hx hb)).trans (mul_zero _)
  have k : ∀ a u : QStar, a + (u + -a) = u := fun a u => by
    rw [add_left_comm, add_neg_cancel, add_zero]
  have e : energyT T U = energyT T
      (fun y => harm T B f y + (U y + -harm T B f y)) :=
    sumL_congr fun ed _ => by
      have hd : dE ed (fun y => harm T B f y + (U y + -harm T B f y)) =
          dE ed U := by
        show harm T B f ed.child + (U ed.child + -harm T B f ed.child) +
          -(harm T B f ed.parent + (U ed.parent + -harm T B f ed.parent)) =
            U ed.child + -U ed.parent
        rw [k, k]
      show dE ed U * dE ed U =
        dE ed (fun y => harm T B f y + (U y + -harm T B f y)) *
          dE ed (fun y => harm T B f y + (U y + -harm T B f y))
      rw [hd]
  have hpyth : energyT T U = energyT T (harm T B f) +
      energyT T (fun y => U y + -harm T B f y) := by
    rw [e, energyT_add, hcross, mul_zero, add_zero]
  have hzero : energyT T (fun y => U y + -harm T B f y) = 𝟘 := by
    apply CRing.add_left_cancel (a := energyT T (harm T B f))
    calc
      energyT T (harm T B f) +
          energyT T (fun y => U y + -harm T B f y) =
          energyT T U := hpyth.symm
      _ = energyT T (harm T B f) := hEq
      _ = energyT T (harm T B f) + 𝟘 := (CSR.add_zero _).symm
  obtain ⟨g, hg, hgB⟩ := hB
  intro w hw
  have hd : (U w + -harm T B f w) =
      (U g + -harm T B f g) := eq_of_energy_zero T hzero hw hg
  have hg0 : U g + -harm T B f g = 𝟘 := by
    rw [hTrace g hg hgB, hs.1 g hg hgB, add_neg_cancel]
  exact eq_of_add_neg_eq_zero (hd.trans hg0)

end FTree

namespace Rootless

variable {b : TreeN} {axis : Child b}

theorem omegaChart_optimal_agrees
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar)
    (hTrace : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (w : Word (Child b)) (hw : InL w T.verts) :
    U (omegaChartVertex C w) = FTree.harm T C.terminals.memB f w := by
  have hmin := FTree.harm_energy_min T hB f
    (fun y => U (omegaChartVertex C y)) hTrace
  have hmax := omegaChartEnergy_le_global_bound C T U _ hBound
  have heq : FTree.energyT T (fun y => U (omegaChartVertex C y)) =
      FTree.energyT T (FTree.harm T C.terminals.memB f) :=
    TOField.le_antisymm hmax hmin
  exact FTree.harm_energy_eq_unique T hB f
    (fun y => U (omegaChartVertex C y)) hTrace heq w hw

theorem omegaChart_optimal_drops_equal
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U V : OmegaNode axis.idx → QStar)
    (hTraceU : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBoundU : omegaEnergyBound axis.idx U
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (hTraceV : ∀ w, InL w T.verts → C.terminals.memB w = true →
      V (omegaChartVertex C w) = f w)
    (hBoundV : omegaEnergyBound axis.idx V
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (e : OmegaOrientedEdge axis.idx) :
    omegaEdgeDrop axis.idx U e = omegaEdgeDrop axis.idx V e := by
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
      change U (omegaChartVertex C d.parent) +
          -U (omegaChartVertex C d.child) =
        V (omegaChartVertex C d.parent) +
          -V (omegaChartVertex C d.child)
      rw [omegaChart_optimal_agrees C T hB f U hTraceU hBoundU d.parent hp,
        omegaChart_optimal_agrees C T hB f U hTraceU hBoundU d.child hc,
        omegaChart_optimal_agrees C T hB f V hTraceV hBoundV d.parent hp,
        omegaChart_optimal_agrees C T hB f V hTraceV hBoundV d.child hc]
  | false =>
      have he : ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges) :=
        (memB_false_iff _ _).mp hm
      rw [omegaChart_optimal_noExteriorDrop C T hB f U hTraceU hBoundU e he,
        omegaChart_optimal_noExteriorDrop C T hB f V hTraceV hBoundV e he]

theorem omegaChart_optimal_unique_reachable
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U V : OmegaNode axis.idx → QStar)
    (hTraceU : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBoundU : omegaEnergyBound axis.idx U
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (hTraceV : ∀ w, InL w T.verts → C.terminals.memB w = true →
      V (omegaChartVertex C w) = f w)
    (hBoundV : omegaEnergyBound axis.idx V
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (v : OmegaNode axis.idx)
    (hr : OmegaReach axis.idx (omegaChartVertex C T.anchor) v) :
    U v = V v := by
  have hbase : U (omegaChartVertex C T.anchor) =
      V (omegaChartVertex C T.anchor) :=
    (omegaChart_optimal_agrees C T hB f U hTraceU hBoundU
      T.anchor T.anchor_mem).trans
    (omegaChart_optimal_agrees C T hB f V hTraceV hBoundV
      T.anchor T.anchor_mem).symm
  exact omegaEqualOnReach axis.idx U V
    (omegaChart_optimal_drops_equal C T hB f U V hTraceU hBoundU
      hTraceV hBoundV) hr hbase

theorem omegaChart_optimal_unique_zero
    {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U V : OmegaNode TreeN.zero → QStar)
    (hTraceU : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBoundU : omegaEnergyBound TreeN.zero U
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (hTraceV : ∀ w, InL w T.verts → C.terminals.memB w = true →
      V (omegaChartVertex C w) = f w)
    (hBoundV : omegaEnergyBound TreeN.zero V
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (v : OmegaNode TreeN.zero) : U v = V v :=
  omegaChart_optimal_unique_reachable C T hB f U V hTraceU hBoundU
    hTraceV hBoundV v (omega_primitive_connected (omegaChartVertex C T.anchor) v)

theorem omegaChartHull_optimal_unique_zero
    {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar)
    (U V : OmegaNode TreeN.zero → QStar)
    (hTraceU : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w)
    (hBoundU : omegaEnergyBound TreeN.zero U
      (FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB f)))
    (hTraceV : ∀ w, InL w C.terminals.list →
      V (omegaChartVertex C w) = f w)
    (hBoundV : omegaEnergyBound TreeN.zero V
      (FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB f)))
    (v : OmegaNode TreeN.zero) : U v = V v := by
  apply omegaChart_optimal_unique_zero C (FTree.hull C.terminals)
    (FTree.hull_bnonempty C.terminals) f U V
  · intro w _ hw
    exact hTraceU w (FTree.terminal_mem_list hw)
  · exact hBoundU
  · intro w _ hw
    exact hTraceV w (FTree.terminal_mem_list hw)
  · exact hBoundV

end Rootless
end LocalStar
