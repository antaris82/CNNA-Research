import Rootless_Global.G0j9FiniteCutSuperposition

open CSR CRing TField TOField ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

theorem potential_eq_of_anchor_and_edges (T : FTree b)
    (U V : Word (Child b) → QStar)
    (hanchor : U T.anchor = V T.anchor)
    (hedges : ∀ e, InL e T.edges → dE e U = dE e V) :
    ∀ w, InL w T.verts → U w = V w := by
  intro w
  induction w with
  | nil =>
      intro hw
      have ha : T.anchor = [] := eq_nil_of_isDesc_nil (T.desc [] hw)
      rw [ha] at hanchor
      exact hanchor
  | cons c p ih =>
      intro hw
      match decEq (c :: p) T.anchor with
      | isTrue hEq =>
          rw [hEq]
          exact hanchor
      | isFalse hne =>
          have hp : InL p T.verts := T.closed c p hw hne
          have he : InL (Word.edgeTo p c) T.edges :=
            (mem_edges_iff T _).mpr ⟨hp, hw⟩
          have hd := hedges (Word.edgeTo p c) he
          change U (c :: p) + -U p = V (c :: p) + -V p at hd
          rw [ih hp] at hd
          exact CRing.add_right_cancel hd

end FTree

namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

private theorem omegaMapFst_pairs {α β : Type}
    (f : α → β) (g : α → QStar) (L : List α) :
    mapL Prod.fst (mapL (fun x => (f x, g x)) L) = mapL f L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      change f x :: mapL Prod.fst (mapL (fun y => (f y, g y)) xs) =
        f x :: mapL f xs
      exact congrArg (List.cons (f x)) ih

def omegaChartCutData
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun e : Word.Edge (Child b) =>
    (omegaChartOrientedEdge C e,
      FTree.dE e (FTree.harm T C.terminals.memB f))) T.edges

theorem omegaChartCutData_edges
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) :
    mapL Prod.fst (omegaChartCutData C T f) =
      mapL (omegaChartOrientedEdge C) T.edges := by
  unfold omegaChartCutData
  exact omegaMapFst_pairs (omegaChartOrientedEdge C)
    (fun e => FTree.dE e (FTree.harm T C.terminals.memB f)) T.edges

theorem omegaChartCutData_nodup
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) :
    NodupL (mapL Prod.fst (omegaChartCutData C T f)) := by
  rw [omegaChartCutData_edges]
  exact omegaChartOrientedEdges_nodup C T

def omegaChartCutRaw
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum 𝟘 (omegaChartCutData C T f)

def omegaChartCutPotential
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaAddConstant TreeN.zero (omegaChartCutRaw C T f)
    (FTree.harm T C.terminals.memB f T.anchor +
      -omegaChartCutRaw C T f (omegaChartVertex C T.anchor))

theorem omegaChartCutPotential_anchor
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) :
    omegaChartCutPotential C T f (omegaChartVertex C T.anchor) =
      FTree.harm T C.terminals.memB f T.anchor := by
  unfold omegaChartCutPotential omegaAddConstant
  change omegaChartCutRaw C T f (omegaChartVertex C T.anchor) +
      (FTree.harm T C.terminals.memB f T.anchor +
        -omegaChartCutRaw C T f (omegaChartVertex C T.anchor)) =
      FTree.harm T C.terminals.memB f T.anchor
  rw [add_left_comm, add_neg_cancel, add_zero]

theorem omegaChartCutPotential_noExterior
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges)) :
    omegaEdgeDrop TreeN.zero (omegaChartCutPotential C T f) e = 𝟘 := by
  unfold omegaChartCutPotential
  rw [omegaEdgeDrop_addConstant]
  change omegaEdgeDrop TreeN.zero
    (omegaFiniteCutSum 𝟘 (omegaChartCutData C T f)) e = 𝟘
  apply omegaFiniteCutSum_noExterior
  intro hm
  rw [omegaChartCutData_edges C T f] at hm
  exact he hm

theorem omegaChartCutPotential_drop_on_edge
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar)
    (e : Word.Edge (Child b)) (he : InL e T.edges) :
    omegaEdgeDrop TreeN.zero (omegaChartCutPotential C T f)
      (omegaChartOrientedEdge C e) =
      -FTree.dE e (FTree.harm T C.terminals.memB f) := by
  have hconst : omegaEdgeDrop TreeN.zero (omegaChartCutPotential C T f)
      (omegaChartOrientedEdge C e) =
      omegaEdgeDrop TreeN.zero (omegaChartCutRaw C T f)
        (omegaChartOrientedEdge C e) := by
    unfold omegaChartCutPotential
    exact omegaEdgeDrop_addConstant TreeN.zero
      (omegaChartCutRaw C T f)
      (FTree.harm T C.terminals.memB f T.anchor +
        -omegaChartCutRaw C T f (omegaChartVertex C T.anchor))
      (omegaChartOrientedEdge C e)
  have hcut : omegaEdgeDrop TreeN.zero (omegaChartCutRaw C T f)
      (omegaChartOrientedEdge C e) =
      -FTree.dE e (FTree.harm T C.terminals.memB f) := by
    change omegaEdgeDrop TreeN.zero
        (omegaFiniteCutSum 𝟘 (omegaChartCutData C T f))
          (omegaChartOrientedEdge C e) =
        -FTree.dE e (FTree.harm T C.terminals.memB f)
    apply omegaFiniteCutSum_drop_unique 𝟘 (omegaChartCutData C T f)
      (omegaChartCutData_nodup C T f)
    unfold omegaChartCutData
    exact inL_mapL (fun d : Word.Edge (Child b) =>
      (omegaChartOrientedEdge C d,
        FTree.dE d (FTree.harm T C.terminals.memB f))) he
  exact hconst.trans hcut

private theorem omegaChartOrientedEdge_drop_neg_dE
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (U : OmegaNode TreeN.zero → QStar)
    (e : Word.Edge (Child b)) :
    omegaEdgeDrop TreeN.zero U (omegaChartOrientedEdge C e) =
      -FTree.dE e (fun w => U (omegaChartVertex C w)) := by
  have hstep : omegaStep TreeN.zero (omegaChartOrientedEdge C e).1
      (omegaChartOrientedEdge C e).2 = omegaChartVertex C e.child :=
    omegaChartOrientedEdge_child C e
  unfold omegaEdgeDrop omegaOutFlux FTree.dE
  rw [hstep]
  change U (omegaChartVertex C e.parent) +
      -U (omegaChartVertex C e.child) =
    -(U (omegaChartVertex C e.child) +
      -U (omegaChartVertex C e.parent))
  exact (neg_sub_eq (U (omegaChartVertex C e.child))
    (U (omegaChartVertex C e.parent))).symm

theorem omegaChartCutPotential_agrees
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) :
    ∀ w, InL w T.verts →
      omegaChartCutPotential C T f (omegaChartVertex C w) =
        FTree.harm T C.terminals.memB f w := by
  apply FTree.potential_eq_of_anchor_and_edges T
    (fun w => omegaChartCutPotential C T f (omegaChartVertex C w))
    (FTree.harm T C.terminals.memB f)
  · exact omegaChartCutPotential_anchor C T f
  · intro e he
    have h := omegaChartCutPotential_drop_on_edge C T f e he
    rw [omegaChartOrientedEdge_drop_neg_dE C (omegaChartCutPotential C T f) e] at h
    have hn := congrArg (fun x : QStar => -x) h
    rw [neg_neg, neg_neg] at hn
    exact hn

theorem omegaChartCutPotential_finiteGradient
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) :
    omegaFiniteGradient TreeN.zero (omegaChartCutPotential C T f) :=
  ⟨mapL (omegaChartOrientedEdge C) T.edges,
    omegaChartCutPotential_noExterior C T f⟩

theorem omegaChartCutPotential_boundedEnergy
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) (T : FTree b)
    (f : Word (Child b) → QStar) :
    omegaBoundedEnergy TreeN.zero (omegaChartCutPotential C T f) :=
  omegaFiniteGradient_boundedEnergy TreeN.zero
    (omegaChartCutPotential C T f)
    (omegaChartCutPotential_finiteGradient C T f)

def omegaChartCutCertificate
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar) :
    OmegaChartOuterCertificate C (FTree.hull C.terminals) f where
  global := omegaChartCutPotential C (FTree.hull C.terminals) f
  terminalCover := by
    intro w hw
    exact FTree.hull_contains C.terminals hw
  agrees := omegaChartCutPotential_agrees C (FTree.hull C.terminals) f
  noExteriorDrop := omegaChartCutPotential_noExterior C (FTree.hull C.terminals) f

theorem omegaChartCutCertificate_global_minimal
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar)
    (V : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hTrace : ∀ w, InL w C.terminals.list →
      V (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound TreeN.zero V M) :
    omegaEnergyBound TreeN.zero (omegaChartCutCertificate C f).global
        (FTree.energyT (FTree.hull C.terminals)
          (FTree.harm (FTree.hull C.terminals) C.terminals.memB f)) ∧
      FTree.energyT (FTree.hull C.terminals)
          (FTree.harm (FTree.hull C.terminals) C.terminals.memB f) ≤ M := by
  apply omegaChartOuterCertificate_global_minimal C
    (FTree.hull C.terminals) f (omegaChartCutCertificate C f) V M
  · intro w _ hw
    exact hTrace w (FTree.terminal_mem_list hw)
  · exact hBound

theorem omegaChartGlobalFree_exists_unique
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      ((∀ w, InL w C.terminals.list →
        U (omegaChartVertex C w) = f w) ∧
       omegaEnergyBound TreeN.zero U
         (FTree.energyT (FTree.hull C.terminals)
           (FTree.harm (FTree.hull C.terminals) C.terminals.memB f))) ∧
      ∀ V : OmegaNode TreeN.zero → QStar,
        ((∀ w, InL w C.terminals.list →
          V (omegaChartVertex C w) = f w) ∧
         omegaEnergyBound TreeN.zero V
           (FTree.energyT (FTree.hull C.terminals)
             (FTree.harm (FTree.hull C.terminals) C.terminals.memB f))) →
        V = U := by
  let X := omegaChartCutCertificate C f
  have ht : ∀ w, InL w C.terminals.list →
      X.global (omegaChartVertex C w) = f w :=
    omegaChartOuterCertificate_terminal_values C (FTree.hull C.terminals) f X
  have hb : omegaEnergyBound TreeN.zero X.global
      (FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB f)) :=
    omegaChartOuterCertificate_energyBound C (FTree.hull C.terminals) f X
  refine ⟨X.global, ⟨ht, hb⟩, ?_⟩
  intro V hV
  obtain ⟨htV, hbV⟩ := hV
  funext u
  exact (omegaChartHull_optimal_unique_zero C f V X.global htV hbV ht hb u)

end Rootless
end LocalStar
