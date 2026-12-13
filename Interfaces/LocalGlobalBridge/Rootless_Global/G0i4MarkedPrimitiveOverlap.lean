import Rootless_Global.G0i3GlobalStarComposition
import Rootless_F2.F2c2OverlapEdges

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

def omegaMarkCarrier (T : FTree b) (p : Word (Child b) → Bool) :
    List (Word (Child b)) :=
  T.anchor :: filterL p T.verts

def omegaMarkKeep (T : FTree b) (p : Word (Child b) → Bool)
    (x : Word (Child b)) : Bool :=
  memB x (FTree.hullVerts (omegaMarkCarrier T p))

def omegaMarkedTree (T : FTree b) (p : Word (Child b) → Bool) : FTree b where
  anchor := T.anchor
  verts := filterL (omegaMarkKeep T p) T.verts
  nodup := nodup_filterL _ T.nodup
  anchor_mem := by
    apply (inL_filterL_iff (omegaMarkKeep T p) T.anchor T.verts).mpr
    refine ⟨T.anchor_mem, ?_⟩
    unfold omegaMarkKeep
    apply memB_true
    exact (FTree.mem_hullVerts _ T.anchor).mpr
      ⟨T.anchor, Or.inl rfl, Word.isDesc_refl T.anchor⟩
  desc := by
    intro x hx
    exact T.desc x ((inL_filterL_iff (omegaMarkKeep T p) x T.verts).mp hx).1
  closed := by
    intro c q hc hne
    have hdata := (inL_filterL_iff (omegaMarkKeep T p) (c :: q) T.verts).mp hc
    have hqT := T.closed c q hdata.1 hne
    have hchild : InL (c :: q) (FTree.hullVerts (omegaMarkCarrier T p)) :=
      (memB_iff _ _).mp hdata.2
    obtain ⟨t, ht, hd⟩ := (FTree.mem_hullVerts (omegaMarkCarrier T p) (c :: q)).mp hchild
    have hq : InL q (FTree.hullVerts (omegaMarkCarrier T p)) :=
      (FTree.mem_hullVerts (omegaMarkCarrier T p) q).mpr
        ⟨t, ht, FTree.isDesc_trans
          (Word.isDesc_cons c (Word.isDesc_refl q)) hd⟩
    apply (inL_filterL_iff (omegaMarkKeep T p) q T.verts).mpr
    exact ⟨hqT, memB_true hq⟩

theorem omegaMarkedTree_mem_iff (T : FTree b) (p : Word (Child b) → Bool)
    (x : Word (Child b)) :
    InL x (omegaMarkedTree T p).verts ↔
      InL x T.verts ∧
        ∃ t, InL t (omegaMarkCarrier T p) ∧ Word.IsDesc x t := by
  constructor
  · intro hx
    have h := (inL_filterL_iff (omegaMarkKeep T p) x T.verts).mp hx
    refine ⟨h.1, ?_⟩
    exact (FTree.mem_hullVerts (omegaMarkCarrier T p) x).mp
      ((memB_iff x _).mp h.2)
  · intro hx
    apply (inL_filterL_iff (omegaMarkKeep T p) x T.verts).mpr
    refine ⟨hx.1, ?_⟩
    exact memB_true ((FTree.mem_hullVerts (omegaMarkCarrier T p) x).mpr hx.2)

theorem omegaMarkedTree_subset (T : FTree b) (p : Word (Child b) → Bool)
    (x : Word (Child b))
    (h : InL x (omegaMarkedTree T p).verts) : InL x T.verts :=
  ((omegaMarkedTree_mem_iff T p x).mp h).1

theorem omegaMarkedTree_of_marked (T : FTree b) (p : Word (Child b) → Bool)
    (x : Word (Child b)) (hx : InL x T.verts) (hp : p x = true) :
    InL x (omegaMarkedTree T p).verts := by
  apply (omegaMarkedTree_mem_iff T p x).mpr
  refine ⟨hx, x, ?_, Word.isDesc_refl x⟩
  exact Or.inr ((inL_filterL_iff p x T.verts).mpr ⟨hx, hp⟩)

theorem omegaMarkedTree_cover (T : FTree b) (p : Word (Child b) → Bool)
    (x : Word (Child b)) :
    InL x T.verts ↔
      InL x (omegaMarkedTree T p).verts ∨
        InL x (omegaMarkedTree T (fun w => !(p w))).verts := by
  constructor
  · intro hx
    cases hp : p x with
    | true => exact Or.inl (omegaMarkedTree_of_marked T p x hx hp)
    | false =>
        apply Or.inr
        apply omegaMarkedTree_of_marked T (fun w => !(p w)) x hx
        rw [hp]
        rfl
  · intro hx
    cases hx with
    | inl h => exact omegaMarkedTree_subset T p x h
    | inr h => exact omegaMarkedTree_subset T (fun w => !(p w)) x h

theorem omegaMarkedTree_edge_of_child (T : FTree b)
    (p : Word (Child b) → Bool) (e : Word.Edge (Child b))
    (he : InL e T.edges)
    (hc : InL e.child (omegaMarkedTree T p).verts) :
    InL e (omegaMarkedTree T p).edges := by
  have hchild : InL (e.sym :: e.parent) (omegaMarkedTree T p).verts := by
    rw [← e.incid]
    exact hc
  have hne : e.sym :: e.parent ≠ (omegaMarkedTree T p).anchor := by
    change e.sym :: e.parent ≠ T.anchor
    intro h
    exact (FTree.anchor_no_parent_edge T e he) (e.incid.trans h)
  exact (FTree.mem_edges_iff (omegaMarkedTree T p) e).mpr
    ⟨(omegaMarkedTree T p).closed e.sym e.parent hchild hne, hc⟩

theorem omegaMarkedTree_overlap (T : FTree b) (p : Word (Child b) → Bool) :
    FTree.OverlapData T (omegaMarkedTree T p)
      (omegaMarkedTree T (fun w => !(p w))) := by
  refine ⟨omegaMarkedTree_cover T p, ?_⟩
  intro e
  constructor
  · intro he
    have hchild := (omegaMarkedTree_cover T p e.child).mp
      (FTree.edge_child_mem he)
    cases hchild with
    | inl h =>
        exact Or.inl (omegaMarkedTree_edge_of_child T p e he h)
    | inr h =>
        exact Or.inr (omegaMarkedTree_edge_of_child T (fun w => !(p w)) e he h)
  · intro he
    cases he with
    | inl h =>
        obtain ⟨hp, hc⟩ := (FTree.mem_edges_iff (omegaMarkedTree T p) e).mp h
        exact (FTree.mem_edges_iff T e).mpr
          ⟨omegaMarkedTree_subset T p e.parent hp,
            omegaMarkedTree_subset T p e.child hc⟩
    | inr h =>
        obtain ⟨hp, hc⟩ :=
          (FTree.mem_edges_iff (omegaMarkedTree T (fun w => !(p w))) e).mp h
        exact (FTree.mem_edges_iff T e).mpr
          ⟨omegaMarkedTree_subset T (fun w => !(p w)) e.parent hp,
            omegaMarkedTree_subset T (fun w => !(p w)) e.child hc⟩

theorem omegaMarkedTree_shared_edges (T : FTree b)
    (p : Word (Child b) → Bool) (e : Word.Edge (Child b)) :
    InL e (FTree.sharedEdges (omegaMarkedTree T p)
      (omegaMarkedTree T (fun w => !(p w)))) ↔
      InL e T.edges ∧
        InL e.child (omegaMarkedTree T p).verts ∧
          InL e.child (omegaMarkedTree T (fun w => !(p w))).verts := by
  constructor
  · intro he
    obtain ⟨h₁, h₂⟩ :=
      (FTree.sharedEdges_mem_iff _ _ e).mp he
    refine ⟨?_, FTree.edge_child_mem h₁, FTree.edge_child_mem h₂⟩
    exact ((omegaMarkedTree_overlap T p).edges_iff e).mpr (Or.inl h₁)
  · intro he
    exact (FTree.sharedEdges_mem_iff _ _ e).mpr
      ⟨omegaMarkedTree_edge_of_child T p e he.1 he.2.1,
        omegaMarkedTree_edge_of_child T (fun w => !(p w)) e he.1 he.2.2⟩

theorem omegaMarkedTree_lapT_corrected (T : FTree b)
    (p : Word (Child b) → Bool) (x y : Word (Child b)) :
    FTree.lapT T x y +
      sumL (FTree.sharedEdges (omegaMarkedTree T p)
          (omegaMarkedTree T (fun w => !(p w))))
        (fun e => conductance * (FTree.inc e x * FTree.inc e y)) =
      FTree.lapT (omegaMarkedTree T p) x y +
        FTree.lapT (omegaMarkedTree T (fun w => !(p w))) x y :=
  FTree.lapT_overlap (omegaMarkedTree_overlap T p) x y

theorem omegaMarkedTree_energy_corrected (T : FTree b)
    (p : Word (Child b) → Bool) (U : Word (Child b) → QStar) :
    FTree.energyT T U +
      sumL (FTree.sharedEdges (omegaMarkedTree T p)
          (omegaMarkedTree T (fun w => !(p w))))
        (fun e => FTree.dE e U * FTree.dE e U) =
      FTree.energyT (omegaMarkedTree T p) U +
        FTree.energyT (omegaMarkedTree T (fun w => !(p w))) U :=
  FTree.energyT_overlap (omegaMarkedTree_overlap T p) U

def omegaMarkedOverlapLaplacian (T : FTree b)
    (p : Word (Child b) → Bool) (x y : Word (Child b)) : QStar :=
  FTree.lapT (omegaMarkedTree T p) x y +
    FTree.lapT (omegaMarkedTree T (fun w => !(p w))) x y +
      -(sumL (FTree.sharedEdges (omegaMarkedTree T p)
          (omegaMarkedTree T (fun w => !(p w))))
        (fun e => conductance * (FTree.inc e x * FTree.inc e y)))

theorem omegaMarkedOverlapLaplacian_eq (T : FTree b)
    (p : Word (Child b) → Bool) (x y : Word (Child b)) :
    omegaMarkedOverlapLaplacian T p x y = FTree.lapT T x y := by
  unfold omegaMarkedOverlapLaplacian
  rw [← omegaMarkedTree_lapT_corrected T p x y]
  rw [add_assoc, add_neg_cancel, add_zero]

theorem omegaSuffixFTree_sharedEdges_iff (q : Word (Child b))
    (T₁ T₂ : FTree b) (e : Word.Edge (Child b)) :
    InL (omegaSuffixEdge q e)
        (FTree.sharedEdges (omegaSuffixFTree q T₁) (omegaSuffixFTree q T₂)) ↔
      InL e (FTree.sharedEdges T₁ T₂) := by
  rw [FTree.sharedEdges_mem_iff, FTree.sharedEdges_mem_iff,
    omegaSuffixFTree_edge_iff, omegaSuffixFTree_edge_iff]

theorem omegaSuffixFTree_sharedEdges_no_new (q : Word (Child b))
    (T₁ T₂ : FTree b) (e : Word.Edge (Child b))
    (he : InL e
      (FTree.sharedEdges (omegaSuffixFTree q T₁) (omegaSuffixFTree q T₂))) :
    ∃ e₀ : Word.Edge (Child b),
      InL e₀ (FTree.sharedEdges T₁ T₂) ∧ omegaSuffixEdge q e₀ = e := by
  have hh := (FTree.sharedEdges_mem_iff
    (omegaSuffixFTree q T₁) (omegaSuffixFTree q T₂) e).mp he
  obtain ⟨e₀, he₀, eq⟩ := omegaSuffixFTree_edges_no_new q T₁ e hh.1
  have hh₂ : InL (omegaSuffixEdge q e₀) (omegaSuffixFTree q T₂).edges := by
    rw [eq]
    exact hh.2
  refine ⟨e₀, ?_, eq⟩
  exact (FTree.sharedEdges_mem_iff T₁ T₂ e₀).mpr
    ⟨he₀, (omegaSuffixFTree_edge_iff q T₂ e₀).mp hh₂⟩

variable {axis : Child b}

theorem omegaChartMarked_intrinsic_cover (C : OmegaFiniteResponseChart b axis)
    (T : FTree b) (p : Word (Child b) → Bool) (v : OmegaNode axis.idx) :
    (∃ w, InL w T.verts ∧ omegaChartVertex C w = v) ↔
      (∃ w, InL w (omegaMarkedTree T p).verts ∧ omegaChartVertex C w = v) ∨
        (∃ w, InL w (omegaMarkedTree T (fun w => !(p w))).verts ∧
          omegaChartVertex C w = v) := by
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := h
    cases (omegaMarkedTree_cover T p w).mp hw with
    | inl hl => exact Or.inl ⟨w, hl, hv⟩
    | inr hr => exact Or.inr ⟨w, hr, hv⟩
  · intro h
    cases h with
    | inl h =>
        obtain ⟨w, hw, hv⟩ := h
        exact ⟨w, omegaMarkedTree_subset T p w hw, hv⟩
    | inr h =>
        obtain ⟨w, hw, hv⟩ := h
        exact ⟨w, omegaMarkedTree_subset T (fun w => !(p w)) w hw, hv⟩

theorem omegaChartResponse_overlap_schur
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hterm : ∀ u, InL u C.terminals.list → InL u T.verts)
    (p : Word (Child b) → Bool) (x y : Word (Child b)) :
    FTree.schurSeq (omegaMarkedOverlapLaplacian T p)
      (interiorSchedule T C.terminals) x y = omegaChartResponse C x y := by
  have hB : FTree.BNonempty T C.terminals.memB := by
    obtain ⟨u, hu⟩ := C.terminals.nonempty
    exact ⟨u, hterm u hu, LocalStar.memB_true hu⟩
  calc
    FTree.schurSeq (omegaMarkedOverlapLaplacian T p)
        (interiorSchedule T C.terminals) x y =
      FTree.schurSeq T.lapT (interiorSchedule T C.terminals) x y :=
        FTree.schurSeq_congr (interiorSchedule T C.terminals)
          (fun u v => omegaMarkedOverlapLaplacian_eq T p u v) x y
    _ = FTree.dtnMat T C.terminals.memB x y :=
      FTree.schur_eq_dtn T hB (interiorSchedule_valid T C.terminals) x y
    _ = omegaChartResponse C x y := omegaChartResponse_trace C T hterm x y

theorem omegaChartResponse_marked_overlap
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hterm : ∀ u, InL u C.terminals.list → InL u T.verts)
    (p : Word (Child b) → Bool) (x y : Word (Child b)) :
    FTree.OverlapData T (omegaMarkedTree T p)
      (omegaMarkedTree T (fun w => !(p w))) ∧
      FTree.dtnMat T C.terminals.memB x y = omegaChartResponse C x y ∧
      (FTree.lapT T x y +
        sumL (FTree.sharedEdges (omegaMarkedTree T p)
            (omegaMarkedTree T (fun w => !(p w))))
          (fun e => conductance * (FTree.inc e x * FTree.inc e y)) =
        FTree.lapT (omegaMarkedTree T p) x y +
          FTree.lapT (omegaMarkedTree T (fun w => !(p w))) x y) := by
  exact ⟨omegaMarkedTree_overlap T p,
    omegaChartResponse_trace C T hterm x y,
    omegaMarkedTree_lapT_corrected T p x y⟩

end Rootless
end LocalStar
