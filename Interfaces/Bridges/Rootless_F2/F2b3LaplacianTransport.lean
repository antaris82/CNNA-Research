import Rootless_F2.F2bFiniteArityTransport
import Rootless_F2.F2b2TerminalTransport

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

theorem pt_wordSucc (u x : Word (Child b)) :
    pt (ArityEmbedding.wordSucc u) (ArityEmbedding.wordSucc x) = pt u x := by
  match decEq x u with
  | isTrue h =>
    rw [h, pt_self, pt_self]
  | isFalse h =>
    have h' : ArityEmbedding.wordSucc x ≠ ArityEmbedding.wordSucc u :=
      fun e => h (ArityEmbedding.wordSucc_injective e)
    rw [pt_ne h', pt_ne h]

theorem inc_edgeSucc (e : Word.Edge (Child b)) (x : Word (Child b)) :
    FTree.inc (ArityEmbedding.edgeSucc e) (ArityEmbedding.wordSucc x) = FTree.inc e x := by
  unfold FTree.inc
  change pt (ArityEmbedding.wordSucc e.child) (ArityEmbedding.wordSucc x) +
      -pt (ArityEmbedding.wordSucc e.parent) (ArityEmbedding.wordSucc x) =
      pt e.child x + -pt e.parent x
  rw [pt_wordSucc, pt_wordSucc]

theorem dE_edgeSucc (e : Word.Edge (Child b))
    (U : Word (Child (TreeN.succ b)) → QStar) :
    FTree.dE (ArityEmbedding.edgeSucc e) U =
      FTree.dE e (fun x => U (ArityEmbedding.wordSucc x)) := rfl

theorem liftFTreeSucc_edges_iff_mapped (T : FTree b)
    (e : Word.Edge (Child (TreeN.succ b))) :
    InL e (liftFTreeSucc T).edges ↔
      InL e (mapL ArityEmbedding.edgeSucc T.edges) := by
  constructor
  · intro he
    obtain ⟨e0, he0, eq⟩ := liftFTreeSucc_edges_no_new T e he
    rw [← eq]
    exact inL_mapL ArityEmbedding.edgeSucc he0
  · intro he
    obtain ⟨e0, he0, eq⟩ := inL_mapL_inv he
    rw [eq]
    exact (liftFTreeSucc_edge_iff T e0).mpr he0

theorem liftFTreeSucc_lapT (T : FTree b) (x y : Word (Child b)) :
    FTree.lapT (liftFTreeSucc T) (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.lapT T x y := by
  have hnd : NodupL (mapL ArityEmbedding.edgeSucc T.edges) :=
    nodup_mapL_inj ArityEmbedding.edgeSucc
      (fun _ _ h => edgeSucc_injective h) T.edges (FTree.edges_nodup T)
  unfold FTree.lapT
  calc
    sumL (liftFTreeSucc T).edges
      (fun e => conductance * (FTree.inc e (ArityEmbedding.wordSucc x) *
        FTree.inc e (ArityEmbedding.wordSucc y))) =
        sumL (mapL ArityEmbedding.edgeSucc T.edges)
          (fun e => conductance * (FTree.inc e (ArityEmbedding.wordSucc x) *
            FTree.inc e (ArityEmbedding.wordSucc y))) :=
      sumL_perm (FTree.edges_nodup (liftFTreeSucc T)) hnd
        (liftFTreeSucc_edges_iff_mapped T) _
    _ = sumL T.edges
          (fun e => conductance * (FTree.inc (ArityEmbedding.edgeSucc e) (ArityEmbedding.wordSucc x) *
            FTree.inc (ArityEmbedding.edgeSucc e) (ArityEmbedding.wordSucc y))) :=
      Ground.sumL_mapL _ _ _
    _ = sumL T.edges (fun e => conductance * (FTree.inc e x * FTree.inc e y)) := by
      exact sumL_congr fun e _ => by rw [inc_edgeSucc e x, inc_edgeSucc e y]

theorem liftFTreeSucc_actT (T : FTree b)
    (U : Word (Child (TreeN.succ b)) → QStar) (x : Word (Child b)) :
    FTree.actT (liftFTreeSucc T) U (ArityEmbedding.wordSucc x) =
      FTree.actT T (fun y => U (ArityEmbedding.wordSucc y)) x := by
  unfold FTree.actT
  change sumL (mapL ArityEmbedding.wordSucc T.verts)
      (fun z => FTree.lapT (liftFTreeSucc T) (ArityEmbedding.wordSucc x) z * U z) =
    sumL T.verts (fun y => FTree.lapT T x y * U (ArityEmbedding.wordSucc y))
  rw [Ground.sumL_mapL]
  exact sumL_congr fun y _ => by rw [liftFTreeSucc_lapT T x y]

theorem liftFTreeSucc_energyT (T : FTree b)
    (U : Word (Child (TreeN.succ b)) → QStar) :
    FTree.energyT (liftFTreeSucc T) U =
      FTree.energyT T (fun x => U (ArityEmbedding.wordSucc x)) := by
  have hnd : NodupL (mapL ArityEmbedding.edgeSucc T.edges) :=
    nodup_mapL_inj ArityEmbedding.edgeSucc
      (fun _ _ h => edgeSucc_injective h) T.edges (FTree.edges_nodup T)
  unfold FTree.energyT FTree.ebilT
  calc
    sumL (liftFTreeSucc T).edges (fun e => FTree.dE e U * FTree.dE e U) =
        sumL (mapL ArityEmbedding.edgeSucc T.edges)
          (fun e => FTree.dE e U * FTree.dE e U) :=
      sumL_perm (FTree.edges_nodup (liftFTreeSucc T)) hnd
        (liftFTreeSucc_edges_iff_mapped T) _
    _ = sumL T.edges (fun e => FTree.dE (ArityEmbedding.edgeSucc e) U *
          FTree.dE (ArityEmbedding.edgeSucc e) U) := Ground.sumL_mapL _ _ _
    _ = sumL T.edges (fun e =>
          FTree.dE e (fun x => U (ArityEmbedding.wordSucc x)) *
          FTree.dE e (fun x => U (ArityEmbedding.wordSucc x))) := by
      exact sumL_congr fun e _ => by rw [dE_edgeSucc e U]

theorem liftFTreeSucc_BNonempty (T : FTree b) (B : Ground.Terminals b)
    (hB : FTree.BNonempty T B.memB) :
    FTree.BNonempty (liftFTreeSucc T) (liftTerminalsSucc B).memB := by
  obtain ⟨u, hu, hb⟩ := hB
  exact ⟨ArityEmbedding.wordSucc u, (liftFTreeSucc_mem_iff T u).mpr hu,
    (liftTerminalsSucc_memB_iff B u).mpr hb⟩

end Rootless
end LocalStar

