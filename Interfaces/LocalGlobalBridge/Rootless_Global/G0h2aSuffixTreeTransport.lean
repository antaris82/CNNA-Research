import Rootless_Global.G0hSuffixResistanceTransport
import Rootless_F2.F2b4ResponseTransport

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

def omegaSuffixFTree (p : Word (Child b)) (T : FTree b) : FTree b where
  anchor := omegaSuffix p T.anchor
  verts := mapL (omegaSuffix p) T.verts
  nodup := nodup_mapL_inj (omegaSuffix p)
    (fun _ _ h => omegaSuffix_injective p h) T.verts T.nodup
  anchor_mem := inL_mapL (omegaSuffix p) T.anchor_mem
  desc := by
    intro x hx
    obtain ⟨w, hw, e⟩ := inL_mapL_inv hx
    rw [e]
    exact (omegaSuffix_isDesc_iff p T.anchor w).mpr (T.desc w hw)
  closed := by
    intro c q hc hne
    obtain ⟨w, hw, e⟩ := inL_mapL_inv hc
    cases w with
    | nil =>
      have ha : T.anchor = [] := FTree.anchor_eq_nil hw
      exact False.elim (hne (e.trans (congrArg (omegaSuffix p) ha.symm)))
    | cons d w =>
      have he : c :: q = d :: omegaSuffix p w := e
      have hq : q = omegaSuffix p w := (List.cons.inj he).2
      have hneOld : d :: w ≠ T.anchor := by
        intro heq
        exact hne (e.trans (congrArg (omegaSuffix p) heq))
      rw [hq]
      exact inL_mapL (omegaSuffix p) (T.closed d w hw hneOld)

theorem omegaSuffixFTree_mem_iff (p : Word (Child b)) (T : FTree b)
    (u : Word (Child b)) :
    InL (omegaSuffix p u) (omegaSuffixFTree p T).verts ↔ InL u T.verts := by
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := inL_mapL_inv h
    have huv : u = v := omegaSuffix_injective p e
    rw [huv]
    exact hv
  · intro h
    exact inL_mapL (omegaSuffix p) h

def omegaSuffixEdge (p : Word (Child b)) (e : Word.Edge (Child b)) :
    Word.Edge (Child b) := Word.edgeTo (omegaSuffix p e.parent) e.sym

theorem omegaSuffixEdge_child (p : Word (Child b)) (e : Word.Edge (Child b)) :
    (omegaSuffixEdge p e).child = omegaSuffix p e.child := by
  rw [e.incid]
  rfl

theorem omegaSuffixEdge_injective (p : Word (Child b)) :
    Function.Injective (omegaSuffixEdge p) := by
  intro e f h
  apply Word.Edge.ext
  · exact omegaSuffix_injective p (congrArg Word.Edge.parent h)
  · have hs :
        (omegaSuffixEdge p e).sym = (omegaSuffixEdge p f).sym :=
        congrArg (fun g : Word.Edge (Child b) => g.sym) h
    exact hs

theorem omegaSuffixFTree_edge_iff (p : Word (Child b)) (T : FTree b)
    (e : Word.Edge (Child b)) :
    InL (omegaSuffixEdge p e) (omegaSuffixFTree p T).edges ↔ InL e T.edges := by
  constructor
  · intro he
    have hh := (FTree.mem_edges_iff (omegaSuffixFTree p T) (omegaSuffixEdge p e)).mp he
    apply (FTree.mem_edges_iff T e).mpr
    constructor
    · exact (omegaSuffixFTree_mem_iff p T e.parent).mp hh.1
    · apply (omegaSuffixFTree_mem_iff p T e.child).mp
      rw [← omegaSuffixEdge_child p e]
      exact hh.2
  · intro he
    have hh := (FTree.mem_edges_iff T e).mp he
    apply (FTree.mem_edges_iff (omegaSuffixFTree p T) (omegaSuffixEdge p e)).mpr
    constructor
    · exact (omegaSuffixFTree_mem_iff p T e.parent).mpr hh.1
    · rw [omegaSuffixEdge_child p e]
      exact (omegaSuffixFTree_mem_iff p T e.child).mpr hh.2

theorem omegaSuffixFTree_edges_no_new (p : Word (Child b)) (T : FTree b)
    (e : Word.Edge (Child b)) (he : InL e (omegaSuffixFTree p T).edges) :
    ∃ e₀ : Word.Edge (Child b), InL e₀ T.edges ∧ omegaSuffixEdge p e₀ = e := by
  have hh := (FTree.mem_edges_iff (omegaSuffixFTree p T) e).mp he
  obtain ⟨v, hv, ev⟩ := inL_mapL_inv hh.1
  obtain ⟨w, hw, ew⟩ := inL_mapL_inv hh.2
  have hstep : omegaSuffix p w = e.sym :: omegaSuffix p v := by
    calc
      omegaSuffix p w = e.child := ew.symm
      _ = e.sym :: e.parent := e.incid
      _ = e.sym :: omegaSuffix p v := congrArg (List.cons e.sym) ev
  cases w with
  | nil =>
    have hbad : ListOps.appL ([] : Word (Child b)) p =
        ListOps.appL (e.sym :: v) p := hstep
    have hcontra := WordAlg.appL_right_cancel hbad
    exact nomatch hcontra
  | cons c q =>
    have hh' : c :: omegaSuffix p q = e.sym :: omegaSuffix p v := hstep
    have hc : c = e.sym := (List.cons.inj hh').1
    have hq : q = v := omegaSuffix_injective p (List.cons.inj hh').2
    have hmem : InL (c :: v) T.verts := by
      rw [← hq]
      exact hw
    have he₀ : InL (Word.edgeTo v c) T.edges :=
      (FTree.mem_edges_iff T (Word.edgeTo v c)).mpr ⟨hv, hmem⟩
    refine ⟨Word.edgeTo v c, he₀, ?_⟩
    apply Word.Edge.ext
    · exact ev.symm
    · exact hc

theorem omegaSuffixFTree_edges_mapped (p : Word (Child b)) (T : FTree b)
    (e : Word.Edge (Child b)) :
    InL e (omegaSuffixFTree p T).edges ↔
      InL e (mapL (omegaSuffixEdge p) T.edges) := by
  constructor
  · intro he
    obtain ⟨e₀, he₀, eq⟩ := omegaSuffixFTree_edges_no_new p T e he
    rw [← eq]
    exact inL_mapL (omegaSuffixEdge p) he₀
  · intro he
    obtain ⟨e₀, he₀, eq⟩ := inL_mapL_inv he
    rw [eq]
    exact (omegaSuffixFTree_edge_iff p T e₀).mpr he₀

theorem omegaSuffix_pt (p u x : Word (Child b)) :
    pt (omegaSuffix p u) (omegaSuffix p x) = pt u x := by
  match decEq x u with
  | isTrue h =>
    rw [h, pt_self, pt_self]
  | isFalse h =>
    have hn : omegaSuffix p x ≠ omegaSuffix p u :=
      fun he => h (omegaSuffix_injective p he)
    rw [pt_ne hn, pt_ne h]

theorem omegaSuffix_inc (p : Word (Child b))
    (e : Word.Edge (Child b)) (x : Word (Child b)) :
    FTree.inc (omegaSuffixEdge p e) (omegaSuffix p x) = FTree.inc e x := by
  unfold FTree.inc
  rw [omegaSuffixEdge_child p e]
  change pt (omegaSuffix p e.child) (omegaSuffix p x) +
      -pt (omegaSuffix p e.parent) (omegaSuffix p x) =
      pt e.child x + -pt e.parent x
  rw [omegaSuffix_pt, omegaSuffix_pt]

theorem omegaSuffixFTree_lapT (p : Word (Child b)) (T : FTree b)
    (x y : Word (Child b)) :
    FTree.lapT (omegaSuffixFTree p T) (omegaSuffix p x) (omegaSuffix p y) =
      FTree.lapT T x y := by
  have hnd : NodupL (mapL (omegaSuffixEdge p) T.edges) :=
    nodup_mapL_inj (omegaSuffixEdge p)
      (fun _ _ h => omegaSuffixEdge_injective p h) T.edges (FTree.edges_nodup T)
  unfold FTree.lapT
  calc
    sumL (omegaSuffixFTree p T).edges
      (fun e => conductance * (FTree.inc e (omegaSuffix p x) * FTree.inc e (omegaSuffix p y))) =
        sumL (mapL (omegaSuffixEdge p) T.edges)
          (fun e => conductance * (FTree.inc e (omegaSuffix p x) * FTree.inc e (omegaSuffix p y))) :=
      sumL_perm (FTree.edges_nodup (omegaSuffixFTree p T)) hnd
        (omegaSuffixFTree_edges_mapped p T) _
    _ = sumL T.edges
          (fun e => conductance * (FTree.inc (omegaSuffixEdge p e) (omegaSuffix p x) *
            FTree.inc (omegaSuffixEdge p e) (omegaSuffix p y))) :=
      Ground.sumL_mapL _ _ _
    _ = sumL T.edges (fun e => conductance * (FTree.inc e x * FTree.inc e y)) := by
      exact sumL_congr fun e _ => by rw [omegaSuffix_inc p e x, omegaSuffix_inc p e y]

end Rootless
end LocalStar
