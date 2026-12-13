import LocalStar.FreeTrace
import TreeFoundation.ArityEmbeddings

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- Transport an actual finite addressed primitive subtree along b ↪ b+1.
    The carrier list is mapped, not enlarged with any of the new children. -/
def liftFTreeSucc (T : FTree b) : FTree (TreeN.succ b) :=
  { anchor := ArityEmbedding.wordSucc T.anchor
    verts := mapL ArityEmbedding.wordSucc T.verts
    nodup :=
      nodup_mapL_inj ArityEmbedding.wordSucc
        (fun _ _ h => ArityEmbedding.wordSucc_injective h)
        T.verts T.nodup
    anchor_mem := inL_mapL ArityEmbedding.wordSucc T.anchor_mem
    desc := by
      intro x hx
      obtain ⟨u, hu, e⟩ := inL_mapL_inv hx
      obtain ⟨l, hl⟩ := T.desc u hu
      refine ⟨ArityEmbedding.wordSucc l, ?_⟩
      rw [e, hl]
      exact ListOps.mapL_appL ArityEmbedding.letterSucc l T.anchor
    closed := by
      intro d p hchild hne
      obtain ⟨u, hu, e⟩ := inL_mapL_inv hchild
      cases u with
      | nil =>
        exact nomatch e
      | cons c q =>
        have he : d :: p = ArityEmbedding.letterSucc c :: ArityEmbedding.wordSucc q := e
        have hp : p = ArityEmbedding.wordSucc q := (List.cons.inj he).2
        have hneOld : c :: q ≠ T.anchor := by
          intro h
          exact hne (e.trans (congrArg ArityEmbedding.wordSucc h))
        rw [hp]
        exact inL_mapL ArityEmbedding.wordSucc (T.closed c q hu hneOld) }

/-- The transported vertex set contains precisely the old vertices at old addresses. -/
theorem liftFTreeSucc_mem_iff (T : FTree b) (u : Word (Child b)) :
    InL (ArityEmbedding.wordSucc u) (liftFTreeSucc T).verts ↔ InL u T.verts := by
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := inL_mapL_inv h
    have huv : u = v := ArityEmbedding.wordSucc_injective e
    rw [huv]
    exact hv
  · intro h
    exact inL_mapL ArityEmbedding.wordSucc h

/-- Exact reflection/preservation of every *old primitive edge* in the lifted FTree. -/
theorem liftFTreeSucc_edge_iff (T : FTree b) (e : Word.Edge (Child b)) :
    InL (ArityEmbedding.edgeSucc e) (liftFTreeSucc T).edges ↔ InL e T.edges := by
  constructor
  · intro h
    have he := (FTree.mem_edges_iff (liftFTreeSucc T) (ArityEmbedding.edgeSucc e)).mp h
    apply (FTree.mem_edges_iff T e).mpr
    exact ⟨(liftFTreeSucc_mem_iff T e.parent).mp he.1,
      (liftFTreeSucc_mem_iff T e.child).mp he.2⟩
  · intro h
    have he := (FTree.mem_edges_iff T e).mp h
    apply (FTree.mem_edges_iff (liftFTreeSucc T) (ArityEmbedding.edgeSucc e)).mpr
    exact ⟨(liftFTreeSucc_mem_iff T e.parent).mpr he.1,
      (liftFTreeSucc_mem_iff T e.child).mpr he.2⟩


/-- Every edge of the lifted finite tree comes from a real old primitive edge.
    In particular, no edge using the newly available child is silently added. -/
theorem liftFTreeSucc_edges_no_new (T : FTree b)
    (e : Word.Edge (Child (TreeN.succ b)))
    (he : InL e (liftFTreeSucc T).edges) :
    ∃ e0 : Word.Edge (Child b), InL e0 T.edges ∧ ArityEmbedding.edgeSucc e0 = e := by
  have endpoints := (FTree.mem_edges_iff (liftFTreeSucc T) e).mp he
  obtain ⟨p, hp, ep⟩ := inL_mapL_inv endpoints.1
  obtain ⟨w, hw, ew⟩ := inL_mapL_inv endpoints.2
  cases w with
  | nil =>
    rw [e.incid] at ew
    exact nomatch ew
  | cons c q =>
    have hc : e.sym :: e.parent =
        ArityEmbedding.letterSucc c :: ArityEmbedding.wordSucc q := by
      rw [← e.incid]
      exact ew
    have heq : e.parent = ArityEmbedding.wordSucc q := (List.cons.inj hc).2
    have hqp : q = p :=
      ArityEmbedding.wordSucc_injective (heq.symm.trans ep)
    have hchild : InL (c :: p) T.verts := by
      rw [← hqp]
      exact hw
    have he0 : InL (Word.edgeTo p c) T.edges :=
      (FTree.mem_edges_iff T (Word.edgeTo p c)).mpr ⟨hp, hchild⟩
    refine ⟨Word.edgeTo p c, he0, ?_⟩
    apply Word.Edge.ext
    · exact ep.symm
    · exact (List.cons.inj hc).1.symm

/-- Two different old primitive edges remain distinct after arity inclusion. -/
theorem edgeSucc_injective {e f : Word.Edge (Child b)}
    (h : ArityEmbedding.edgeSucc e = ArityEmbedding.edgeSucc f) : e = f := by
  apply Word.Edge.ext
  · exact ArityEmbedding.wordSucc_injective (congrArg Word.Edge.parent h)
  · exact ArityEmbedding.letterSucc_injective e.sym f.sym (congrArg Word.Edge.sym h)

end Rootless
end LocalStar

