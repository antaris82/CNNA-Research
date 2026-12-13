import Rootless_Global.G592HaarEdgeCoordinatePair

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

abbrev p3emEdge := OmegaOrientedEdge TreeN.zero

def p3emChildEdge (c : TreeN) (e : p3emEdge) : p3emEdge :=
  (omegaStep TreeN.zero e.1 e.2, c)

def p3emParentEdge (e : p3emEdge) : p3emEdge :=
  (omegaParent TreeN.zero e.1, omegaIncoming TreeN.zero e.1)

theorem p3em_parent_child (c : TreeN) (e : p3emEdge) :
    p3emParentEdge (p3emChildEdge c e) = e := by
  cases e with
  | mk v d =>
    change (omegaParent TreeN.zero (omegaStep TreeN.zero v d),
      omegaIncoming TreeN.zero (omegaStep TreeN.zero v d)) = (v, d)
    rw [omegaParent_step, omegaIncoming_step]

theorem p3em_child_parent (e : p3emEdge) :
    p3emChildEdge e.2 (p3emParentEdge e) = e := by
  cases e with
  | mk v d =>
    change (omegaStep TreeN.zero (omegaParent TreeN.zero v)
      (omegaIncoming TreeN.zero v), d) = (v, d)
    rw [omegaStep_parent]

theorem p3em_child_edge_injective (c : TreeN) {e f : p3emEdge}
    (h : p3emChildEdge c e = p3emChildEdge c f) : e = f := by
  have hh := congrArg p3emParentEdge h
  rw [p3em_parent_child, p3em_parent_child] at hh
  exact hh

theorem p3em_child_edge_range (c : TreeN) (f : p3emEdge) :
    (∃ e : p3emEdge, p3emChildEdge c e = f) ↔ f.2 = c := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := h
    exact (congrArg Prod.snd he).symm
  · intro h
    refine ⟨p3emParentEdge f, ?_⟩
    rw [← h]
    exact p3em_child_parent f

theorem p3em_child_edge_disjoint (c d : TreeN) (e f : p3emEdge)
    (h : d ≠ c) : p3emChildEdge d f ≠ p3emChildEdge c e := by
  intro he
  exact h (congrArg Prod.snd he)

theorem p3em_child_pair (o : OmegaNode TreeN.zero) (c : TreeN) (e f : p3emEdge) :
    omegaHaarCompletion_pair o (r163EdgeUnit o (p3emChildEdge c e))
      (r163EdgeUnit o (p3emChildEdge c f)) =
    omegaHaarCompletion_pair o (r163EdgeUnit o e) (r163EdgeUnit o f) := by
  by_cases h : f = e
  · subst f
    rw [r163EdgeUnit_pair_self, r163EdgeUnit_pair_self]
  · have hn : p3emChildEdge c f ≠ p3emChildEdge c e := by
      intro he
      exact h (p3em_child_edge_injective c he)
    rw [r163EdgeUnit_pair_distinct o _ _ hn, r163EdgeUnit_pair_distinct o _ _ h]

theorem p3em_child_cross_pair (o : OmegaNode TreeN.zero) (c d : TreeN)
    (e f : p3emEdge) (h : d ≠ c) :
    omegaHaarCompletion_pair o (r163EdgeUnit o (p3emChildEdge c e))
      (r163EdgeUnit o (p3emChildEdge d f)) = 𝟘 :=
  r163EdgeUnit_pair_distinct o _ _ (p3em_child_edge_disjoint c d e f h)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3em_parent_child
#print axioms LocalStar.Rootless.p3em_child_parent
#print axioms LocalStar.Rootless.p3em_child_edge_injective
#print axioms LocalStar.Rootless.p3em_child_edge_range
#print axioms LocalStar.Rootless.p3em_child_edge_disjoint
#print axioms LocalStar.Rootless.p3em_child_pair
#print axioms LocalStar.Rootless.p3em_child_cross_pair
