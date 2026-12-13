import Phase3_0135.EdgeBranching

namespace LocalStar.Rootless

def p3enFollow (e : p3emEdge) : Word TreeN → p3emEdge
  | [] => e
  | c :: w => p3emChildEdge c (p3enFollow e w)

def p3enSpineSeed (z : TreeZ) : p3emEdge :=
  (omegaParent TreeN.zero (.spine z), TreeN.zero)

theorem p3en_seed_child (z : TreeZ) (c : TreeN) :
    p3emChildEdge c (p3enSpineSeed z) = (.spine z,c) := by
  change (omegaStep TreeN.zero (omegaParent TreeN.zero (.spine z))
    (omegaIncoming TreeN.zero (.spine z)),c) = (.spine z,c)
  rw [omegaStep_parent]

theorem p3en_side_normal (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (d : TreeN) :
    p3enFollow (.spine z,c) (d :: w) = (.side z c hc w,d) := by
  induction w generalizing d with
  | nil =>
    change ((if h : c = TreeN.zero then OmegaNode.spine (z + TreeZ.oneZ)
      else OmegaNode.side z c h []),d) = (.side z c hc [],d)
    rw [dite_eq_right hc]
  | cons a w ih =>
    change p3emChildEdge d (p3enFollow (.spine z,c) (a :: w)) = _
    rw [ih]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3en_seed_child
#print axioms LocalStar.Rootless.p3en_side_normal
