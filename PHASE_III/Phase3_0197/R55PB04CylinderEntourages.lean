import TreeFoundation.InfiniteRays
import PrimitiveTree.FiniteChild

namespace LocalStar.ArithBoundary

/-- Cylinder agreement is a relation of finite ray truncations, not an
assertion that the sequence of differently deep words is metric Cauchy. -/
def cylinderAgree (q n : TreeN) (r s : RayFinite q) : Prop :=
  Ray.prefixAt r n = Ray.prefixAt s n

theorem cylinderAgree_refl (q n : TreeN) (r : RayFinite q) :
    cylinderAgree q n r r := rfl

theorem cylinderAgree_symm (q n : TreeN) (r s : RayFinite q)
    (h : cylinderAgree q n r s) : cylinderAgree q n s r := h.symm

theorem cylinderAgree_trans (q n : TreeN) (r s t : RayFinite q)
    (h : cylinderAgree q n r s) (k : cylinderAgree q n s t) :
    cylinderAgree q n r t := h.trans k

/-- A later cylinder condition implies the preceding one without a first
mismatch selector. -/
theorem cylinderAgree_step (q n : TreeN) (r s : RayFinite q)
    (h : cylinderAgree q (TreeN.succ n) r s) :
    cylinderAgree q n r s := by
  unfold cylinderAgree at h ⊢
  rw [Ray.prefixAt_succ, Ray.prefixAt_succ] at h
  injection h

/-- All cylinder levels determine a ray without invoking a selected first
mismatch index or LPO. -/
theorem cylinderAgree_separates (q : TreeN) (r s : RayFinite q)
    (h : ∀ n, cylinderAgree q n r s) : r = s := by
  funext n
  exact Ray.eq_of_prefixAt (fun k => h k) n

end LocalStar.ArithBoundary

#print axioms LocalStar.ArithBoundary.cylinderAgree_step
#print axioms LocalStar.ArithBoundary.cylinderAgree_separates

#print axioms LocalStar.ArithBoundary.cylinderAgree_refl
#print axioms LocalStar.ArithBoundary.cylinderAgree_symm
#print axioms LocalStar.ArithBoundary.cylinderAgree_trans
