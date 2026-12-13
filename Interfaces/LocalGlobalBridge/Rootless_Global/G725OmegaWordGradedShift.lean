import Rootless_Global.G247ObserverRelativeHeight
import Rootless_Ends.H1e6aUndirectedRayDirection

open CSR CRing ListOps

namespace LocalStar
namespace Rootless

def r187WordPush (axis c : TreeN) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) : TreeZ :=
  if omegaIncoming axis x = c then f (omegaParent axis x) else TreeZ.zeroZ

def r187WordPull (axis c : TreeN) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) : TreeZ :=
  f (omegaStep axis x c)

theorem r187WordPull_push (axis c : TreeN) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) :
    r187WordPull axis c (r187WordPush axis c f) x = f x := by
  unfold r187WordPull r187WordPush
  rw [omegaIncoming_step,ite_eq_left rfl,omegaParent_step]

theorem r187WordPull_push_distinct (axis c d : TreeN) (f : OmegaNode axis → TreeZ)
    (x : OmegaNode axis) (h : c ≠ d) :
    r187WordPull axis c (r187WordPush axis d f) x = TreeZ.zeroZ := by
  unfold r187WordPull r187WordPush
  rw [omegaIncoming_step,ite_eq_right h]

theorem r187WordPush_pull (axis c : TreeN) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) :
    r187WordPush axis c (r187WordPull axis c f) x =
      if omegaIncoming axis x = c then f x else TreeZ.zeroZ := by
  unfold r187WordPush r187WordPull
  by_cases h : omegaIncoming axis x = c
  · simp only [ite_eq_left h]
    rw [← h,omegaStep_parent]
  · simp only [ite_eq_right h]

theorem r187WordPush_pull_incoming (axis : TreeN) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) :
    r187WordPush axis (omegaIncoming axis x) (r187WordPull axis (omegaIncoming axis x) f) x = f x := by
  rw [r187WordPush_pull,ite_eq_left rfl]

def r187HeightMultiply (axis : TreeN) (o : OmegaNode axis) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) : TreeZ :=
  omegaObserverRelativeHeight axis o x * f x

theorem r187HeightPush_grade (axis c : TreeN) (o : OmegaNode axis) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) :
    r187HeightMultiply axis o (r187WordPush axis c f) x =
      r187WordPush axis c (r187HeightMultiply axis o f) x + r187WordPush axis c f x := by
  unfold r187HeightMultiply r187WordPush
  by_cases h : omegaIncoming axis x = c
  · simp only [ite_eq_left h]
    have ht := omegaObserverRelativeHeight_step axis o (omegaParent axis x) (omegaIncoming axis x)
    rw [omegaStep_parent] at ht
    rw [ht,right_distrib,TreeZ.one_mul']
  · simp only [ite_eq_right h]
    rw [mul_comm,TreeZ.zero_mul',TreeZ.zero_add']

theorem r187HeightPull_grade (axis c : TreeN) (o : OmegaNode axis) (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) :
    r187WordPull axis c (r187HeightMultiply axis o f) x =
      r187HeightMultiply axis o (r187WordPull axis c f) x + r187WordPull axis c f x := by
  unfold r187WordPull r187HeightMultiply
  rw [omegaObserverRelativeHeight_step,right_distrib,TreeZ.one_mul']

theorem r187HeightMultiply_change_origin (axis : TreeN) (o t : OmegaNode axis)
    (f : OmegaNode axis → TreeZ) (x : OmegaNode axis) :
    r187HeightMultiply axis t f x = r187HeightMultiply axis o f x +
      omegaObserverRelativeHeight axis t o * f x := by
  unfold r187HeightMultiply
  rw [omegaObserverRelativeHeight_change_origin axis o t x,right_distrib]

theorem r187WordStep_not_adjacency (axis : TreeN) (v : OmegaNode axis) (c d : TreeN) (hcd : c ≠ d) :
    ¬ OmegaPrimitiveAdjacent axis (omegaStep axis v c) (omegaStep axis (omegaStep axis v d) c) := by
  intro h
  cases h with
  | inl h =>
    rw [omegaParent_step] at h
    have hz : omegaDescend axis v [c,d] = v := h.symm
    have he := omega_no_forward_cycle axis v [c,d] hz
    cases he
  | inr h =>
    rw [omegaParent_step] at h
    exact hcd ((omega_child_edge_unique axis h).2.symm)

end Rootless
end LocalStar
