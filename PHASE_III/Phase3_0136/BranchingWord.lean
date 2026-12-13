import Phase3_0135.BranchingNormalForm

open ListOps
namespace LocalStar.Rootless

theorem p3eo_follow_append (e : p3emEdge) (u v : Word TreeN) :
    p3enFollow e (appL u v) = p3enFollow (p3enFollow e v) u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    change p3emChildEdge c (p3enFollow e (appL u v)) =
      p3emChildEdge c (p3enFollow (p3enFollow e v) u)
    exact congrArg (p3emChildEdge c) ih

theorem p3eo_normal_nonempty (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (d : TreeN) :
    p3enFollow (p3enSpineSeed z) (appL (d :: w) [c]) = (.side z c hc w,d) := by
  rw [p3eo_follow_append]
  change p3enFollow (p3emChildEdge c (p3enSpineSeed z)) (d :: w) = _
  rw [p3en_seed_child]
  exact p3en_side_normal z c hc w d

theorem p3eo_normal_side_unique (z z' : TreeZ) (c c' : TreeN)
    (hc : c ≠ TreeN.zero) (hc' : c' ≠ TreeN.zero)
    (w w' : Word TreeN) (d d' : TreeN)
    (h : p3enFollow (p3enSpineSeed z) (appL (d :: w) [c]) =
      p3enFollow (p3enSpineSeed z') (appL (d' :: w') [c'])) :
    z = z' ∧ c = c' ∧ w = w' ∧ d = d' := by
  rw [p3eo_normal_nonempty z c hc w d, p3eo_normal_nonempty z' c' hc' w' d'] at h
  have hv := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  injection hv with hz hcc hw
  exact ⟨hz,hcc,hw,hd⟩

theorem p3eo_normal_seed_unique (z z' : TreeZ) (h : p3enSpineSeed z = p3enSpineSeed z') : z = z' := by
  have he := congrArg (p3emChildEdge TreeN.zero) h
  rw [p3en_seed_child,p3en_seed_child] at he
  exact congrArg (fun e : p3emEdge => omegaBase e.1) he

theorem p3eo_normal_first_unique (z z' : TreeZ) (c c' : TreeN)
    (h : p3emChildEdge c (p3enSpineSeed z) = p3emChildEdge c' (p3enSpineSeed z')) :
    z = z' ∧ c = c' := by
  rw [p3en_seed_child,p3en_seed_child] at h
  exact ⟨congrArg (fun e : p3emEdge => omegaBase e.1) h,congrArg Prod.snd h⟩

theorem p3eo_normal_seed_ne_first (z z' : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) :
    p3enSpineSeed z ≠ p3emChildEdge c (p3enSpineSeed z') := by
  intro h
  exact hc (congrArg Prod.snd h).symm

theorem p3eo_normal_seed_ne_side (z z' : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (d : TreeN) :
    p3enSpineSeed z ≠ p3enFollow (p3enSpineSeed z') (appL (d :: w) [c]) := by
  intro h
  rw [p3eo_normal_nonempty z' c hc w d] at h
  have he := congrArg Prod.fst h
  change OmegaNode.spine _ = OmegaNode.side z' c hc w at he
  cases he

theorem p3eo_normal_first_ne_side (z z' : TreeZ) (c c' : TreeN) (hc' : c' ≠ TreeN.zero)
    (w : Word TreeN) (d : TreeN) :
    p3emChildEdge c (p3enSpineSeed z) ≠ p3enFollow (p3enSpineSeed z') (appL (d :: w) [c']) := by
  intro h
  rw [p3en_seed_child,p3eo_normal_nonempty z' c' hc' w d] at h
  have he := congrArg Prod.fst h
  cases he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eo_follow_append
#print axioms LocalStar.Rootless.p3eo_normal_nonempty
#print axioms LocalStar.Rootless.p3eo_normal_side_unique
#print axioms LocalStar.Rootless.p3eo_normal_seed_unique
#print axioms LocalStar.Rootless.p3eo_normal_first_unique
#print axioms LocalStar.Rootless.p3eo_normal_seed_ne_first
#print axioms LocalStar.Rootless.p3eo_normal_seed_ne_side
#print axioms LocalStar.Rootless.p3eo_normal_first_ne_side
