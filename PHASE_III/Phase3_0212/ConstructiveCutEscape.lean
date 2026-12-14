import Phase3_0212.CutRayDistance
-- CL-81 (claim 4c98c01bccd845fcae848010e030ecda): accepted candidate ConstructiveCutEscape.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open ListOps
namespace LocalStar.Rootless

def cutRayEscapeBound (r : CutRay0) : List CutRayNode → TreeN
  | [] => TreeN.zero
  | v :: vs =>
    TreeN.succ (omegaComputedDistance (r.vertex TreeN.zero) v + cutRayEscapeBound r vs)

theorem cutRayEscapeBound_eq_of_origin (r s : CutRay0)
    (h : r.vertex TreeN.zero = s.vertex TreeN.zero) (vs : List CutRayNode) :
    cutRayEscapeBound r vs = cutRayEscapeBound s vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [cutRayEscapeBound, cutRayEscapeBound, h, ih]

theorem cutRayEscapeBound_gt (r : CutRay0) (vs : List CutRayNode) (v : CutRayNode)
    (hv : InL v vs) :
    TreeN.PathLT (omegaComputedDistance (r.vertex TreeN.zero) v) (cutRayEscapeBound r vs) := by
  induction vs with
  | nil => exact hv.elim
  | cons w ws ih =>
    cases hv with
    | inl he =>
      subst v
      change TreeN.PathLT (omegaComputedDistance (r.vertex TreeN.zero) w)
        (TreeN.succ (omegaComputedDistance (r.vertex TreeN.zero) w + cutRayEscapeBound r ws))
      exact TreeN.lt_succ_of_le (TreeN.le_add _ _)
    | inr ht =>
      apply TreeN.lt_trans (ih ht)
      change TreeN.PathLT (cutRayEscapeBound r ws)
        (TreeN.succ (omegaComputedDistance (r.vertex TreeN.zero) w + cutRayEscapeBound r ws))
      rw [TreeN.add_comm (omegaComputedDistance (r.vertex TreeN.zero) w) (cutRayEscapeBound r ws)]
      exact TreeN.lt_succ_of_le (TreeN.le_add _ _)

theorem cutRay_tail_avoids (r : CutRay0) (vs : List CutRayNode) (k : TreeN) :
    ¬ InL (r.vertex (cutRayEscapeBound r vs + k)) vs := by
  intro hv
  let n := cutRayEscapeBound r vs + k
  have hd := cutRay_index_le_distance r n
  have hb := cutRayEscapeBound_gt r vs (r.vertex n) hv
  have hn : TreeN.PathLE (cutRayEscapeBound r vs) n := TreeN.le_add _ _
  exact TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le hb (TreeN.le_trans hn hd))

theorem cutRay_reach_adjacent {axis : TreeN} (vs : List (OmegaNode axis))
    {u v : OmegaNode axis} (adj : OmegaPrimitiveAdjacent axis u v)
    (hu : ¬ InL u vs) (hv : ¬ InL v vs) : OmegaFiniteCutReach axis vs u v := by
  rcases (omegaPrimitiveAdjacent_iff_step axis u v).mp adj with hef | heb
  · obtain ⟨c,he⟩ := hef
    subst v
    exact OmegaFiniteCutReach.forward u c hu hv
  · obtain ⟨c,he⟩ := heb
    subst u
    exact OmegaFiniteCutReach.reverse (OmegaFiniteCutReach.forward v c hv hu)

theorem cutRay_tail_reach (r : CutRay0) (vs : List CutRayNode) (k : TreeN) :
    OmegaFiniteCutReach TreeN.zero vs (r.vertex (cutRayEscapeBound r vs))
      (r.vertex (cutRayEscapeBound r vs + k)) := by
  let b := cutRayEscapeBound r vs
  change OmegaFiniteCutReach TreeN.zero vs (r.vertex b) (r.vertex (b + k))
  induction k with
  | nil =>
    change OmegaFiniteCutReach TreeN.zero vs (r.vertex b) (r.vertex (b + TreeN.zero))
    have h := cutRay_tail_avoids r vs TreeN.zero
    change ¬ InL (r.vertex (b + TreeN.zero)) vs at h
    rw [TreeN.add_zero] at h ⊢
    exact OmegaFiniteCutReach.refl _ h
  | cons c k ih =>
    cases c
    have hh := cutRay_tail_avoids r vs (TreeN.succ k)
    change ¬ InL (r.vertex (b + TreeN.succ k)) vs at hh
    change OmegaFiniteCutReach TreeN.zero vs (r.vertex b) (r.vertex (b + TreeN.succ k))
    rw [TreeN.add_succ] at hh ⊢
    exact OmegaFiniteCutReach.trans ih
      (cutRay_reach_adjacent vs (r.adjacent (b+k)) (cutRay_tail_avoids r vs k) hh)

theorem cutRay_tails_connected (r : CutRay0) (vs : List CutRayNode) (k l : TreeN) :
    OmegaFiniteCutReach TreeN.zero vs
      (r.vertex (cutRayEscapeBound r vs + k)) (r.vertex (cutRayEscapeBound r vs + l)) :=
  OmegaFiniteCutReach.trans (OmegaFiniteCutReach.reverse (cutRay_tail_reach r vs k))
    (cutRay_tail_reach r vs l)

theorem omegaUndirectedRay_admissible_constructive_zero (r : CutRay0) :
    OmegaUndirectedTailAdmissible r := by
  intro vs
  exact ⟨cutRayEscapeBound r vs, cutRay_tail_avoids r vs, cutRay_tails_connected r vs⟩

end LocalStar.Rootless
