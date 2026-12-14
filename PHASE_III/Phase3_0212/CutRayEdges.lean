import Rootless_Ends.H1e7aUndirectedTailAdmissibility
import Rootless_Global.G38ConfluentExactSeparation
-- CL-81 (claim 4c98c01bccd845fcae848010e030ecda): accepted candidate CutRayEdges.lean, body verbatim.

open ListOps

namespace LocalStar.Rootless

def cutRayEdge {axis : TreeN} (r : OmegaUndirectedSimpleRay axis)
    (n : TreeN) : OmegaOrientedEdge axis :=
  let u := r.vertex n
  let v := r.vertex (TreeN.succ n)
  letI : DecidableEq (OmegaNode axis) := omegaNodeDecEq axis
  if omegaParent axis u = v then (v, omegaIncoming axis u)
  else (u, omegaIncoming axis v)

theorem cutRayEdge_incident {axis : TreeN} (r : OmegaUndirectedSimpleRay axis)
    (n : TreeN) :
    let e := cutRayEdge r n
    (e.1 = r.vertex n ∧ omegaStep axis e.1 e.2 = r.vertex (TreeN.succ n)) ∨
    (e.1 = r.vertex (TreeN.succ n) ∧ omegaStep axis e.1 e.2 = r.vertex n) := by
  let u := r.vertex n
  let v := r.vertex (TreeN.succ n)
  letI : DecidableEq (OmegaNode axis) := omegaNodeDecEq axis
  by_cases h : omegaParent axis u = v
  · right
    unfold cutRayEdge
    rw [ite_eq_left h]
    refine ⟨rfl, ?_⟩
    change omegaStep axis v (omegaIncoming axis u) = u
    rw [← h, omegaStep_parent]
  · left
    unfold cutRayEdge
    rw [ite_eq_right h]
    have hv : omegaParent axis v = u := (r.adjacent n).resolve_left h
    refine ⟨rfl, ?_⟩
    change omegaStep axis u (omegaIncoming axis v) = v
    rw [← hv, omegaStep_parent]

theorem cutRayEdge_injective {axis : TreeN} (r : OmegaUndirectedSimpleRay axis)
    {i j : TreeN} (h : cutRayEdge r i = cutRayEdge r j) : i = j := by
  have hi := cutRayEdge_incident r i
  have hj := cutRayEdge_incident r j
  change _ ∨ _ at hi hj
  rw [h] at hi
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact r.injective (hi.1.symm.trans hj.1)
  · have h₁ : i = TreeN.succ j := r.injective (hi.1.symm.trans hj.1)
    have h₂ : TreeN.succ i = j := r.injective (hi.2.symm.trans hj.2)
    exact (omegaTreeN_ne_succ_succ i (h₁.trans (congrArg TreeN.succ h₂.symm))).elim
  · have h₁ : i = TreeN.succ j := r.injective (hi.2.symm.trans hj.2)
    have h₂ : TreeN.succ i = j := r.injective (hi.1.symm.trans hj.1)
    exact (omegaTreeN_ne_succ_succ i (h₁.trans (congrArg TreeN.succ h₂.symm))).elim
  · exact r.injective (hi.2.symm.trans hj.2)

private abbrev CutNode := OmegaNode TreeN.zero
private abbrev Edge := OmegaOrientedEdge TreeN.zero
private abbrev Ray0 := OmegaUndirectedSimpleRay TreeN.zero

private def CutSide (e : Edge) (v : CutNode) : Prop :=
  OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) v

private theorem cutRayEdge_avoid_step (r : Ray0) (e : Edge) (j : TreeN)
    (hj : cutRayEdge r j ≠ e) :
    CutSide e (r.vertex j) ↔ CutSide e (r.vertex (TreeN.succ j)) := by
  let f := cutRayEdge r j
  have hp := omegaParent_step TreeN.zero f.1 f.2
  have hc := omegaIncoming_step TreeN.zero f.1 f.2
  have hd : (omegaParent TreeN.zero (omegaStep TreeN.zero f.1 f.2),
      omegaIncoming TreeN.zero (omegaStep TreeN.zero f.1 f.2)) ≠ e := by
    rw [hp, hc]
    exact hj
  have h := omegaCone_parent_iff_away_from_edge e (omegaStep TreeN.zero f.1 f.2) hd
  rw [hp] at h
  rcases cutRayEdge_incident r j with p | p
  · rw [p.2, p.1] at h
    exact h.symm
  · rw [p.2, p.1] at h
    exact h

private theorem cutRayEdge_avoid_segment (r : Ray0) (e : Edge) (a : TreeN)
    (n : TreeN) (h : ∀ k, TreeN.PathLT k n → cutRayEdge r (a + k) ≠ e) :
    CutSide e (r.vertex a) ↔ CutSide e (r.vertex (a + n)) := by
  induction n with
  | nil =>
    change CutSide e (r.vertex a) ↔ CutSide e (r.vertex (a + TreeN.zero))
    rw [TreeN.add_zero]
  | cons c n ih =>
    cases c
    change CutSide e (r.vertex a) ↔ CutSide e (r.vertex (a + TreeN.succ n))
    rw [TreeN.add_succ]
    exact (ih (fun k hk => h k (TreeN.lt_trans hk (TreeN.lt_succ_self n)))).trans
      (cutRayEdge_avoid_step r e (a+n) (h n (TreeN.lt_succ_self n)))

theorem cutRayEdge_separates_prefix (r : Ray0) (i n : TreeN) (hi : TreeN.PathLT i n) :
    let e := cutRayEdge r i
    omegaEdgeSeparatesTerminals e.1 e.2 (r.vertex TreeN.zero) (r.vertex n) := by
  let e := cutRayEdge r i
  have hpre : CutSide e (r.vertex TreeN.zero) ↔ CutSide e (r.vertex i) := by
    have h := cutRayEdge_avoid_segment r e TreeN.zero i (fun k hk he => by
      rw [TreeN.zero_add] at he
      exact TreeN.lt_irrefl _ ((cutRayEdge_injective r he) ▸ hk))
    rwa [TreeN.zero_add] at h
  obtain ⟨m, hm⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt hi)
  have hpost : CutSide e (r.vertex (TreeN.succ i)) ↔ CutSide e (r.vertex n) := by
    rw [hm]
    apply cutRayEdge_avoid_segment
    intro k _ hEq
    have hii : TreeN.PathLT i (TreeN.succ i + k) :=
      TreeN.lt_of_lt_of_le (TreeN.lt_succ_self i) (TreeN.le_add _ _)
    exact TreeN.lt_irrefl _ ((cutRayEdge_injective r hEq) ▸ hii)
  have hin : CutSide e (omegaStep TreeN.zero e.1 e.2) := ⟨[], rfl⟩
  have hout : ¬ CutSide e e.1 := omega_not_inCone_child_parent TreeN.zero e.1 e.2
  rcases cutRayEdge_incident r i with p | p
  · change e.1 = r.vertex i ∧ omegaStep TreeN.zero e.1 e.2 = r.vertex (TreeN.succ i) at p
    rw [p.1] at hout
    rw [p.2] at hin
    exact Or.inl ⟨fun h => hout (hpre.mp h), hpost.mp hin⟩
  · change e.1 = r.vertex (TreeN.succ i) ∧ omegaStep TreeN.zero e.1 e.2 = r.vertex i at p
    rw [p.1] at hout
    rw [p.2] at hin
    exact Or.inr ⟨hpre.mpr hin, fun h => hout (hpost.mpr h)⟩

end LocalStar.Rootless
