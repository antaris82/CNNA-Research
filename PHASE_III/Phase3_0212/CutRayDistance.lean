import Phase3_0212.CutRayEdges
import Rootless_Global.G45ComputedConfluentGeodesic
import Foundation.Algebra
-- CL-81 (claim 4c98c01bccd845fcae848010e030ecda): accepted candidate CutRayDistance.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open ListOps CSR CRing TField TOField
namespace LocalStar.Rootless

abbrev CutRay0 := OmegaUndirectedSimpleRay TreeN.zero
abbrev CutRayNode := OmegaNode TreeN.zero
private abbrev CutRayEdge0 := OmegaOrientedEdge TreeN.zero

def cutRayPrefixEdges (r : CutRay0) : TreeN → List CutRayEdge0
  | [] => []
  | _ :: n => cutRayEdge r n :: cutRayPrefixEdges r n

theorem cutRayPrefixEdges_count (r : CutRay0) (n : TreeN) :
    countL (cutRayPrefixEdges r n) = n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change TreeN.succ (countL (cutRayPrefixEdges r n)) = TreeN.succ n
    rw [ih]

theorem cutRayPrefixEdges_mem (r : CutRay0) (n : TreeN) (e : CutRayEdge0) :
    InL e (cutRayPrefixEdges r n) ↔
      ∃ i : TreeN, TreeN.PathLT i n ∧ e = cutRayEdge r i := by
  induction n with
  | nil =>
    constructor
    · intro h
      exact h.elim
    · intro ⟨i,hi,_⟩
      exact (TreeN.not_lt_zero i hi).elim
  | cons c n ih =>
    cases c
    change (e = cutRayEdge r n ∨ InL e (cutRayPrefixEdges r n)) ↔
      ∃ i : TreeN, TreeN.PathLT i (TreeN.succ n) ∧ e = cutRayEdge r i
    constructor
    · intro h
      cases h with
      | inl he => exact ⟨n, TreeN.lt_succ_self n, he⟩
      | inr ht =>
        obtain ⟨i, hi, he⟩ := ih.mp ht
        exact ⟨i, TreeN.lt_trans hi (TreeN.lt_succ_self n), he⟩
    · intro ⟨i,hi,he⟩
      have hle : TreeN.PathLE i n := TreeN.le_of_lt_succ hi
      cases TreeN.compare i n with
      | lt hlt => exact Or.inr (ih.mpr ⟨i,hlt,he⟩)
      | eq heq => exact Or.inl (heq ▸ he)
      | gt hgt => exact (TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le hgt hle)).elim

theorem cutRayPrefixEdges_nodup (r : CutRay0) (n : TreeN) :
    NodupL (cutRayPrefixEdges r n) := by
  induction n with
  | nil => trivial
  | cons c n ih =>
    cases c
    refine ⟨?_,ih⟩
    intro ht
    obtain ⟨i,hi,he⟩ := (cutRayPrefixEdges_mem r n (cutRayEdge r n)).mp ht
    exact TreeN.lt_irrefl _ ((cutRayEdge_injective r he).symm ▸ hi)

theorem cutRayPrefixEdges_in_geodesic (r : CutRay0) (n : TreeN)
    (e : CutRayEdge0) (he : InL e (cutRayPrefixEdges r n)) :
    let p := omegaComputedConfluentPath (r.vertex TreeN.zero) (r.vertex n)
    InL e (appL (omegaUpEdges (r.vertex TreeN.zero) p.leftLength)
      (omegaUpEdges (r.vertex n) p.rightLength)) := by
  let p := omegaComputedConfluentPath (r.vertex TreeN.zero) (r.vertex n)
  obtain ⟨i,hi,heq⟩ := (cutRayPrefixEdges_mem r n e).mp he
  subst e
  exact omegaConfluentPath_separating_edge_on_path _ _ p _ (cutRayEdge_separates_prefix r i n hi)

private theorem cutRay_count_append {α : Type} (l m : List α) :
    countL (appL l m) = countL l + countL m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change TreeN.succ (countL (appL l m)) = TreeN.succ (countL l + countL m)
    rw [ih]

private theorem cutRay_sum_ones (l : List CutRayEdge0) :
    sumL l (fun _ => (𝟙 : QStar)) = natCast (countL l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 𝟙 + sumL l (fun _ => (𝟙 : QStar)) = natCast (TreeN.one + countL l)
    rw [ih, natCast_add, natCast_one]

private theorem cutRay_count_mono {l m : List CutRayEdge0} (hl : NodupL l) (hm : NodupL m)
    (hsub : ∀ e, InL e l → InL e m) : TreeN.PathLE (countL l) (countL m) := by
  let f : CutRayEdge0 → QStar := fun e => ind (memB e l)
  have he : sumL l (fun _ => (𝟙 : QStar)) = sumL m f := by
    calc
      _ = sumL l f := by
        apply sumL_congr
        intro e h
        change 𝟙 = ind (K := QStar) (memB e l)
        rw [memB_true h, ind_true]
      _ = _ := sumL_sub_carrier hl hm hsub (fun e _ h => by
        change ind (K := QStar) (memB e l) = 𝟘
        rw [memB_false h, ind_false])
  apply TreeQ.pathLE_of_natCast_le (α := ChildOmega)
  rw [← cutRay_sum_ones l, ← cutRay_sum_ones m, he]
  apply sumL_le
  intro e _
  change ind (K := QStar) (memB e l) ≤ 𝟙
  cases h : memB e l with
  | false => rw [ind_false]; exact le_of_lt zero_lt_one
  | true => rw [ind_true]; exact le_refl _

theorem cutRay_index_le_distance (r : CutRay0) (n : TreeN) :
    TreeN.PathLE n (omegaComputedDistance (r.vertex TreeN.zero) (r.vertex n)) := by
  let u := r.vertex TreeN.zero
  let v := r.vertex n
  let p := omegaComputedConfluentPath u v
  let es := appL (omegaUpEdges u p.leftLength) (omegaUpEdges v p.rightLength)
  have h := cutRay_count_mono (cutRayPrefixEdges_nodup r n)
    (omegaConfluentPath_edges_nodup u v p) (cutRayPrefixEdges_in_geodesic r n)
  rw [cutRayPrefixEdges_count] at h
  change TreeN.PathLE n (countL es) at h
  have he : countL es = omegaComputedDistance u v := by
    unfold es
    rw [cutRay_count_append, omegaUpEdges_count, omegaUpEdges_count]
    rfl
  rwa [he] at h

end LocalStar.Rootless
