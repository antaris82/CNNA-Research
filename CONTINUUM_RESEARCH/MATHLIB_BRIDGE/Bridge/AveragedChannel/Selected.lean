import Bridge.AveragedChannel.Edge
import Bridge.RealEvaluation
import Bridge.FiniteIndexPort
import Phase3_0137.BranchingResolution
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Selected.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Selected.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison.IndexPort
open scoped BigOperators
namespace CNNA.CL89

abbrev arity (b : TreeN) := TreeN.succ (TreeN.succ b)

abbrev degree (b : TreeN) := count (arity b)

theorem degree_ge_two (b : TreeN) : 2 ≤ degree b := by
  change 2 ≤ b.length + 1 + 1
  omega

def SelectedHistory (b : TreeN) (e : p3emEdge) : Prop :=
  ∀ n : ℕ, TreeN.PathLT ((p3emParentEdge^[n]) e).2 (arity b)

abbrev Selected (b : TreeN) := {e : p3emEdge // SelectedHistory b e}

def selectedParent (b : TreeN) (e : Selected b) : Selected b :=
  ⟨p3emParentEdge e.val, fun n => by
    have h := e.property (n+1)
    rw [Function.iterate_succ_apply] at h
    exact h⟩

def selectedChild (b : TreeN) (i : Fin (degree b)) (e : Selected b) : Selected b :=
  ⟨p3emChildEdge (decode i).idx e.val, fun n => by
    cases n with
    | zero => exact (decode i).lt
    | succ n =>
      rw [Function.iterate_succ_apply, p3em_parent_child]
      exact e.property n⟩

def selectedLabel (b : TreeN) (e : Selected b) : Fin (degree b) :=
  encode ⟨e.val.2, e.property 0⟩

theorem selectedLabel_child (b : TreeN) (i : Fin (degree b)) (e : Selected b) :
    selectedLabel b (selectedChild b i e) = i := by
  exact encode_decode i

theorem selectedParent_child (b : TreeN) (i : Fin (degree b)) (e : Selected b) :
    selectedParent b (selectedChild b i e) = e := by
  apply Subtype.ext
  exact p3em_parent_child _ _

theorem selectedChild_parent (b : TreeN) (e : Selected b) :
    selectedChild b (selectedLabel b e) (selectedParent b e) = e := by
  apply Subtype.ext
  have hh : (decode (selectedLabel b e)).idx = e.val.2 :=
    congrArg Child.idx (decode_encode (⟨e.val.2, e.property 0⟩ : Child (arity b)))
  change p3emChildEdge (decode (selectedLabel b e)).idx (p3emParentEdge e.val) = e.val
  rw [hh, p3em_child_parent]

def childEquiv (b : TreeN) : Fin (degree b) × Selected b ≃ Selected b where
  toFun ie := selectedChild b ie.1 ie.2
  invFun e := (selectedLabel b e, selectedParent b e)
  left_inv ie := Prod.ext (selectedLabel_child b ie.1 ie.2) (selectedParent_child b ie.1 ie.2)
  right_inv := selectedChild_parent b

theorem spine_history (b : TreeN) (z : TreeZ) :
    SelectedHistory b ((OmegaNode.spine z : OmegaNode TreeN.zero), TreeN.zero) := by
  intro n
  induction n generalizing z with
  | zero => exact TreeN.zero_lt_succ _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (z + -TreeZ.oneZ)

instance selectedNonempty (b : TreeN) : Nonempty (Selected b) :=
  ⟨⟨((OmegaNode.spine TreeZ.zeroZ : OmegaNode TreeN.zero),TreeN.zero), spine_history b _⟩⟩

noncomputable instance selectedDecEq (b : TreeN) : DecidableEq (Selected b) :=
  Classical.decEq _

noncomputable abbrev selectedH (b : TreeN) := H (Selected b)

noncomputable def selectedOperators (b : TreeN) (i : Fin (degree b)) :
    selectedH b →L[ℂ] selectedH b :=
  child (childEquiv b) i

theorem selected_relations (b : TreeN) : ChildRelations (selectedOperators b) :=
  child_relations (childEquiv b)

theorem selected_complete (b : TreeN) : CompleteChild (selectedOperators b) :=
  child_complete (childEquiv b)

theorem selected_back_coords (b : TreeN) (i : Fin (degree b)) (x : selectedH b)
    (e : Selected b) :
    (star (selectedOperators b i) x) e = x (selectedChild b i e) :=
  back_coord (childEquiv b) i x e

end CNNA.CL89
