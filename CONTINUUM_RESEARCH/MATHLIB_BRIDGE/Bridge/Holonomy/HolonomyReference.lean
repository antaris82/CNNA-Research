import Rootless_Global.G656HaarMarkedHolonomyFrame
import Rootless_Ends.H1e5aBackwardRaySimple
import Bridge.FiniteIndexPort
import Bridge.RealEvaluation
-- CL-39 (claim 3ab7a935d9544b1c86d84ce981d1ef16): accepted candidate HolonomyReference.lean, body verbatim; integrated as comparison module Bridge.Holonomy.HolonomyReference.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TOField ListOps TreeR
open LocalStar LocalStar.Rootless Energy

namespace CNNAComparison

local notation "N" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "B" => omegaHaarCompletion_pair

private theorem inL_list {α : Type} (x : α) (l : List α) : InL x l ↔ x ∈ l := by
    induction l with
    | nil => exact ⟨False.elim, fun h => (List.not_mem_nil h).elim⟩
    | cons a l ih =>
      change (x = a ∨ InL x l) ↔ x ∈ a :: l
      rw [List.mem_cons, ih]

def holonomyExternalEdge (v : N) (n : ℕ) : E :=
    (omegaParentIter TreeN.zero v (IndexPort.path n), TreeN.zero)

theorem holonomy_external_edge_injective (v : N) : Function.Injective (holonomyExternalEdge v) := by
    intro m n h
    have hh := omegaParentIter_injective TreeN.zero v (congrArg Prod.fst h)
    have hc := congrArg IndexPort.count hh
    rw [IndexPort.count_path, IndexPort.count_path] at hc
    exact hc

theorem holonomy_reference_edges (v : N) (c : TreeN) (M : r173Marking c) :
    ∃ e f : E, e ≠ f ∧
      (∀ k ∈ [e,f], ¬ InL k (r164MarkedShellEdges v M.left) ∧
        ¬ InL k (r164MarkedShellEdges (omegaStep TreeN.zero v c) M.right)) := by
    classical
    let bad := ((r164MarkedShellEdges v M.left) ++
      (r164MarkedShellEdges (omegaStep TreeN.zero v c) M.right)).toFinset
    have escape (b : Finset E) : ∃ e : E, e ∉ b := by
      have hb : {n : ℕ | holonomyExternalEdge v n ∈ b}.Finite :=
        b.finite_toSet.preimage (holonomy_external_edge_injective v).injOn
      obtain ⟨n,hn⟩ := hb.exists_notMem
      exact ⟨_,hn⟩
    obtain ⟨e,he⟩ := escape bad
    obtain ⟨f,hf⟩ := escape (insert e bad)
    have hf' : f ∉ bad := fun h => hf (Finset.mem_insert_of_mem h)
    have hne : e ≠ f := fun h => hf (Finset.mem_insert.mpr (Or.inl h.symm))
    refine ⟨e,f,hne,?_⟩
    intro k hk
    have hk' : k ∉ bad := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact he
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact hf'
        · exact (List.not_mem_nil hk).elim
    constructor
    · intro h
      exact hk' (List.mem_toFinset.mpr (List.mem_append_left _ ((inL_list _ _).mp h)))
    · intro h
      exact hk' (List.mem_toFinset.mpr (List.mem_append_right _ ((inL_list _ _).mp h)))

theorem holonomy_reference_orthogonal (p v : N) (c : TreeN) (M : r173Marking c) (e : E)
    (he : ¬ InL e (r164MarkedShellEdges v M.left))
    (hf : ¬ InL e (r164MarkedShellEdges (omegaStep TreeN.zero v c) M.right))
    (U : R174Vector p) (hU : r173MarkingMember p v c M U) : B p U (r163EdgeUnit p e) = 𝟘 := by
    obtain ⟨x,y,rfl⟩ := hU
    have ha : B p (r173MarkingA p v c M) (r163EdgeUnit p e) = 𝟘 :=
      r164ShellProjection_coord_out p _ (r164MarkedShell_nodup v _ M.left_nodup) _ _ _ e he
    have hb : B p (r173MarkingB p v c M) (r163EdgeUnit p e) = 𝟘 :=
      r164ShellProjection_coord_out p _ (r164MarkedShell_nodup _ _ M.right_nodup) _ _ _ e hf
    rw [r169Frame_pair_left,ha,hb,CSR.mul_zero,CSR.mul_zero,CSR.add_zero]

theorem holonomy_marked_frame_with_actual_reference (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ A B' : R174Vector p, ∃ e f : E, r170OrthonormalFrame p A B' ∧
      r170OrthonormalFrame p (r163EdgeUnit p e) (r163EdgeUnit p f) ∧
      (∀ U, r171FrameMember p A B' U ↔ r173MarkingMember p v c M U) ∧
      (∀ U, r173MarkingMember p v c M U → B p U (r163EdgeUnit p e) = 𝟘 ∧
        B p U (r163EdgeUnit p f) = 𝟘) ∧
      ∀ H : R165Endo p, r173Holonomy p v c M H →
        ∃ q : r173RotationCoord, r173RotationUnit q ∧ ∀ x y : R175Scalar,
          H (r169Frame p A B' x y) = r173RotationAction p A B' q (r169Frame p A B' x y) := by
    obtain ⟨A,B',hAB,hmem,hr⟩ := r176Marked_holonomy_rotation p v c M
    obtain ⟨e,f,hef,he⟩ := holonomy_reference_edges v c M
    have h1 := he e List.mem_cons_self
    have h2 := he f (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨A,B',e,f,hAB,⟨r163EdgeUnit_pair_self p e,r163EdgeUnit_pair_self p f,
      r163EdgeUnit_pair_distinct p f e hef⟩,hmem,?_,hr⟩
    intro U hU
    exact ⟨holonomy_reference_orthogonal p v c M e h1.1 h1.2 U hU,
      holonomy_reference_orthogonal p v c M f h2.1 h2.2 U hU⟩

end CNNAComparison
