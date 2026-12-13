import Rootless_Global.G0tPrimitiveEdgeCut

open ListOps

namespace LocalStar
namespace Rootless

inductive OmegaDataWalk (axis : TreeN) : OmegaNode axis → OmegaNode axis → Type where
  | refl (v : OmegaNode axis) : OmegaDataWalk axis v v
  | forward (v : OmegaNode axis) (c : TreeN) :
      OmegaDataWalk axis v (omegaStep axis v c)
  | reverse {u v : OmegaNode axis} :
      OmegaDataWalk axis u v → OmegaDataWalk axis v u
  | trans {u v w : OmegaNode axis} :
      OmegaDataWalk axis u v → OmegaDataWalk axis v w → OmegaDataWalk axis u w

theorem omegaDataWalk_reaches (axis : TreeN)
    {u v : OmegaNode axis} (p : OmegaDataWalk axis u v) :
    OmegaReach axis u v := by
  induction p with
  | refl v => exact OmegaReach.refl v
  | forward v c => exact OmegaReach.forward v c
  | reverse _ ih => exact OmegaReach.reverse ih
  | trans _ _ ih₁ ih₂ => exact OmegaReach.trans ih₁ ih₂

theorem omegaDataWalk_of_reach (axis : TreeN)
    {u v : OmegaNode axis} (p : OmegaReach axis u v) :
    Nonempty (OmegaDataWalk axis u v) := by
  induction p with
  | refl v => exact ⟨OmegaDataWalk.refl v⟩
  | forward v c => exact ⟨OmegaDataWalk.forward v c⟩
  | reverse _ ih =>
      obtain ⟨q⟩ := ih
      exact ⟨OmegaDataWalk.reverse q⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨q⟩ := ih₁
      obtain ⟨r⟩ := ih₂
      exact ⟨OmegaDataWalk.trans q r⟩

def omegaDataWalkEdges (axis : TreeN)
    {u v : OmegaNode axis} : OmegaDataWalk axis u v → List (OmegaOrientedEdge axis)
  | .refl _ => []
  | .forward v c => [(v, c)]
  | .reverse p => omegaDataWalkEdges axis p
  | .trans p q => appL (omegaDataWalkEdges axis p) (omegaDataWalkEdges axis q)

theorem omegaDataWalkEdges_avoid (axis : TreeN) (cut : OmegaNode axis)
    (cutDir : TreeN) {u v : OmegaNode axis} (p : OmegaDataWalk axis u v) :
    ¬ InL (cut, cutDir) (omegaDataWalkEdges axis p) →
      OmegaAvoidReach axis cut cutDir u v := by
  induction p with
  | refl v =>
      intro _
      exact OmegaAvoidReach.refl v
  | forward v c =>
      intro hnot
      change ¬ InL (cut, cutDir) ([(v, c)] : List (OmegaOrientedEdge axis)) at hnot
      apply OmegaAvoidReach.forward
      letI : DecidableEq (OmegaNode axis) := omegaNodeDecEq axis
      by_cases hv : v = cut
      · right
        intro hc
        apply hnot
        subst v
        subst c
        exact Or.inl rfl
      · exact Or.inl hv
  | reverse p ih =>
      intro hnot
      exact OmegaAvoidReach.reverse (ih hnot)
  | trans p q ih₁ ih₂ =>
      intro hnot
      change ¬ InL (cut, cutDir)
        (appL (omegaDataWalkEdges axis p) (omegaDataWalkEdges axis q)) at hnot
      have hnF : ¬ InL (cut, cutDir) (omegaDataWalkEdges axis p) := by
        intro he
        exact hnot (inL_appL_left (omegaDataWalkEdges axis q) he)
      have hnG : ¬ InL (cut, cutDir) (omegaDataWalkEdges axis q) := by
        intro he
        exact hnot (inL_appL_right (omegaDataWalkEdges axis p) he)
      exact OmegaAvoidReach.trans (ih₁ hnF) (ih₂ hnG)

theorem omegaDataWalkEdges_crossing_mem (cut : OmegaNode TreeN.zero)
    (cutDir : TreeN) {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v)
    (hu : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) u)
    (hv : OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) v) :
    InL (cut, cutDir) (omegaDataWalkEdges TreeN.zero p) := by
  cases hm : memB (cut, cutDir) (omegaDataWalkEdges TreeN.zero p) with
  | true =>
      exact (memB_iff (cut, cutDir) (omegaDataWalkEdges TreeN.zero p)).mp hm
  | false =>
      have hnot : ¬ InL (cut, cutDir) (omegaDataWalkEdges TreeN.zero p) := by
        intro he
        have ht := (memB_iff (cut, cutDir) (omegaDataWalkEdges TreeN.zero p)).mpr he
        rw [hm] at ht
        cases ht
      have ha := omegaDataWalkEdges_avoid TreeN.zero cut cutDir p hnot
      have he := omega_inCone_avoid_iff TreeN.zero cut cutDir ha
      exact (hu (he.mpr hv)).elim

theorem omegaDataWalkEdges_crossing_mem_reverse (cut : OmegaNode TreeN.zero)
    (cutDir : TreeN) {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v)
    (hu : OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) u)
    (hv : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) v) :
    InL (cut, cutDir) (omegaDataWalkEdges TreeN.zero p) := by
  exact omegaDataWalkEdges_crossing_mem cut cutDir (OmegaDataWalk.reverse p) hv hu

theorem omega_finite_separating_edges (u v : OmegaNode TreeN.zero) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero),
      ∀ (cut : OmegaNode TreeN.zero) (cutDir : TreeN),
        ((¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) u ∧
            OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) v) ∨
          (OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) u ∧
            ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) v)) →
          InL (cut, cutDir) F := by
  obtain ⟨p⟩ := omegaDataWalk_of_reach TreeN.zero (omega_primitive_connected u v)
  refine ⟨omegaDataWalkEdges TreeN.zero p, ?_⟩
  intro cut cutDir h
  cases h with
  | inl h => exact omegaDataWalkEdges_crossing_mem cut cutDir p h.1 h.2
  | inr h => exact omegaDataWalkEdges_crossing_mem_reverse cut cutDir p h.1 h.2

def omegaEdgeSeparatesTerminals (cut : OmegaNode TreeN.zero)
    (cutDir : TreeN) (u v : OmegaNode TreeN.zero) : Prop :=
  (¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) u ∧
      OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) v) ∨
    (OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) u ∧
      ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero cut cutDir) v)

theorem omegaEdgeSeparatesTerminals_symm (cut : OmegaNode TreeN.zero)
    (cutDir : TreeN) (u v : OmegaNode TreeN.zero)
    (h : omegaEdgeSeparatesTerminals cut cutDir u v) :
    omegaEdgeSeparatesTerminals cut cutDir v u := by
  cases h with
  | inl h => exact Or.inr ⟨h.2, h.1⟩
  | inr h => exact Or.inl ⟨h.2, h.1⟩

theorem omegaEdgeSeparatesTerminals_irrefl (cut : OmegaNode TreeN.zero)
    (cutDir : TreeN) (u : OmegaNode TreeN.zero) :
    ¬ omegaEdgeSeparatesTerminals cut cutDir u u := by
  intro h
  cases h with
  | inl h => exact h.1 h.2
  | inr h => exact h.2 h.1

theorem omega_finite_anchor_separating_edges (u : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero),
      ∀ v, InL v vs → ∀ cut cutDir,
        omegaEdgeSeparatesTerminals cut cutDir u v → InL (cut, cutDir) F := by
  induction vs with
  | nil =>
      refine ⟨[], ?_⟩
      intro v hv
      exact hv.elim
  | cons v vs ih =>
      obtain ⟨F, hF⟩ := omega_finite_separating_edges u v
      obtain ⟨G, hG⟩ := ih
      refine ⟨appL F G, ?_⟩
      intro w hw cut cutDir hs
      cases hw with
      | inl he =>
          subst w
          exact inL_appL_left G (hF cut cutDir hs)
      | inr hw =>
          exact inL_appL_right F (hG w hw cut cutDir hs)

theorem omega_finite_terminal_separating_edges
    (vs : List (OmegaNode TreeN.zero)) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero),
      ∀ u, InL u vs → ∀ v, InL v vs → ∀ cut cutDir,
        omegaEdgeSeparatesTerminals cut cutDir u v → InL (cut, cutDir) F := by
  induction vs with
  | nil =>
      refine ⟨[], ?_⟩
      intro u hu
      exact hu.elim
  | cons v vs ih =>
      obtain ⟨F, hF⟩ := omega_finite_anchor_separating_edges v vs
      obtain ⟨G, hG⟩ := ih
      refine ⟨appL F G, ?_⟩
      intro a ha b hb cut cutDir hs
      cases ha with
      | inl ha =>
          subst a
          cases hb with
          | inl hb =>
              subst b
              exact (omegaEdgeSeparatesTerminals_irrefl cut cutDir v hs).elim
          | inr hb =>
              exact inL_appL_left G (hF b hb cut cutDir hs)
      | inr ha =>
          cases hb with
          | inl hb =>
              subst b
              exact inL_appL_left G (hF a ha cut cutDir
                (omegaEdgeSeparatesTerminals_symm cut cutDir a v hs))
          | inr hb =>
              exact inL_appL_right F (hG a ha b hb cut cutDir hs)

theorem omega_nodup_finite_terminal_separating_edges
    (vs : List (OmegaNode TreeN.zero)) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      ∀ u, InL u vs → ∀ v, InL v vs → ∀ cut cutDir,
        omegaEdgeSeparatesTerminals cut cutDir u v → InL (cut, cutDir) F := by
  obtain ⟨F, hF⟩ := omega_finite_terminal_separating_edges vs
  refine ⟨FTree.dedupL F, FTree.nodup_dedupL F, ?_⟩
  intro u hu v hv cut cutDir hs
  exact (FTree.mem_dedupL F (cut, cutDir)).mpr (hF u hu v hv cut cutDir hs)

end Rootless
end LocalStar
