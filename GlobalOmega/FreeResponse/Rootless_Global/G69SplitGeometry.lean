import Rootless_Global.G50ComputedTerminalHull
import Rootless_Global.G0rFiniteEnergyLists

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaComputedHull_terminal_set_congr
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (h : ∀ v, InL v vs ↔ InL v ws)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      InL e (omegaComputedTerminalHullEdges anchor ws) := by
  constructor
  · intro he
    obtain ⟨v, hv, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mp he
    exact (omegaComputedTerminalHullEdges_mem_iff_anchor anchor ws e).mpr
      ⟨v, (h v).mp hv, hs⟩
  · intro he
    obtain ⟨v, hv, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor ws e).mp he
    exact (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mpr
      ⟨v, (h v).mpr hv, hs⟩

theorem omegaComputedHull_terminal_anchor_invariant
    (anchor other : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (ho : InL other vs)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      InL e (omegaComputedTerminalHullEdges other vs) := by
  exact (omegaComputedTerminalHullEdges_mem_iff anchor vs ha e).trans
    (omegaComputedTerminalHullEdges_mem_iff other vs ho e).symm

theorem omegaComputedHull_energy_anchor_invariant
    (anchor other : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (ho : InL other vs)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) =
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges other vs) := by
  apply omegaEnergyOn_perm TreeN.zero U
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaComputedTerminalHullEdges other vs)
    (omegaComputedTerminalHullEdges_nodup anchor vs)
    (omegaComputedTerminalHullEdges_nodup other vs)
  intro e
  exact omegaComputedHull_terminal_anchor_invariant anchor other vs ha ho e

theorem omegaComputedHull_appL_mem
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor (appL vs ws)) ↔
      InL e (omegaComputedTerminalHullEdges anchor vs) ∨
        InL e (omegaComputedTerminalHullEdges anchor ws) := by
  constructor
  · intro he
    obtain ⟨v, hv, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor (appL vs ws) e).mp he
    cases inL_appL_cases vs ws hv with
    | inl hv =>
        exact Or.inl ((omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mpr
          ⟨v, hv, hs⟩)
    | inr hv =>
        exact Or.inr ((omegaComputedTerminalHullEdges_mem_iff_anchor anchor ws e).mpr
          ⟨v, hv, hs⟩)
  · intro he
    apply (omegaComputedTerminalHullEdges_mem_iff_anchor anchor (appL vs ws) e).mpr
    cases he with
    | inl he =>
        obtain ⟨v, hv, hs⟩ :=
          (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mp he
        exact ⟨v, inL_appL_left ws hv, hs⟩
    | inr he =>
        obtain ⟨v, hv, hs⟩ :=
          (omegaComputedTerminalHullEdges_mem_iff_anchor anchor ws e).mp he
        exact ⟨v, inL_appL_right vs hv, hs⟩

theorem omegaComputedHull_appL_energy_of_disjoint
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (hdisjoint : ∀ e,
      InL e (omegaComputedTerminalHullEdges anchor vs) →
      InL e (omegaComputedTerminalHullEdges anchor ws) → False)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor (appL vs ws)) =
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) +
        omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor ws) := by
  let A := omegaComputedTerminalHullEdges anchor vs
  let B := omegaComputedTerminalHullEdges anchor ws
  have hab : NodupL (appL A B) :=
    nodup_appL_of_disj A B
      (omegaComputedTerminalHullEdges_nodup anchor vs)
      (omegaComputedTerminalHullEdges_nodup anchor ws) hdisjoint
  calc
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor (appL vs ws)) =
        omegaEnergyOn TreeN.zero U (appL A B) := by
          apply omegaEnergyOn_perm TreeN.zero U
            (omegaComputedTerminalHullEdges anchor (appL vs ws)) (appL A B)
            (omegaComputedTerminalHullEdges_nodup anchor (appL vs ws)) hab
          intro e
          constructor
          · intro he
            cases (omegaComputedHull_appL_mem anchor vs ws e).mp he with
            | inl h => exact inL_appL_left B h
            | inr h => exact inL_appL_right A h
          · intro he
            apply (omegaComputedHull_appL_mem anchor vs ws e).mpr
            exact inL_appL_cases A B he
    _ = omegaEnergyOn TreeN.zero U A + omegaEnergyOn TreeN.zero U B :=
      omegaEnergyOn_appL TreeN.zero U A B

theorem omegaComputedHull_groups_mem
    (anchor : OmegaNode TreeN.zero)
    (groups : List (List (OmegaNode TreeN.zero)))
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor (bindL (fun group => group) groups)) ↔
      ∃ group, InL group groups ∧
        InL e (omegaComputedTerminalHullEdges anchor group) := by
  constructor
  · intro he
    obtain ⟨v, hv, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor _ e).mp he
    obtain ⟨group, hg, hv⟩ :=
      (inL_bindL_iff (fun group : List (OmegaNode TreeN.zero) => group) groups v).mp hv
    exact ⟨group, hg,
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor group e).mpr ⟨v, hv, hs⟩⟩
  · intro h
    obtain ⟨group, hg, he⟩ := h
    obtain ⟨v, hv, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor group e).mp he
    apply (omegaComputedTerminalHullEdges_mem_iff_anchor anchor _ e).mpr
    exact ⟨v,
      (inL_bindL_iff (fun group : List (OmegaNode TreeN.zero) => group) groups v).mpr
        ⟨group, hg, hv⟩, hs⟩

theorem omegaComputedHull_groups_energy_of_nodup
    (anchor : OmegaNode TreeN.zero)
    (groups : List (List (OmegaNode TreeN.zero)))
    (hdisjoint : NodupL (bindL (omegaComputedTerminalHullEdges anchor) groups))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges anchor (bindL (fun group => group) groups)) =
      sumL groups (fun group =>
        omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor group)) := by
  calc
    omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges anchor (bindL (fun group => group) groups)) =
      omegaEnergyOn TreeN.zero U
        (bindL (omegaComputedTerminalHullEdges anchor) groups) := by
          apply omegaEnergyOn_perm TreeN.zero U
            (omegaComputedTerminalHullEdges anchor (bindL (fun group => group) groups))
            (bindL (omegaComputedTerminalHullEdges anchor) groups)
            (omegaComputedTerminalHullEdges_nodup anchor _) hdisjoint
          intro e
          exact (omegaComputedHull_groups_mem anchor groups e).trans
            (inL_bindL_iff (omegaComputedTerminalHullEdges anchor) groups e).symm
    _ = sumL groups (fun group =>
          omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor group)) := by
          change sumL (bindL (omegaComputedTerminalHullEdges anchor) groups)
              (omegaEdgeCost TreeN.zero U) =
            sumL groups (fun group => sumL (omegaComputedTerminalHullEdges anchor group)
              (omegaEdgeCost TreeN.zero U))
          exact sumL_bindL (omegaComputedTerminalHullEdges anchor) groups
            (omegaEdgeCost TreeN.zero U)

theorem omegaComputedHull_groups_energy_deduplicated
    (anchor : OmegaNode TreeN.zero)
    (groups : List (List (OmegaNode TreeN.zero)))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges anchor (bindL (fun group => group) groups)) =
      omegaEnergyOn TreeN.zero U
        (FTree.dedupL (bindL (omegaComputedTerminalHullEdges anchor) groups)) := by
  apply omegaEnergyOn_perm TreeN.zero U
    (omegaComputedTerminalHullEdges anchor (bindL (fun group => group) groups))
    (FTree.dedupL (bindL (omegaComputedTerminalHullEdges anchor) groups))
    (omegaComputedTerminalHullEdges_nodup anchor _)
    (FTree.nodup_dedupL _)
  intro e
  exact (omegaComputedHull_groups_mem anchor groups e).trans
    ((inL_bindL_iff (omegaComputedTerminalHullEdges anchor) groups e).symm.trans
      (FTree.mem_dedupL (bindL (omegaComputedTerminalHullEdges anchor) groups) e).symm)

theorem omegaComputedHull_one_child_mem_iff
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v c]) ↔
      e = (v, c) := by
  constructor
  · intro he
    obtain ⟨w, hw, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor v [omegaStep TreeN.zero v c] e).mp he
    change w = omegaStep TreeN.zero v c ∨ False at hw
    have hw' : w = omegaStep TreeN.zero v c := by
      cases hw with
      | inl hw => exact hw
      | inr hw => exact hw.elim
    subst hw'
    obtain ⟨p, d⟩ := e
    letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
    by_cases hp : v = p
    · subst p
      by_cases hcd : c = d
      · subst d
        rfl
      · have ha : OmegaAvoidReach TreeN.zero v d v (omegaStep TreeN.zero v c) :=
          OmegaAvoidReach.forward v c (Or.inr hcd)
        have hc := omega_inCone_avoid_iff TreeN.zero v d ha
        cases hs with
        | inl hs => exact (hs.1 (hc.mpr hs.2)).elim
        | inr hs => exact (hs.2 (hc.mp hs.1)).elim
    · have ha : OmegaAvoidReach TreeN.zero p d v (omegaStep TreeN.zero v c) :=
        OmegaAvoidReach.forward v c (Or.inl hp)
      have hc := omega_inCone_avoid_iff TreeN.zero p d ha
      cases hs with
      | inl hs => exact (hs.1 (hc.mpr hs.2)).elim
      | inr hs => exact (hs.2 (hc.mp hs.1)).elim
  · intro he
    subst e
    apply (omegaComputedTerminalHullEdges_mem_iff_anchor v
      [omegaStep TreeN.zero v c] (v, c)).mpr
    refine ⟨omegaStep TreeN.zero v c, Or.inl rfl, ?_⟩
    exact Or.inl ⟨omega_not_inCone_child_parent TreeN.zero v c, ⟨[], rfl⟩⟩

theorem omegaComputedHull_distinct_children_disjoint
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d)
    (e : OmegaOrientedEdge TreeN.zero)
    (hc : InL e (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v c]))
    (hd : InL e (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v d])) : False := by
  have h1 := (omegaComputedHull_one_child_mem_iff v c e).mp hc
  have h2 := (omegaComputedHull_one_child_mem_iff v d e).mp hd
  exact hcd (congrArg Prod.snd (h1.symm.trans h2))

theorem omegaComputedHull_one_child_energy
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v c]) =
      omegaEdgeCost TreeN.zero U (v, c) := by
  have hn : NodupL ([(v, c)] : List (OmegaOrientedEdge TreeN.zero)) :=
    ⟨(fun h => h.elim), trivial⟩
  calc
    omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v c]) =
      omegaEnergyOn TreeN.zero U [(v, c)] := by
        apply omegaEnergyOn_perm TreeN.zero U _ _
          (omegaComputedTerminalHullEdges_nodup v _) hn
        intro e
        constructor
        · intro he
          exact Or.inl ((omegaComputedHull_one_child_mem_iff v c e).mp he)
        · intro he
          cases he with
          | inl he => exact (omegaComputedHull_one_child_mem_iff v c e).mpr he
          | inr he => exact he.elim
    _ = omegaEdgeCost TreeN.zero U (v, c) :=
      omegaEnergyOn_singleton TreeN.zero U (v, c)

theorem omegaComputedHull_two_children_energy
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges v
          [omegaStep TreeN.zero v c, omegaStep TreeN.zero v d]) =
      omegaEdgeCost TreeN.zero U (v, c) + omegaEdgeCost TreeN.zero U (v, d) := by
  have hdisjoint : ∀ e,
      InL e (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v c]) →
      InL e (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v d]) → False :=
    omegaComputedHull_distinct_children_disjoint v c d hcd
  have h := omegaComputedHull_appL_energy_of_disjoint v
    [omegaStep TreeN.zero v c] [omegaStep TreeN.zero v d] hdisjoint U
  change omegaEnergyOn TreeN.zero U
      (omegaComputedTerminalHullEdges v
        [omegaStep TreeN.zero v c, omegaStep TreeN.zero v d]) =
    omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v c]) +
      omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges v [omegaStep TreeN.zero v d]) at h
  rw [omegaComputedHull_one_child_energy v c U,
    omegaComputedHull_one_child_energy v d U] at h
  exact h

end Rootless
end LocalStar
