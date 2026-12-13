import Rootless_Global.G91InsertedJunctionProgress
import Rootless_Global.G72BaseCases

open ListOps

namespace LocalStar
namespace Rootless

/-- A constructive Boolean case split on the endpoints of a finite edge list.
    The left case is precisely the G72 fixed-edges base condition; the right
    case supplies an actual edge and a nonterminal endpoint. -/
theorem omegaHullEdges_fixed_or_unfixed_endpoint
    (vs : List (OmegaNode TreeN.zero))
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    (∀ e, InL e F →
       InL e.1 vs ∧ InL (omegaStep TreeN.zero e.1 e.2) vs) ∨
    (∃ w e, InL e F ∧
      (w = e.1 ∨ w = omegaStep TreeN.zero e.1 e.2) ∧
      ¬ InL w vs) := by
  induction F with
  | nil =>
      exact Or.inl (fun _ he => he.elim)
  | cons e F ih =>
      cases hl : memB e.1 vs with
      | false =>
          exact Or.inr ⟨e.1, e, Or.inl rfl, Or.inl rfl,
            (memB_false_iff e.1 vs).mp hl⟩
      | true =>
          have heleft : InL e.1 vs := (memB_iff e.1 vs).mp hl
          cases hr : memB (omegaStep TreeN.zero e.1 e.2) vs with
          | false =>
              exact Or.inr ⟨omegaStep TreeN.zero e.1 e.2,
                e, Or.inl rfl, Or.inr rfl,
                (memB_false_iff (omegaStep TreeN.zero e.1 e.2) vs).mp hr⟩
          | true =>
              have heright : InL (omegaStep TreeN.zero e.1 e.2) vs :=
                (memB_iff (omegaStep TreeN.zero e.1 e.2) vs).mp hr
              cases ih with
              | inl hfixed =>
                  apply Or.inl
                  intro f hf
                  cases hf with
                  | inl he =>
                      rw [he]
                      exact ⟨heleft, heright⟩
                  | inr hf => exact hfixed f hf
              | inr hbad =>
                  obtain ⟨w, f, hf, hend, hnot⟩ := hbad
                  exact Or.inr ⟨w, f, Or.inr hf, hend, hnot⟩

/-- Either G72 directly solves the fixed-edge case, or the actual computed
    hull supplies a nonterminal junction on which G91/G90 can recurse. -/
theorem omegaComputedHull_fixed_or_split
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) :
    (∀ e, InL e (omegaComputedTerminalHullEdges anchor vs) →
      InL e.1 vs ∧ InL (omegaStep TreeN.zero e.1 e.2) vs) ∨
    (∃ w, OmegaComputedHullVertex anchor vs w ∧ ¬ InL w vs) := by
  cases omegaHullEdges_fixed_or_unfixed_endpoint vs
      (omegaComputedTerminalHullEdges anchor vs) with
  | inl h => exact Or.inl h
  | inr h =>
      obtain ⟨w, e, he, hend, hnot⟩ := h
      exact Or.inr ⟨w, Or.inr ⟨e, he, hend⟩, hnot⟩

/-- The finite search produces an actual free response in the base case,
    or returns a geometrically certified interior junction. -/
theorem omegaComputedHull_base_response_or_split
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) :
    (∃ U E, OmegaFiniteFreeResponse vs g U E) ∨
    (∃ w, OmegaComputedHullVertex anchor vs w ∧ ¬ InL w vs) := by
  cases omegaComputedHull_fixed_or_split anchor vs with
  | inl hfixed =>
      exact Or.inl ⟨_, _, omegaComputedHull_fixedEdges_freeResponse
        anchor vs g hfixed⟩
  | inr hsplit => exact Or.inr hsplit

end Rootless
end LocalStar
