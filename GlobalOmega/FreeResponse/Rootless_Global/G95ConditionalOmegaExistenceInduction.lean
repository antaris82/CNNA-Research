import Rootless_Global.G92ComputedHullSplitSearch
import Rootless_Global.G93TreeNStrongInduction
import Rootless_Global.G94FiniteConstructiveWitnesses

open ListOps

namespace LocalStar
namespace Rootless

/-- An explicit *conditional* global existence reduction. The sole extra
    hypothesis is precisely the still-open fixed-junction variational
    gluing step. The strong induction, Boolean split and exact measure
    decrease are proved here, not postulated. This theorem does NOT assert
    unconditional multi-terminal existence. -/
theorem omegaFiniteFreeResponse_exists_of_conditional_split
    (hSplit :
      ∀ (anchor : OmegaNode TreeN.zero)
        (vs : List (OmegaNode TreeN.zero))
        (g : OmegaNode TreeN.zero → QStar),
        InL anchor vs →
        ∀ (w : OmegaNode TreeN.zero),
          OmegaComputedHullVertex anchor vs w → ¬ InL w vs →
          (∀ (key : OmegaBranchKey), InL key (omegaBranchKeys w vs) →
            ∀ (data : OmegaNode TreeN.zero → QStar),
              ∃ U E, OmegaFiniteFreeResponse
                (w :: omegaBranchGroup w key vs) data U E) →
          ∃ U E, OmegaFiniteFreeResponse vs g U E) :
    ∀ (anchor : OmegaNode TreeN.zero)
      (vs : List (OmegaNode TreeN.zero)),
      InL anchor vs →
      ∀ (g : OmegaNode TreeN.zero → QStar),
        ∃ U E, OmegaFiniteFreeResponse vs g U E := by
  let P : TreeN → Prop := fun n =>
    ∀ (anchor : OmegaNode TreeN.zero)
      (vs : List (OmegaNode TreeN.zero)),
      InL anchor vs →
      countL (omegaComputedTerminalHullEdges anchor vs) = n →
      ∀ (g : OmegaNode TreeN.zero → QStar),
        ∃ U E, OmegaFiniteFreeResponse vs g U E
  have hP : ∀ n, P n := by
    apply omegaTreeN_strong_induction P
    intro n ih anchor vs ha hcount g
    cases omegaComputedHull_fixed_or_split anchor vs with
    | inl hfixed =>
        exact ⟨_, _, omegaComputedHull_fixedEdges_freeResponse
          anchor vs g hfixed⟩
    | inr hsplit =>
        obtain ⟨w, hw, hnot⟩ := hsplit
        apply hSplit anchor vs g ha w hw hnot
        intro key hk data
        have hlt : TreeN.PathLT
            (countL (omegaComputedTerminalHullEdges w
              (w :: omegaBranchGroup w key vs))) n := by
          rw [← hcount]
          exact omegaComputedHullVertex_branch_with_junction_strict_count
            anchor vs ha w hw hnot key hk
        exact ih
          (countL (omegaComputedTerminalHullEdges w
            (w :: omegaBranchGroup w key vs))) hlt
          w (w :: omegaBranchGroup w key vs) (Or.inl rfl) rfl data
  intro anchor vs ha g
  exact hP (countL (omegaComputedTerminalHullEdges anchor vs))
    anchor vs ha rfl g

end Rootless
end LocalStar
