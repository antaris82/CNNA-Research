import Rootless_Global.G171ConstructiveSplitAssembler
import Rootless_Global.G95ConditionalOmegaExistenceInduction
import Rootless_Global.G101IndependentMultiTerminalUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Reuses the same terminating structural recursion for every certified
    junction-centre strategy.  All branch profile data and the original
    variational argument are retained without a second solver proof. -/
def omegaFiniteFreeResponse_solve_data_with_centre
    (centre : List OmegaTheveninProfile → QStar)
    (hcentre : ∀ L, centre L = omegaParallelCentre L)
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponseData vs g := by
  let P : TreeN → Type := fun n =>
    ∀ (a : OmegaNode TreeN.zero)
      (ts : List (OmegaNode TreeN.zero)),
      InL a ts →
      countL (omegaComputedTerminalHullEdges a ts) = n →
      ∀ (data : OmegaNode TreeN.zero → QStar),
        OmegaFiniteFreeResponseData ts data
  have hP : ∀ n, P n := omegaTreeN_strong_rec_data P (by
    intro n ih a ts hat hcount data
    cases omegaComputedHull_fixed_or_split_data a ts with
    | inl hfixed =>
        exact ⟨omegaFiniteCutTruncation a
              (omegaComputedTerminalHullEdges a ts) data,
            omegaEnergyOn TreeN.zero data
              (omegaComputedTerminalHullEdges a ts),
            omegaComputedHull_fixedEdges_freeResponse a ts data hfixed⟩
    | inr hsplit =>
        obtain ⟨w, hw, hnot⟩ := hsplit
        have hBranch :
            ∀ key, InL key (omegaBranchKeys w ts) →
              ∀ branchData : OmegaNode TreeN.zero → QStar,
                OmegaFiniteFreeResponseData
                  (w :: omegaBranchGroup w key ts) branchData := by
          intro key hk branchData
          have hlt : TreeN.PathLT
              (countL (omegaComputedTerminalHullEdges w
                (w :: omegaBranchGroup w key ts))) n := by
            rw [← hcount]
            exact omegaComputedHullVertex_branch_with_junction_strict_count
              a ts hat w hw hnot key hk
          exact ih _ hlt w (w :: omegaBranchGroup w key ts)
            (Or.inl rfl) rfl branchData
        obtain ⟨UV, EV, hUV⟩ := omegaFiniteWitnessFunctions_data
          (omegaBranchKeys w ts)
          (fun key
            (pairU : (OmegaNode TreeN.zero → QStar) ×
              (OmegaNode TreeN.zero → QStar))
            (pairE : QStar × QStar) =>
              OmegaFiniteFreeResponse
                (w :: omegaBranchGroup w key ts)
                (omegaSplitZeroData w data) pairU.1 pairE.1 ∧
              OmegaFiniteFreeResponse
                (w :: omegaBranchGroup w key ts)
                (omegaSplitUnitData w) pairU.2 pairE.2)
          ((fun _ => 𝟘), (fun _ => 𝟘)) (𝟘, 𝟘)
          (by
            intro key hk
            obtain ⟨u0, e0, hu0⟩ :=
              hBranch key hk (omegaSplitZeroData w data)
            obtain ⟨u1, e1, hu1⟩ :=
              hBranch key hk (omegaSplitUnitData w)
            exact ⟨(u0, u1), (e0, e1), ⟨hu0, hu1⟩⟩)
        let U0 : OmegaBranchKey → OmegaNode TreeN.zero → QStar :=
          fun key => (UV key).1
        let U1 : OmegaBranchKey → OmegaNode TreeN.zero → QStar :=
          fun key => (UV key).2
        let E0 : OmegaBranchKey → QStar := fun key => (EV key).1
        let E1 : OmegaBranchKey → QStar := fun key => (EV key).2
        have h0 : ∀ key, InL key (omegaBranchKeys w ts) →
            OmegaFiniteFreeResponse (w :: omegaBranchGroup w key ts)
              (omegaSplitZeroData w data) (U0 key) (E0 key) := by
          intro key hk
          exact (hUV key hk).1
        have h1 : ∀ key, InL key (omegaBranchKeys w ts) →
            OmegaFiniteFreeResponse (w :: omegaBranchGroup w key ts)
              (omegaSplitUnitData w) (U1 key) (E1 key) := by
          intro key hk
          exact (hUV key hk).2
        exact omegaSplit_from_two_response_families_data_with_centre
          centre hcentre a w ts data hat hw hnot U0 U1 E0 E1 h0 h1)
  exact hP (countL (omegaComputedTerminalHullEdges anchor vs))
    anchor vs ha rfl g

/-- The pre-R67 computational interface remains available unchanged.
    The generic solver is instantiated with the original centre strategy. -/
def omegaFiniteFreeResponse_solve_data
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponseData vs g :=
  omegaFiniteFreeResponse_solve_data_with_centre
    omegaParallelCentre (fun _ => rfl) anchor vs ha g

/-- Every admissible centre strategy constructs a certified finite response. -/
theorem omegaFiniteFreeResponse_solve_with_centre_correct
    (centre : List OmegaTheveninProfile → QStar)
    (hcentre : ∀ L, centre L = omegaParallelCentre L)
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse vs g
      (omegaFiniteFreeResponse_solve_data_with_centre centre hcentre anchor vs ha g).1
      (omegaFiniteFreeResponse_solve_data_with_centre centre hcentre anchor vs ha g).2.1 :=
  (omegaFiniteFreeResponse_solve_data_with_centre centre hcentre anchor vs ha g).2.2

theorem omegaFiniteFreeResponse_solve_data_correct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse vs g
      (omegaFiniteFreeResponse_solve_data anchor vs ha g).1
      (omegaFiniteFreeResponse_solve_data anchor vs ha g).2.1 :=
  (omegaFiniteFreeResponse_solve_data anchor vs ha g).2.2

theorem omegaFiniteFreeResponse_solve_anchor_independent
    (a b : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL a vs) (hb : InL b vs)
    (g : OmegaNode TreeN.zero → QStar) :
    (omegaFiniteFreeResponse_solve_data a vs ha g).1 =
        (omegaFiniteFreeResponse_solve_data b vs hb g).1 ∧
    (omegaFiniteFreeResponse_solve_data a vs ha g).2.1 =
        (omegaFiniteFreeResponse_solve_data b vs hb g).2.1 := by
  exact omegaFiniteFreeResponse_unique_independent a vs ha g _ _ _ _
    (omegaFiniteFreeResponse_solve_data_correct a vs ha g)
    (omegaFiniteFreeResponse_solve_data_correct b vs hb g)

end Rootless
end LocalStar
