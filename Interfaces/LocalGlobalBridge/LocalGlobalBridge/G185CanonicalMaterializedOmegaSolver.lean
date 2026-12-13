import LocalGlobalBridge.G184CanonicalFiniteCutFold
import Rootless_Global.G173ExecutableFiniteDtN

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaMaterializeCanonicalCutData
    (a : OmegaNode TreeN.zero) (ts : List (OmegaNode TreeN.zero))
    (data : OmegaNode TreeN.zero → QStar)
    (d : OmegaFiniteFreeResponseData ts data) : OmegaFiniteFreeResponseData ts data :=
  let F := omegaComputedTerminalHullEdges a ts
  let V : OmegaNode TreeN.zero → QStar := fun x => omegaQCanon (d.1 x)
  let C := omegaGradientCutCoordinates V F
  let base := omegaQCanonicalAdd (V a)
    (omegaQCanonicalNeg (omegaCanonicalCutSum 𝟘 C a))
  ⟨fun x => omegaCanonicalCutSum base C x, omegaQCanon d.2.1, by
    have hV : V = d.1 := funext fun x => omegaQCanon_eq _
    have hC : C = omegaGradientCutCoordinates d.1 F := by
      dsimp [C]
      rw [hV]
    have hbase : base = d.1 a +
        -omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates d.1 F) a := by
      change omegaQCanonicalAdd (V a)
        (omegaQCanonicalNeg (omegaCanonicalCutSum 𝟘 C a)) = _
      rw [omegaQCanonicalAdd_eq, omegaQCanonicalNeg_eq,
        omegaCanonicalCutSum_eq, hV, hC]
    have hT : (fun x => omegaCanonicalCutSum base C x) =
        omegaFiniteCutTruncation a F d.1 := by
      funext x
      change omegaCanonicalCutSum base C x =
        omegaFiniteCutSum
          (d.1 a + -omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates d.1 F) a)
          (omegaGradientCutCoordinates d.1 F) x
      rw [omegaCanonicalCutSum_eq, hbase, hC]
    have hEq : omegaFiniteCutTruncation a F d.1 = d.1 :=
      omegaPotential_eq_of_finite_support_drops _ _ a F
        (omegaFiniteCutTruncation_anchor a F d.1)
        (fun e he => omegaFiniteCutTruncation_drop_inside a F
          (omegaComputedTerminalHullEdges_nodup a ts) d.1 e he)
        (fun e he => omegaFiniteCutTruncation_drop_outside a F d.1 e he)
        (fun e he => omegaFreeResponse_computedHull_exterior_zero a ts data
          d.1 d.2.1 d.2.2 e he)
    rw [hT, hEq, omegaQCanon_eq]
    exact d.2.2⟩



def omegaSplitWithCanonicalCut
    (centre : List OmegaTheveninProfile → QStar)
    (hcentre : ∀ L, centre L = omegaParallelCentre L)
    (anchor w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (ha : InL anchor vs)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs)
    (U0 U1 : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (E0 E1 : OmegaBranchKey → QStar)
    (h0 : ∀ key, InL key (omegaBranchKeys w vs) →
      OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitZeroData w g) (U0 key) (E0 key))
    (h1 : ∀ key, InL key (omegaBranchKeys w vs) →
      OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitUnitData w) (U1 key) (E1 key)) :
    OmegaFiniteFreeResponseData vs g := by
  let keys := omegaBranchKeys w vs
  let P := omegaSplitProfile w vs U0 U1 E0 E1
  let profiles := mapL P keys
  let U := omegaSplitAffineFamily U0 U1
  have hpos : ∀ key, InL key keys → 𝟘 < (P key).conductance := by
    intro key hk
    change 𝟘 < (omegaAffineEnergyProfile (E0 key) (E1 key)
      (omegaFiniteCrossEnergy TreeN.zero
        (omegaComputedTerminalHullEdges w (w :: omegaBranchGroup w key vs))
        (U0 key) (U1 key))).conductance
    exact omegaSplitBranch_profileConductance_pos w vs hnot key hk
      (U1 key) (E0 key) (E1 key) _ (h1 key hk)
  have hweight : ∀ p, InL p profiles → 𝟘 ≤ p.conductance := by
    intro p hp
    obtain ⟨key, hk, he⟩ := inL_mapL_inv hp
    rw [he]
    exact le_of_lt (hpos key hk)
  have hkanchor : InL (omegaBranchKey w anchor) keys :=
    (omegaBranchKeys_mem_iff w vs (omegaBranchKey w anchor)).mpr
      ⟨anchor, ha, rfl⟩
  have hmapanchor : InL (P (omegaBranchKey w anchor)) profiles :=
    inL_mapL P hkanchor
  have htotal : 𝟘 < omegaWeightedTotal profiles
      (fun p => p.conductance) :=
    omegaWeightedTotal_pos profiles (fun p => p.conductance)
      hweight (P (omegaBranchKey w anchor)) hmapanchor
      (hpos (omegaBranchKey w anchor) hkanchor)
  have htotalne : omegaWeightedTotal profiles
      (fun p => p.conductance) ≠ 𝟘 := LocalStar.ne_zero_of_pos htotal
  let tstar : QStar := centre profiles
  have hcentermin : ∀ t : QStar,
      omegaParallelEnergy profiles tstar ≤ omegaParallelEnergy profiles t := by
    intro t
    change omegaParallelEnergy profiles (centre profiles) ≤
      omegaParallelEnergy profiles t
    rw [hcentre profiles]
    exact omegaParallelCentre_min profiles hweight htotalne t
  have hfamily : ∀ t : QStar, ∀ key, InL key keys →
      OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitAtData w g t) (U t key) (omegaTheveninEnergy (P key) t) := by
    intro t key hk
    exact omegaSplitAffineFamily_response w vs g U0 U1 E0 E1
      h0 h1 hnot t key hk
  have hvar : ∀ t : QStar,
      (∀ x, InL x vs → omegaAllBranchCutGlue w vs (U t) t x = g x) ∧
      (omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs (U t) t)
        (omegaComputedTerminalHullEdges anchor vs) =
        sumL keys (fun key => omegaTheveninEnergy (P key) t)) ∧
      (∀ V : OmegaNode TreeN.zero → QStar,
        (∀ x, InL x vs → V x = g x) → V w = t →
        omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs (U t) t)
          (omegaComputedTerminalHullEdges anchor vs) ≤
        omegaEnergyOn TreeN.zero V
          (omegaComputedTerminalHullEdges anchor vs)) := by
    intro t
    exact omegaSplit_allBranch_fixedJunction_variational
      anchor w vs g t ha hw hnot (U t)
      (fun key => omegaTheveninEnergy (P key) t) (hfamily t)
  let Cglue := omegaAllBranchCutCoordinates w vs (U tstar)
  let W : OmegaNode TreeN.zero → QStar :=
    fun x => omegaCanonicalCutGlue w tstar Cglue x
  have hWeq : W = omegaAllBranchCutGlue w vs (U tstar) tstar :=
    by
      funext x
      exact omegaCanonicalCutGlue_eq w tstar Cglue x
  have htrace : ∀ x, InL x vs → W x = g x := by
    intro x hx; rw [hWeq]; exact (hvar tstar).1 x hx
  have hmin : ∀ V : OmegaNode TreeN.zero → QStar,
      (∀ x, InL x vs → V x = g x) →
      omegaEnergyOn TreeN.zero W
        (omegaComputedTerminalHullEdges anchor vs) ≤
      omegaEnergyOn TreeN.zero V
        (omegaComputedTerminalHullEdges anchor vs) := by
    intro V hV
    have hcomp := (hvar (V w)).2.2 V hV rfl
    have hEq1 : omegaEnergyOn TreeN.zero W
        (omegaComputedTerminalHullEdges anchor vs) =
        omegaParallelEnergy profiles tstar := by
      calc
        omegaEnergyOn TreeN.zero W
            (omegaComputedTerminalHullEdges anchor vs) =
            sumL keys (fun key => omegaTheveninEnergy (P key) tstar) := by
          rw [hWeq]; exact (hvar tstar).2.1
        _ = omegaParallelEnergy profiles tstar :=
          (omegaParallelEnergy_mapL keys P tstar).symm
    have hEq2 : omegaParallelEnergy profiles (V w) =
        omegaEnergyOn TreeN.zero
          (omegaAllBranchCutGlue w vs (U (V w)) (V w))
          (omegaComputedTerminalHullEdges anchor vs) := by
      calc
        omegaParallelEnergy profiles (V w) =
            sumL keys (fun key => omegaTheveninEnergy (P key) (V w)) :=
          omegaParallelEnergy_mapL keys P (V w)
        _ = omegaEnergyOn TreeN.zero
              (omegaAllBranchCutGlue w vs (U (V w)) (V w))
              (omegaComputedTerminalHullEdges anchor vs) :=
          (hvar (V w)).2.1.symm
    rw [hEq1]
    exact TOField.le_trans (hcentermin (V w)) (by rw [hEq2]; exact hcomp)
  exact ⟨_, _, omegaComputedHull_finiteMinimum_lifts anchor vs g
    W htrace hmin⟩





def omegaFiniteFreeResponse_solve_cutFold_data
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
        exact omegaMaterializeCanonicalCutData a ts data ⟨omegaFiniteCutTruncation a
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
        exact omegaMaterializeCanonicalCutData a ts data (omegaSplitWithCanonicalCut
          centre hcentre a w ts data hat hw hnot U0 U1 E0 E1 h0 h1))
  exact hP (countL (omegaComputedTerminalHullEdges anchor vs))
    anchor vs ha rfl g


/-- The recursively materialized data satisfy the original Ω free-response
    specification, not an alternative energy functional. -/
theorem omegaFiniteFreeResponse_solve_cutFold_correct
    (centre : List OmegaTheveninProfile → QStar)
    (hcentre : ∀ L, centre L = omegaParallelCentre L)
    (a : OmegaNode TreeN.zero) (ts : List (OmegaNode TreeN.zero))
    (ha : InL a ts) (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse ts g
      (omegaFiniteFreeResponse_solve_cutFold_data centre hcentre a ts ha g).1
      (omegaFiniteFreeResponse_solve_cutFold_data centre hcentre a ts ha g).2.1 :=
  (omegaFiniteFreeResponse_solve_cutFold_data centre hcentre a ts ha g).2.2

/-- Uniqueness (G101) equates the cut-normal solver and the certified G172 solver.
    No stepwise simulation of the two implementations is assumed. -/
theorem omegaFiniteFreeResponse_solve_cutFold_eq_original
    (centre : List OmegaTheveninProfile → QStar)
    (hcentre : ∀ L, centre L = omegaParallelCentre L)
    (a : OmegaNode TreeN.zero) (ts : List (OmegaNode TreeN.zero))
    (ha : InL a ts) (g : OmegaNode TreeN.zero → QStar) :
    (omegaFiniteFreeResponse_solve_cutFold_data centre hcentre a ts ha g).1 =
      (omegaFiniteFreeResponse_solve_data a ts ha g).1 ∧
    (omegaFiniteFreeResponse_solve_cutFold_data centre hcentre a ts ha g).2.1 =
      (omegaFiniteFreeResponse_solve_data a ts ha g).2.1 :=
  omegaFiniteFreeResponse_unique_independent a ts ha g _ _ _ _
    (omegaFiniteFreeResponse_solve_cutFold_correct centre hcentre a ts ha g)
    (omegaFiniteFreeResponse_solve_data_correct a ts ha g)

/-- The specific runtime candidate combines G181's normalized centre with
    normalized cut sums at every split and each materialization step. -/
def omegaFiniteFreeResponse_solve_cutFold_canonical_data
    (a : OmegaNode TreeN.zero) (ts : List (OmegaNode TreeN.zero))
    (ha : InL a ts) (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponseData ts g :=
  omegaFiniteFreeResponse_solve_cutFold_data
    omegaQCanonicalParallelCentre omegaQCanonicalParallelCentre_eq a ts ha g

/-- Certified identification of the optimized candidate with original G172. -/
theorem omegaFiniteFreeResponse_solve_cutFold_canonical_eq_original
    (a : OmegaNode TreeN.zero) (ts : List (OmegaNode TreeN.zero))
    (ha : InL a ts) (g : OmegaNode TreeN.zero → QStar) :
    (omegaFiniteFreeResponse_solve_cutFold_canonical_data a ts ha g).1 =
      (omegaFiniteFreeResponse_solve_data a ts ha g).1 ∧
    (omegaFiniteFreeResponse_solve_cutFold_canonical_data a ts ha g).2.1 =
      (omegaFiniteFreeResponse_solve_data a ts ha g).2.1 :=
  omegaFiniteFreeResponse_solve_cutFold_eq_original
    omegaQCanonicalParallelCentre omegaQCanonicalParallelCentre_eq a ts ha g

end Rootless
end LocalStar
