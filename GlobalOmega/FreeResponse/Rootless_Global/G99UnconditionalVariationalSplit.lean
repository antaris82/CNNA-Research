import Rootless_Global.G98FixedJunctionCompetitorEnergy
import Rootless_Global.G57TheveninParallelProfiles

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The effective affine profile is defined by the already-derived
    two finite branch responses, rather than specified externally. -/
def omegaSplitProfile
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U0 U1 : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (E0 E1 : OmegaBranchKey → QStar) (key : OmegaBranchKey) :
    OmegaTheveninProfile :=
  omegaAffineEnergyProfile (E0 key) (E1 key)
    (omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges w (w :: omegaBranchGroup w key vs))
      (U0 key) (U1 key))

def omegaSplitAffineFamily
    (U0 U1 : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (t : QStar) (key : OmegaBranchKey) : OmegaNode TreeN.zero → QStar :=
  fun x => U0 key x + t * U1 key x

/-- Every two-response branch is a free response for all rational junction
    values, with its exact derived Thévenin energy. -/
theorem omegaSplitAffineFamily_response
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (U0 U1 : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (E0 E1 : OmegaBranchKey → QStar)
    (h0 : ∀ key, InL key (omegaBranchKeys w vs) →
      OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitZeroData w g) (U0 key) (E0 key))
    (h1 : ∀ key, InL key (omegaBranchKeys w vs) →
      OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitUnitData w) (U1 key) (E1 key))
    (hnot : ¬ InL w vs)
    (t : QStar) (key : OmegaBranchKey)
    (hk : InL key (omegaBranchKeys w vs)) :
    OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
      (omegaSplitAtData w g t)
      (omegaSplitAffineFamily U0 U1 t key)
      (omegaTheveninEnergy (omegaSplitProfile w vs U0 U1 E0 E1 key) t) := by
  have hpos := omegaSplitBranch_unitEnergy_pos w vs hnot key hk
    (U1 key) (E1 key) (h1 key hk)
  have hne : E1 key ≠ 𝟘 := LocalStar.ne_zero_of_pos hpos
  have h := omegaFiniteFreeResponse_affine_thevenin
    w (w :: omegaBranchGroup w key vs)
    (omegaSplitZeroData w g) (omegaSplitUnitData w)
    (U0 key) (U1 key) (E0 key) (E1 key) t
    (h0 key hk) (h1 key hk) hne
  rw [omegaSplitAtData_affine w g t] at h
  exact h

/-- Mapping a finite branch profile family does not change its energy sum. -/
theorem omegaParallelEnergy_mapL {α : Type}
    (keys : List α) (P : α → OmegaTheveninProfile) (t : QStar) :
    omegaParallelEnergy (mapL P keys) t =
      sumL keys (fun key => omegaTheveninEnergy (P key) t) := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
      change omegaTheveninEnergy (P a) t +
        omegaParallelEnergy (mapL P keys) t =
        omegaTheveninEnergy (P a) t +
          sumL keys (fun key => omegaTheveninEnergy (P key) t)
      rw [ih]

/-- The unconditional fixed-junction variational split, provided only
    with the two response families that recursive existence supplies.
    All profile positivity and the common optimizing junction value are
    derived inside the proof. -/
theorem omegaSplit_from_two_response_families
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
    ∃ U E, OmegaFiniteFreeResponse vs g U E := by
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
  let tstar : QStar := omegaParallelCentre profiles
  have hcentermin : ∀ t : QStar,
      omegaParallelEnergy profiles tstar ≤ omegaParallelEnergy profiles t :=
    omegaParallelCentre_min profiles hweight htotalne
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
  let W := omegaAllBranchCutGlue w vs (U tstar) tstar
  have htrace : ∀ x, InL x vs → W x = g x := (hvar tstar).1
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
            sumL keys (fun key => omegaTheveninEnergy (P key) tstar) :=
          (hvar tstar).2.1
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

/-- The hypothesis hSplit of G95 is derived, not postulated, from the
    availability of recursive responses at arbitrary subterminal data. -/
theorem omegaFiniteFreeResponse_splitStep
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs)
    (hSub : ∀ key, InL key (omegaBranchKeys w vs) →
      ∀ data : OmegaNode TreeN.zero → QStar,
        ∃ U E, OmegaFiniteFreeResponse
          (w :: omegaBranchGroup w key vs) data U E) :
    ∃ U E, OmegaFiniteFreeResponse vs g U E := by
  obtain ⟨U0, E0, U1, E1, h0, h1⟩ :=
    omegaSplitBranchBaseFamilies_exists w vs g hSub
  exact omegaSplit_from_two_response_families anchor w vs g ha hw hnot
    U0 U1 E0 E1 h0 h1

end Rootless
end LocalStar
