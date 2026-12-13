import Rootless_Global.G99UnconditionalVariationalSplit
import Rootless_Global.G170ComputableSplitInfrastructure

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

abbrev OmegaFiniteFreeResponseData
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) : Type :=
  Σ U : OmegaNode TreeN.zero → QStar,
    { E : QStar // OmegaFiniteFreeResponse vs g U E }

/-- Generic constructive split: the centre is supplied by a computational
    strategy whose value agrees with the established parallel minimum.
    The global Ω source depends only on this contract, not on the arithmetic
    implementation used to calculate the centre. -/
def omegaSplit_from_two_response_families_data_with_centre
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


/-- Original ABI: the certified strategy specializes to the previously
    defined global junction centre. No imported normal-form implementation. -/
def omegaSplit_from_two_response_families_data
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
    OmegaFiniteFreeResponseData vs g :=
  omegaSplit_from_two_response_families_data_with_centre
    omegaParallelCentre (fun _ => rfl)
    anchor w vs g ha hw hnot U0 U1 E0 E1 h0 h1

end Rootless
end LocalStar
