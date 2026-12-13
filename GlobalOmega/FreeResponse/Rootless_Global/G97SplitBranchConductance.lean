import Rootless_Global.G96SplitBranchBoundaryData
import Rootless_Global.G55WeightedFiniteBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A represented branch contains an original terminal other than the
    junction, because the junction is not in the original terminal list. -/
theorem omegaSplitBranch_has_distinct_terminal
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (hnot : ¬ InL w vs) (key : OmegaBranchKey)
    (hk : InL key (omegaBranchKeys w vs)) :
    ∃ x, InL x (omegaBranchGroup w key vs) ∧ x ≠ w := by
  obtain ⟨x, hx, hkey⟩ := (omegaBranchKeys_mem_iff w vs key).mp hk
  have hg : InL x (omegaBranchGroup w key vs) :=
    (omegaBranchGroup_mem_iff w x key vs).mpr ⟨hx, hkey⟩
  have hne : x ≠ w := by
    intro he
    apply hnot
    rw [← he]
    exact hx
  exact ⟨x, hg, hne⟩

/-- The unit-junction response has strictly positive energy on every
    actually represented branch. The conclusion is geometric, not assumed. -/
theorem omegaSplitBranch_unitEnergy_pos
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (hnot : ¬ InL w vs) (key : OmegaBranchKey)
    (hk : InL key (omegaBranchKeys w vs))
    (U1 : OmegaNode TreeN.zero → QStar) (E1 : QStar)
    (h1 : OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
      (omegaSplitUnitData w) U1 E1) :
    𝟘 < E1 := by
  obtain ⟨x, hx, hne⟩ :=
    omegaSplitBranch_has_distinct_terminal w vs hnot key hk
  have hv : omegaSplitUnitData w x = 𝟘 :=
    (omegaSplitData_terminal w (fun _ => (𝟘 : QStar)) 𝟘 x hne).2.1
  exact omegaFiniteFreeResponse_energy_pos_of_unit_data
    (w :: omegaBranchGroup w key vs) (omegaSplitUnitData w) U1 E1 h1
    w x (Or.inl rfl) (Or.inr hx)
    (omegaSplitUnitData_junction w) hv

/-- The effective conductance of each derived affine Thévenin profile is
    the strictly positive energy of its unit-excitation response. -/
theorem omegaSplitBranch_profileConductance_pos
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (hnot : ¬ InL w vs) (key : OmegaBranchKey)
    (hk : InL key (omegaBranchKeys w vs))
    (U1 : OmegaNode TreeN.zero → QStar) (E0 E1 X : QStar)
    (h1 : OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
      (omegaSplitUnitData w) U1 E1) :
    𝟘 < (omegaAffineEnergyProfile E0 E1 X).conductance := by
  rw [omegaAffineEnergyProfile_conductance]
  exact omegaSplitBranch_unitEnergy_pos w vs hnot key hk U1 E1 h1

/-- Positive total junction conductance is a consequence of the nonempty
    original terminal data, not an extra regularity premise. -/
theorem omegaSplitBranch_totalConductance_pos
    (anchor w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (hnot : ¬ InL w vs)
    (U1 : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (E0 E1 X : OmegaBranchKey → QStar)
    (h1 : ∀ key, InL key (omegaBranchKeys w vs) →
      OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitUnitData w) (U1 key) (E1 key)) :
    𝟘 < omegaWeightedTotal (omegaBranchKeys w vs)
      (fun key => (omegaAffineEnergyProfile
        (E0 key) (E1 key) (X key)).conductance) := by
  let P : OmegaBranchKey → OmegaTheveninProfile := fun key =>
    omegaAffineEnergyProfile (E0 key) (E1 key) (X key)
  have hp : ∀ key, InL key (omegaBranchKeys w vs) →
      𝟘 < (P key).conductance := by
    intro key hk
    exact omegaSplitBranch_profileConductance_pos w vs hnot key hk
      (U1 key) (E0 key) (E1 key) (X key) (h1 key hk)
  have hk : InL (omegaBranchKey w anchor) (omegaBranchKeys w vs) :=
    (omegaBranchKeys_mem_iff w vs (omegaBranchKey w anchor)).mpr
      ⟨anchor, ha, rfl⟩
  change 𝟘 < omegaWeightedTotal (omegaBranchKeys w vs)
    (fun key => (P key).conductance)
  exact omegaWeightedTotal_pos (omegaBranchKeys w vs)
    (fun key => (P key).conductance)
    (fun key hkey => le_of_lt (hp key hkey))
    (omegaBranchKey w anchor) hk (hp (omegaBranchKey w anchor) hk)

end Rootless
end LocalStar
