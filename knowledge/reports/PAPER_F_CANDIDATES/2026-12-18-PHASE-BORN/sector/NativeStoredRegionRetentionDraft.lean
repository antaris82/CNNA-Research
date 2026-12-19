import Phase3_0162.GenesisStoredPhaseRegion
import Phase3_0158.GenesisCutCertificate
import Phase3_0154.ExteriorPackets

open CSR CRing TField TreeR LocalStar LocalStar.Rootless
namespace CNNA.StoredRegionRetention

local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "C" => ffStoredControllerRegion

set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem marks_superposition_inside (z : TreeZ) (n : TreeN) (a b : TreeR QStar) :
    let x := A (O z) (S (O z) a (ffAutoDualMark z false n)) (S (O z) b (ffAutoDualMark z true n))
    P (O z) (C z) x = x := by
    obtain ⟨hl,hr⟩ := ff_stored_fixed_region_marks z n
    dsimp only
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,hl,hr]

theorem probe_commutes (z : TreeZ) (n : TreeN) (x : H (O z)) :
    P (O z) (C z) (ffStoredSpatialProbe z n x) = ffStoredSpatialProbe z n (P (O z) (C z) x) := by
    unfold ffStoredSpatialProbe omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_nested_up _ _ _ (ff_stored_fixed_region_probe z n),
        omegaHaarCompletion_reminimize_nested_down _ _ _ (ff_stored_fixed_region_probe z n)]

theorem probe_regional_pair (z : TreeZ) (n : TreeN) (x y : H (O z)) :
    B (O z) (P (O z) (C z) (ffStoredSpatialProbe z n x))
        (P (O z) (C z) (ffStoredSpatialProbe z n y)) =
        B (O z) (P (O z) (C z) x) (P (O z) (C z) y) := by
    rw [probe_commutes,probe_commutes]
    exact omegaHaarCompletion_reflection_pair _ _ _ _

theorem probe_inside (z : TreeZ) (n : TreeN) (a b : TreeR QStar) :
    let x := A (O z) (S (O z) a (ffAutoDualMark z false n)) (S (O z) b (ffAutoDualMark z true n))
    P (O z) (C z) (ffStoredSpatialProbe z n x) = ffStoredSpatialProbe z n x := by
    dsimp only
    rw [probe_commutes,marks_superposition_inside]

theorem probe_coefficients (z : TreeZ) (n : TreeN) (a b : TreeR QStar) :
    B (O z) (ffAutoDualMark z false n)
      (ffStoredSpatialProbe z n (A (O z) (S (O z) a (ffAutoDualMark z false n))
          (S (O z) b (ffAutoDualMark z true n)))) =
        a*ffStoredOwnReadScalar+b*ffStoredCrossReadScalar := by
    obtain ⟨hl,hr⟩ := ff_stored_spatial_probe_mark_coefficients z n
    unfold ffStoredSpatialProbe at *
    rw [ff_reflection_add,ff_reflection_scale,ff_reflection_scale,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hl,hr]

end CNNA.StoredRegionRetention
