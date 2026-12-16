import Phase3_0115.RegionalCoherence
import Phase3_0114.StateReduction

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "st" => r185VectorState

private theorem ff_vn_mix_weighted_scalar (k e i z : F) (hi : e*i = 𝟙) :
    (k*e)*(i*z) = k*z := by
    rw [mul_assoc,← mul_assoc e i z,hi,one_mul]

theorem ff_vn_regional_luders_mixture (p : N) (s t : OmegaHaarAnchorIndex)
    (hd : r185AnchorDisjoint s t) (u v : H p)
    (hu : P p s u = u) (hv : P p t v = v)
    (X : R181ResponseAlgebra p)
    (hX : r185RegionAlgebra p (fun q => r185ConeRegion s q ∨ r185ConeRegion t q) X)
    (k i j : F) (hi : B p u u*i = 𝟙) (hj : B p v v*j = 𝟙) :
    cnna113CoherentRead p u v k X =
      (k*B p u u)*(i*st p u X)+(k*B p v v)*(j*st p v X) := by
    rw [cnna113_split_readout p s t hd u v hu hv X hX k]
    unfold cnna113MixtureRead
    rw [ff_vn_mix_weighted_scalar _ _ _ _ hi,ff_vn_mix_weighted_scalar _ _ _ _ hj,
        left_distrib]

theorem ff_vn_regional_luders_left_only (p : N) (s t : OmegaHaarAnchorIndex)
    (hd : r185AnchorDisjoint s t) (u v : H p)
    (hu : P p s u = u) (hv : P p t v = v) (hz : v = Z p)
    (X : R181ResponseAlgebra p)
    (hX : r185RegionAlgebra p (fun q => r185ConeRegion s q ∨ r185ConeRegion t q) X)
    (k : F) :
    cnna113CoherentRead p u v k X = k*st p u X := by
    rw [cnna113_split_readout p s t hd u v hu hv X hX k]
    unfold cnna113MixtureRead
    have hzero : st p v X = 𝟘 := by
      unfold r185VectorState
      rw [hz,omegaHaarCompletion_pair_zero_left]
    rw [hzero,add_zero]

theorem ff_vn_regional_luders_right_only (p : N) (s t : OmegaHaarAnchorIndex)
    (hd : r185AnchorDisjoint s t) (u v : H p)
    (hu : P p s u = u) (hv : P p t v = v) (hz : u = Z p)
    (X : R181ResponseAlgebra p)
    (hX : r185RegionAlgebra p (fun q => r185ConeRegion s q ∨ r185ConeRegion t q) X)
    (k : F) :
    cnna113CoherentRead p u v k X = k*st p v X := by
    rw [cnna113_split_readout p s t hd u v hu hv X hX k]
    unfold cnna113MixtureRead
    have hzero : st p u X = 𝟘 := by
      unfold r185VectorState
      rw [hz,omegaHaarCompletion_pair_zero_left]
    rw [hzero,zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_vn_regional_luders_mixture
#print axioms LocalStar.Rootless.ff_vn_regional_luders_left_only
#print axioms LocalStar.Rootless.ff_vn_regional_luders_right_only
