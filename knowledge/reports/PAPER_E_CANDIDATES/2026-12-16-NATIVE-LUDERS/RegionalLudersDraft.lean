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

theorem ff_vn_regional_luders_normalization (p : N) (s t : OmegaHaarAnchorIndex)
    (hd : r185AnchorDisjoint s t) (u v : H p)
    (hu : P p s u = u) (hv : P p t v = v)
    (k : F) (hk : k*(B p u u+B p v v) = 𝟙) :
    𝟘 ≤ k*B p u u ∧ 𝟘 ≤ k*B p v v ∧
    k*B p u u+k*B p v v = 𝟙 ∧
    cnna113MixtureRead p u v k (r181AlgebraOne p) = 𝟙 ∧
    cnna113CoherentRead p u v k (r181AlgebraOne p) = 𝟙 := by
    have hsum : 𝟘 ≤ B p u u+B p v v := by
      have hh := TreeR.add_le_add (omegaHaarCompletion_pair_nonneg p u)
        (omegaHaarCompletion_pair_nonneg p v)
      rw [add_zero] at hh
      exact hh
    have hpos : 𝟘 < B p u u+B p v v :=
      (TreeR.apart_of_mul_eq_one ((mul_comm (B p u u+B p v v) k).trans hk)).elim
        (fun h => False.elim (TreeR.not_lt_of_le hsum h)) id
    have hkn : 𝟘 ≤ k := by
      apply TreeR.le_of_not_lt
      intro hn
      have hh := TreeR.mul_lt_mul_of_pos_left hpos hn
      rw [mul_comm (B p u u+B p v v) k,hk,mul_zero] at hh
      exact TreeR.not_lt_of_le (TreeR.le_of_lt TreeR.zero_lt_one) hh
    have hl := TreeR.mul_le_mul_of_nonneg_left hkn (omegaHaarCompletion_pair_nonneg p u)
    have hr := TreeR.mul_le_mul_of_nonneg_left hkn (omegaHaarCompletion_pair_nonneg p v)
    rw [mul_zero] at hl hr
    have hw : k*B p u u+k*B p v v = 𝟙 := by
      rw [← left_distrib,hk]
    have hz : P p s v = Z p := by
      calc
        P p s v = P p s (P p t v) := congrArg (P p s) hv.symm
        _ = Z p := omegaHaarCompletion_reminimize_disjoint_zero p s t v hd
    have huv : B p u v = 𝟘 := by
      calc
        B p u v = B p (P p s u) v := by rw [hu]
        _ = B p u (P p s v) := omegaHaarCompletion_reminimize_selfAdjoint p s _ _
        _ = 𝟘 := by rw [hz,omegaHaarCompletion_pair_zero_right]
    exact ⟨hl,hr,hw,cnna113_mixture_unit p u v k hk,
      cnna113_coherent_unit p u v k hk huv⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_vn_regional_luders_mixture
#print axioms LocalStar.Rootless.ff_vn_regional_luders_left_only
#print axioms LocalStar.Rootless.ff_vn_regional_luders_right_only

#print axioms LocalStar.Rootless.ff_vn_regional_luders_normalization
