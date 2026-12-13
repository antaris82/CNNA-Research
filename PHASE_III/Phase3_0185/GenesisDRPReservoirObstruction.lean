import Phase3_0184.GenesisDRPProtectedBridge
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => omegaHaarCompletion_residual

private theorem reservoir_orthogonal_energy (p : N) (x y : H p) (h : B p x y = 𝟘) :
    E p (A p x y) = E p x + E p y := by
  have h' : B p y x = 𝟘 := by rw [omegaHaarCompletion_pair_comm p y x,h]
  rw [← omegaHaarCompletion_pair_self p (A p x y),
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,h,h',add_zero,zero_add,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem ff_drp_reservoir_confined_orthogonal_balance (p : N) (a : OmegaHaarAnchorIndex)
    (T : H p → H p)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hpair : ∀ x y, B p (T x) (T y) = B p x y)
    (r u : H p) (ho : B p r u = 𝟘) (hr : P p a (T r) = T r) :
    E p (P p a (T (A p r u))) = E p (T r) + E p (P p a (T u)) := by
  have hc : B p (T r) (P p a (T u)) = 𝟘 := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,hr,hpair,ho]
  rw [hadd,omegaHaarCompletion_reminimize_add,hr,reservoir_orthogonal_energy p _ _ hc]

theorem ff_drp_reservoir_confined_no_depletion (p : N) (a : OmegaHaarAnchorIndex)
    (T : H p → H p)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hpair : ∀ x y, B p (T x) (T y) = B p x y)
    (r u : H p) (ho : B p r u = 𝟘) (hr : P p a (T r) = T r) :
    E p (P p a (T r)) ≤ E p (P p a (T (A p r u))) := by
  rw [hr,ff_drp_reservoir_confined_orthogonal_balance p a T hadd hpair r u ho hr]
  have he := TreeR.add_le_add_right (E p (T r)) (omegaHaarCompletion_energy_nonneg p (P p a (T u)))
  rw [zero_add,add_comm (E p (P p a (T u))) (E p (T r))] at he
  exact he

theorem ff_drp_reservoir_orthogonal_cross_balance (p : N) (a : OmegaHaarAnchorIndex)
    (x y : H p) (ho : B p x y = 𝟘) :
    B p (P p a x) (P p a y) + B p (Q p a x) (Q p a y) = 𝟘 := by
  have h1 : B p (P p a x) (Q p a y) = 𝟘 :=
    omegaHaarCompletion_reminimize_residual_pair_zero p a y x
  have h2 : B p (Q p a x) (P p a y) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm p (Q p a x) (P p a y)]
    exact omegaHaarCompletion_reminimize_residual_pair_zero p a x y
  have h3 : B p (A p (P p a x) (Q p a x)) (A p (P p a y) (Q p a y)) = 𝟘 := by
    rw [omegaHaarCompletion_residual_decompose,omegaHaarCompletion_residual_decompose,ho]
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,h1,h2,add_zero,zero_add] at h3
  exact h3

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_reservoir_confined_orthogonal_balance
#print axioms LocalStar.Rootless.ff_drp_reservoir_confined_no_depletion
#print axioms LocalStar.Rootless.ff_drp_reservoir_orthogonal_cross_balance
