import Phase3_0185.GenesisDRPReservoirObstruction

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero

theorem ff_drp_fixed_ready_overlap (p : N) (T : H p → H p)
    (hpair : ∀ x y, B p (T x) (T y) = B p x y) (r u : H p) (hr : T r = r) :
    B p r (T u) = B p r u := by
    calc
        B p r (T u) = B p (T r) (T u) := by rw [hr]
        _ = B p r u := hpair r u

theorem ff_drp_fixed_ready_unreachable (p : N) (T : H p → H p)
    (hpair : ∀ x y, B p (T x) (T y) = B p x y) (r u : H p)
    (hr : T r = r) (ho : B p r u = 𝟘) (hn : E p r ≠ 𝟘) : T u ≠ r := by
    intro he
    have hb := ff_drp_fixed_ready_overlap p T hpair r u hr
    rw [he,ho,omegaHaarCompletion_pair_self] at hb
    exact hn hb

theorem ff_drp_ready_cycle_pair (p : N) (T : H p → H p)
    (hpair : ∀ x y, B p (T x) (T y) = B p x y) (r u : H p) (n : TreeN) :
    B p (cnnaMemory_iter p T n r) (cnnaMemory_iter p T n u) = B p r u := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        change B p (T (cnnaMemory_iter p T n r)) (T (cnnaMemory_iter p T n u)) = B p r u
        rw [hpair,ih]

theorem ff_drp_complete_depletion_cross (p : N) (a : OmegaHaarAnchorIndex) (x y : H p)
    (ho : B p x y = 𝟘) (hz : P p a (A p x y) = Z p) :
    B p (Q p a x) (Q p a y) = E p (P p a x) := by
    rw [omegaHaarCompletion_reminimize_add] at hz
    have h := congrArg (B p (P p a x)) hz
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_self] at h
    have h' := ff_drp_reservoir_orthogonal_cross_balance p a x y ho
    have hh := congrArg (fun t => t + -(B p (P p a x) (P p a y))) h'
    rw [add_comm (B p (P p a x) (P p a y)),add_assoc,add_neg_cancel,add_zero,zero_add] at hh
    have he := congrArg (fun t => t + -(B p (P p a x) (P p a y))) h
    rw [add_assoc,add_neg_cancel,add_zero,zero_add] at he
    exact hh.trans he.symm

theorem ff_drp_complete_depletion_leakage (p : N) (a : OmegaHaarAnchorIndex) (x y : H p)
    (ho : B p x y = 𝟘) (hz : P p a (A p x y) = Z p) :
    E p (P p a x) * E p (P p a x) ≤ E p (Q p a x) * E p (Q p a y) := by
    have h := r61C_haarPair_cauchySchwarz p (Q p a x) (Q p a y)
    rw [ff_drp_complete_depletion_cross p a x y ho hz,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self] at h
    exact h

theorem ff_drp_complete_depletion_energy (p : N) (a : OmegaHaarAnchorIndex) (x y : H p)
    (ho : B p x y = 𝟘) (hz : P p a (A p x y) = Z p) :
    E p (P p a x) * E p x ≤ E p (Q p a x) * E p y := by
    have hc := ff_drp_complete_depletion_cross p a x y ho hz
    have hs := ff_drp_reservoir_orthogonal_cross_balance p a x y ho
    rw [hc] at hs
    rw [omegaHaarCompletion_reminimize_add] at hz
    have hy := congrArg (B p (P p a y)) hz
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_comm p (P p a y) (P p a x),omegaHaarCompletion_pair_self] at hy
    have he := congrArg (fun t => t + -(B p (P p a x) (P p a y))) hs
    rw [add_comm (B p (P p a x) (P p a y)),add_assoc,add_neg_cancel,add_zero,zero_add] at he
    have he' := congrArg (fun t => t + -(B p (P p a x) (P p a y))) hy
    rw [add_comm (B p (P p a x) (P p a y)),add_assoc,add_neg_cancel,add_zero,zero_add] at he'
    have hp : E p (P p a y) = E p (P p a x) := he'.trans he.symm
    have h := ff_drp_complete_depletion_leakage p a x y ho (by rw [omegaHaarCompletion_reminimize_add]; exact hz)
    rw [omegaHaarCompletion_reminimize_pythagoras p a x,omegaHaarCompletion_reminimize_pythagoras p a y,
        hp,left_distrib,left_distrib,mul_comm (E p (P p a x)) (E p (Q p a x))]
    rw [add_comm (E p (P p a x) * E p (P p a x))]
    exact TreeR.add_le_add_left (E p (Q p a x) * E p (P p a x)) h

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ff_drp_fixed_ready_overlap
#print axioms LocalStar.Rootless.ff_drp_fixed_ready_unreachable
#print axioms LocalStar.Rootless.ff_drp_ready_cycle_pair
#print axioms LocalStar.Rootless.ff_drp_complete_depletion_cross
#print axioms LocalStar.Rootless.ff_drp_complete_depletion_leakage
#print axioms LocalStar.Rootless.ff_drp_complete_depletion_energy
