import Phase3_0185.GenesisDRPPhaseRelease

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i2" => s (s o)
local notation "i4" => s (s i2)
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "E" => omegaHaarCompletion_energy

private def collC0 : Child (r248Arity i4) := ⟨o, by decide⟩
private def collC1 : Child (r248Arity i4) := ⟨s o, by decide⟩
private def collC2 : Child (r248Arity i4) := ⟨i2, by decide⟩
private def collC3 : Child (r248Arity i4) := ⟨s i2, by decide⟩

local notation "M" => ffDRPReleaseMode

def ffDRPCollectiveFirst (p : N) (g : FFLateralSite) : H p := M p g collC0 o

def ffDRPCollectiveSecond (p : N) (g : FFLateralSite) : H p := M p g collC1 o

def ffDRPCollectiveMouth (p : N) (g : FFLateralSite) : H p := M p g collC2 o

private theorem coll_unit (p : N) (g : FFLateralSite) (c : Child (r248Arity i4)) (j : TreeN) :
    B p (M p g c j) (M p g c j) = 𝟙 :=
    (ff_buffer_arm_gram p g.node i4 c).1 j

private theorem coll_cross (p : N) (g : FFLateralSite) (c d : Child (r248Arity i4))
    (h : c.idx ≠ d.idx) (j k : TreeN) : B p (M p g c j) (M p g d k) = 𝟘 := by
    have hf : P p (ffBufferRead g.node i4 c) (M p g c j) = M p g c j := ff_buffer_read_same p g.node i4 c j
    have hz : P p (ffBufferRead g.node i4 c) (M p g d k) = Z p := ff_buffer_read_cross p g.node i4 c d h k
    rw [← hf,omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]

private theorem coll_swap_pair (p : N) (u v x y : H p) (hu : B p u u = 𝟙)
    (hv : B p v v = 𝟙) (hvu : B p v u = 𝟘) :
    B p (ffOutletRankReflection p 𝟙 (D p u v) x) (ffOutletRankReflection p 𝟙 (D p u v) y) = B p x y := by
    apply ff_outlet_rank_pair
    exact ff_outlet_matched_reflection p 𝟙 u v (by rw [one_mul,hu]) (hv.trans hu.symm) hvu

private theorem coll_swap_right (p : N) (u v : H p) (hu : B p u u = 𝟙)
    (hv : B p v v = 𝟙) (hvu : B p v u = 𝟘) : ffOutletRankReflection p 𝟙 (D p u v) v = u := by
    have h := ff_outlet_rank_involutive p 𝟙 (D p u v) u
        (ff_outlet_matched_reflection p 𝟙 u v (by rw [one_mul,hu]) (hv.trans hu.symm) hvu)
    rw [ff_outlet_matched_swap p 𝟙 u v (by rw [one_mul,hu]) hvu] at h
    exact h

private theorem coll_swap_pass (p : N) (u v x : H p) (hu : B p u x = 𝟘) (hv : B p v x = 𝟘) :
    ffOutletRankReflection p 𝟙 (D p u v) x = x := by
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left,hu,hv,neg_zero,add_zero]

def ffDRPCollectiveGate (p : N) (g : FFLateralSite) (x : H p) : H p :=
    ffOutletRankReflection p 𝟙 (D p (ffDRPCollectiveMouth p g) (ffDRPCollectiveFirst p g))
      (ffOutletRankReflection p 𝟙 (D p (ffDRPCollectiveFirst p g) (ffDRPCollectiveSecond p g)) x)

theorem ff_drp_collective_gate_pair (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffDRPCollectiveGate p g x) (ffDRPCollectiveGate p g y) = B p x y := by
    unfold ffDRPCollectiveGate ffDRPCollectiveMouth ffDRPCollectiveFirst ffDRPCollectiveSecond
    rw [coll_swap_pair p _ _ _ _ (coll_unit p g collC2 o) (coll_unit p g collC0 o) (coll_cross p g collC0 collC2 (by decide) o o),
        coll_swap_pair p _ _ _ _ (coll_unit p g collC0 o) (coll_unit p g collC1 o) (coll_cross p g collC1 collC0 (by decide) o o)]

theorem ff_drp_collective_gate_cycle (p : N) (g : FFLateralSite) :
    ffDRPCollectiveGate p g (ffDRPCollectiveMouth p g) = ffDRPCollectiveFirst p g ∧
    ffDRPCollectiveGate p g (ffDRPCollectiveFirst p g) = ffDRPCollectiveSecond p g ∧
    ffDRPCollectiveGate p g (ffDRPCollectiveSecond p g) = ffDRPCollectiveMouth p g := by
    unfold ffDRPCollectiveGate ffDRPCollectiveMouth ffDRPCollectiveFirst ffDRPCollectiveSecond
    constructor
    · rw [coll_swap_pass p _ _ _ (coll_cross p g collC0 collC2 (by decide) o o) (coll_cross p g collC1 collC2 (by decide) o o),
          ff_outlet_matched_swap p 𝟙 (M p g collC2 o) (M p g collC0 o) (by rw [one_mul,coll_unit]) (coll_cross p g collC0 collC2 (by decide) o o)]
    constructor
    · rw [ff_outlet_matched_swap p 𝟙 (M p g collC0 o) (M p g collC1 o) (by rw [one_mul,coll_unit]) (coll_cross p g collC1 collC0 (by decide) o o),
          coll_swap_pass p _ _ _ (coll_cross p g collC2 collC1 (by decide) o o) (coll_cross p g collC0 collC1 (by decide) o o)]
    · rw [coll_swap_right p _ _ (coll_unit p g collC0 o) (coll_unit p g collC1 o) (coll_cross p g collC1 collC0 (by decide) o o),
          coll_swap_right p _ _ (coll_unit p g collC2 o) (coll_unit p g collC0 o) (coll_cross p g collC0 collC2 (by decide) o o)]

private theorem coll_stationary (p : N) (g : FFLateralSite) (c : Child (r248Arity i4))
    (ho : c.idx ≠ (ffDRPRegisterSite g).first.out.idx) (hi : c.idx ≠ (ffDRPRegisterSite g).first.inlet.idx) :
    L p (ffDRPRegisterSite g).first false (M p g c o) = M p g c o := by
    let r := (ffDRPRegisterSite g).first
    have hf : P p (ffBufferRead r.node r.arity c) (M p g c o) = M p g c o := ff_buffer_read_same p r.node r.arity c o
    have h := ff_lateral_other_cut_fixed p r false c ho hi (M p g c o)
    rw [hf] at h
    exact h

def ffDRPCollectiveRound (p : N) (g : FFLateralSite) (x : H p) : H p :=
    L p (ffDRPRegisterSite g).first false (ffDRPCollectiveGate p g x)

theorem ff_drp_collective_round_pair (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffDRPCollectiveRound p g x) (ffDRPCollectiveRound p g y) = B p x y := by
    unfold ffDRPCollectiveRound
    rw [ff_lateral_limit_pair,ff_drp_collective_gate_pair]

theorem ff_drp_collective_arrival (p : N) (g : FFLateralSite) :
    ffDRPCollectiveRound p g (ffLateralIn p (ffDRPRegisterSite g).first o) = ffDRPCollectiveMouth p g := by
    have h : ffLateralIn p (ffDRPRegisterSite g).first o = M p g collC3 o := rfl
    unfold ffDRPCollectiveRound ffDRPCollectiveGate ffDRPCollectiveMouth ffDRPCollectiveFirst ffDRPCollectiveSecond
    rw [h,coll_swap_pass p _ _ _ (coll_cross p g collC0 collC3 (by decide) o o) (coll_cross p g collC1 collC3 (by decide) o o),
        coll_swap_pass p _ _ _ (coll_cross p g collC2 collC3 (by decide) o o) (coll_cross p g collC0 collC3 (by decide) o o),← h]
    exact (ff_lateral_limit_arrows p (ffDRPRegisterSite g).first o).1

theorem ff_drp_collective_load (p : N) (g : FFLateralSite) :
    ffDRPCollectiveRound p g (ffDRPCollectiveMouth p g) = ffDRPCollectiveFirst p g := by
    unfold ffDRPCollectiveRound
    rw [(ff_drp_collective_gate_cycle p g).1]
    exact coll_stationary p g collC0 (by intro h; cases h) (by intro h; cases h)

theorem ff_drp_collective_hold (p : N) (g : FFLateralSite) :
    ffDRPCollectiveRound p g (ffDRPCollectiveFirst p g) = ffDRPCollectiveSecond p g := by
    unfold ffDRPCollectiveRound
    rw [(ff_drp_collective_gate_cycle p g).2.1]
    exact coll_stationary p g collC1 (by intro h; cases h) (by intro h; cases h)

theorem ff_drp_collective_release (p : N) (g : FFLateralSite) :
    ffDRPCollectiveRound p g (ffDRPCollectiveSecond p g) = ffLateralOut p (ffDRPRegisterSite g).first (s o) := by
    unfold ffDRPCollectiveRound
    rw [(ff_drp_collective_gate_cycle p g).2.2]
    exact (ff_lateral_limit_arrows p (ffDRPRegisterSite g).first o).2.1

theorem ff_drp_collective_memory_dark (p : N) (g : FFLateralSite) :
    P p (ffBufferRead g.node i4 collC2) (ffDRPCollectiveFirst p g) = Z p ∧
    P p (ffBufferRead g.node i4 collC2) (ffDRPCollectiveSecond p g) = Z p :=
    ⟨ff_buffer_read_cross p g.node i4 collC2 collC0 (by decide) o,
     ff_buffer_read_cross p g.node i4 collC2 collC1 (by decide) o⟩

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ff_drp_collective_gate_pair
#print axioms LocalStar.Rootless.ff_drp_collective_gate_cycle
#print axioms LocalStar.Rootless.ff_drp_collective_round_pair
#print axioms LocalStar.Rootless.ff_drp_collective_arrival
#print axioms LocalStar.Rootless.ff_drp_collective_load
#print axioms LocalStar.Rootless.ff_drp_collective_hold
#print axioms LocalStar.Rootless.ff_drp_collective_release
#print axioms LocalStar.Rootless.ff_drp_collective_memory_dark
