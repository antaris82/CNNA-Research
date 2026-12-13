import Phase3_0176.GenesisPersistentPhaseReadout

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "En" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "U" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "C" => ffPhaseOutput

private theorem ff_stationarity_gram (p : N) (g : FFLateralSite) : ffCycleGram p (X p g) :=
  ff_buffer_arm_gram p g.node g.arity g.out

private theorem ff_stationarity_next_ne (n : TreeN) : n ≠ s n :=
  fun h => TreeN.lt_irrefl (s n) (h ▸ TreeN.lt_succ_self n)

private theorem ff_stationarity_two_ne (n : TreeN) : n ≠ s (s n) :=
  fun h => (TreeN.lt_irrefl n) (by
    have hh := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) (TreeN.le_of_lt (TreeN.lt_succ_self (s n)))
    rw [← h] at hh
    exact hh)

theorem ff_stationarity_flat_fixed (p : N) (g : FFLateralSite) (n : TreeN) :
    P p (C g) (ffPersistentOutputFlat p g n) = ffPersistentOutputFlat p g n := by
  induction n with
  | nil =>
    change P p (C g) (Z p) = Z p
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,
      omegaHaarCompletion_pair_zero_right]
  | cons u n ih =>
    cases u
    change P p (C g) (A p (ffPersistentOutputFlat p g n) (X p g n)) = A p (ffPersistentOutputFlat p g n) (X p g n)
    rw [omegaHaarCompletion_reminimize_add,ih,show P p (C g) (X p g n) = X p g n from ff_buffer_read_same p g.node g.arity g.out n]

theorem ff_stationarity_flat_defect_effect (p : N) (g : FFLateralSite) (n : TreeN) :
    ffPersistentPhaseEffect p g true (ffPersistentOutputFlat p g (s n)) =
      (ofQ (eps (K := QStar) TreeN.one) * ofQ (eps (K := QStar) TreeN.one)) * (𝟙+𝟙) := by
  unfold ffPersistentPhaseEffect
  rw [ff_stationarity_flat_fixed]
  simp only [ite_true,omegaHaarCompletion_energy_scale]
  have hd : D p (ffPersistentOutputFlat p g (s n)) (U p g false (ffPersistentOutputFlat p g (s n))) =
      D p (X p g o) (X p g (s n)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    have h := congrArg (B p z) (ff_phase_flat_boundary p g (s n))
    simp only [omegaHaarCompletion_pair_difference_right] at h
    simp only [omegaHaarCompletion_pair_difference_right]
    have h' := congrArg Neg.neg h
    simp only [neg_add,neg_neg] at h'
    rw [add_comm (-(B p z (U p g false (ffPersistentOutputFlat p g (s n))))),
      add_comm (-(B p z (X p g (s n))))] at h'
    exact h'
  rw [hd,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    (ff_stationarity_gram p g).2 o (s n) (by intro h; cases h),
    (ff_stationarity_gram p g).2 (s n) o (by intro h; cases h),
    (ff_stationarity_gram p g).1,(ff_stationarity_gram p g).1,neg_zero,add_zero,zero_add,neg_neg]

theorem ff_stationarity_flat_effect_balance (p : N) (g : FFLateralSite) (n : TreeN) :
    ffPersistentPhaseEffect p g true (ffPersistentOutputFlat p g n) +
      ffPersistentPhaseEffect p g false (ffPersistentOutputFlat p g n) = ofQ (natCast n : QStar) := by
  rw [ff_phase_effect_complete,ff_stationarity_flat_fixed,ff_phase_flat_energy]

theorem ff_stationarity_cross_age (p : N) (g : FFLateralSite) (n : TreeN) :
    B p (ffPersistentPhasePacket p g n 𝟙) (ffPersistentPhasePacket p g (s n) (-𝟙)) = 𝟙 := by
  unfold ffPersistentPhasePacket
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,one_mul,neg_mul]
  rw [(ff_stationarity_gram p g).2 n (s n) (ff_stationarity_next_ne n),
    (ff_stationarity_gram p g).2 n (s (s n)) (ff_stationarity_two_ne n),
    (ff_stationarity_gram p g).2 (s n) (s (s n)) (ff_stationarity_next_ne (s n)),
    (ff_stationarity_gram p g).1]
  simp only [neg_zero,zero_add,add_zero]

theorem ff_stationarity_no_sharp_cut (p : N) (g : FFLateralSite) (n : TreeN)
    (a : OmegaHaarAnchorIndex)
    (hp : P p a (ffPersistentPhasePacket p g n 𝟙) = ffPersistentPhasePacket p g n 𝟙)
    (hm : P p a (ffPersistentPhasePacket p g (s n) (-𝟙)) = Z p) : False := by
  have he : B p (ffPersistentPhasePacket p g n 𝟙) (ffPersistentPhasePacket p g (s n) (-𝟙)) = 𝟘 := by
    calc
      _ = B p (P p a (ffPersistentPhasePacket p g n 𝟙)) (ffPersistentPhasePacket p g (s n) (-𝟙)) :=
        congrArg (fun x => B p x (ffPersistentPhasePacket p g (s n) (-𝟙))) hp.symm
      _ = _ := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hm,omegaHaarCompletion_pair_zero_right]
  rw [ff_stationarity_cross_age] at he
  exact TreeR.lt_irrefl (𝟘 : TreeR QStar) (by have h := TreeR.zero_lt_one (K := QStar); rw [he] at h; exact h)

theorem ff_stationarity_inlet_pullback (p : N) (g : FFLateralSite) (n j : TreeN) (x : H p) :
    B p (ffLateralIn p g j) (cnnaMemory_iter p (U p g false) n x) =
      B p (ffLateralIn p g (n+j)) x := by
  induction n generalizing j with
  | nil => rfl
  | cons u n ih =>
    cases u
    change B p (ffLateralIn p g j) (U p g false (cnnaMemory_iter p (U p g false) n x)) =
      B p (ffLateralIn p g (s (n+j))) x
    rw [← (ff_lateral_limit_arrows p g j).2.2.1,ff_lateral_limit_pair,ih,TreeN.add_succ]

theorem ff_stationarity_capture_step (p : N) (g : FFLateralSite) (n : TreeN) (x : H p) :
    En p (P p (C g) (cnnaMemory_iter p (U p g false) (s n) x)) =
      En p (P p (C g) (cnnaMemory_iter p (U p g false) n x)) +
        B p (ffLateralIn p g n) x * B p (ffLateralIn p g n) x := by
  change En p (P p (C g) (U p g false (cnnaMemory_iter p (U p g false) n x))) = _
  rw [show En p (P p (C g) (U p g false (cnnaMemory_iter p (U p g false) n x))) = En p (P p (C g) (cnnaMemory_iter p (U p g false) n x)) + B p (ffLateralIn p g o) (cnnaMemory_iter p (U p g false) n x) * B p (ffLateralIn p g o) (cnnaMemory_iter p (U p g false) n x) from ff_lateral_limit_capture_energy p g _,ff_stationarity_inlet_pullback,TreeN.add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stationarity_flat_fixed
#print axioms LocalStar.Rootless.ff_stationarity_flat_defect_effect
#print axioms LocalStar.Rootless.ff_stationarity_flat_effect_balance
#print axioms LocalStar.Rootless.ff_stationarity_cross_age
#print axioms LocalStar.Rootless.ff_stationarity_no_sharp_cut

#print axioms LocalStar.Rootless.ff_stationarity_inlet_pullback
#print axioms LocalStar.Rootless.ff_stationarity_capture_step
