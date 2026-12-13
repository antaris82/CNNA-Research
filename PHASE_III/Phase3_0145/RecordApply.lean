import Phase3_0145.HoldingApply
import Phase3_0143.ProtectedRecord
import Phase3_0142.CorrectedOutput

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "zV" => omegaHaarCompletion_zero
local notation "lch" => p3daBinaryChild
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "hold" => (fun z => p3daBinaryMode (oZ z) [lch])
local notation "r" => p3csEmitted
local notation "d3" => TreeN.succ (TreeN.succ TreeN.one)
local notation "d4" => TreeN.succ d3
local notation "d5" => TreeN.succ d4
local notation "c" => TreeR.ofQ ((natCast d4 : QStar)*inv (natCast d5))
local notation "d" => TreeR.ofQ ((natCast d3 : QStar)*inv (natCast d5))

def p3raIncoming (z : TreeZ) : TreeN → H (oZ z)
  | [] => p3daBinaryMode (oZ z) []
  | _::k => p3caBack z (p3raIncoming z k)

local notation "i" => p3raIncoming

theorem p3ra_incoming_step (z : TreeZ) (k : TreeN) :
    p3csStep z (i z (TreeN.succ k)) = i z k :=
  p3ca_step_back z _

theorem p3ra_back_pair (z : TreeZ) (x v : H (oZ z)) :
    ip (oZ z) (p3caBack z x) (p3caBack z v) = ip (oZ z) x v := by
  rw [← p3cs_step_pair,p3ca_step_back,p3ca_step_back]

theorem p3ra_r_i (z : TreeZ) (n k : TreeN) :
    ip (oZ z) (r z n) (i z k) = 𝟘 := by
  induction k generalizing n with
  | nil =>
    rw [omegaHaarCompletion_pair_comm]
    exact p3pp_packet_pair (oZ z) _ (TreeN.succ (TreeN.succ n)) [] _ _
      (p3cs_spine_ne (TreeN.succ n) []) (p3pp_seed_packet (oZ z) _ []) (p3pp_emission_packet (oZ z) _)
  | cons _ k ih =>
    change ip (oZ z) (r z n) (i z (TreeN.succ k)) = _
    rw [← p3cs_step_pair,p3cs_actual_shift,p3ra_incoming_step]
    exact ih _

theorem p3ra_h_i (z : TreeZ) (k : TreeN) :
    ip (oZ z) (hold z) (i z k) = 𝟘 := by
  induction k with
  | nil => exact p3da_binary_mode_orth (oZ z) [lch] [] (by intro h; cases h)
  | cons _ k ih =>
    change ip (oZ z) (hold z) (i z (TreeN.succ k)) = _
    rw [← p3cs_step_pair,p3ca_actual_h,p3ra_incoming_step,r169Frame_pair_left,ih,p3ra_r_i,
      mul_zero,zero_add,mul_zero]

theorem p3ra_i_unit (z : TreeZ) (k : TreeN) : ip (oZ z) (i z k) (i z k) = 𝟙 := by
  induction k with
  | nil => exact p3da_binary_mode_unit (oZ z) []
  | cons _ k ih =>
    change ip (oZ z) (p3caBack z (i z k)) (p3caBack z (i z k)) = _
    rw [p3ra_back_pair,ih]

theorem p3ra_i_orth (z : TreeZ) (j k : TreeN) (hn : j ≠ k) :
    ip (oZ z) (i z j) (i z k) = 𝟘 := by
  have hh (n : TreeN) : ip (oZ z) (i z TreeN.zero) (i z (TreeN.succ n)) = 𝟘 := by
    change ip (oZ z) (p3daBinaryMode (oZ z) []) (i z (TreeN.succ n)) = _
    rw [← p3cs_step_pair,p3ca_actual_i,p3ra_incoming_step,r169Frame_pair_left,p3ra_h_i,p3ra_r_i,
      mul_zero,zero_add,mul_zero]
  induction j generalizing k with
  | nil =>
    cases k with
    | nil => exact False.elim (hn rfl)
    | cons _ k => exact hh k
  | cons _ j ih =>
    cases k with
    | nil => rw [omegaHaarCompletion_pair_comm]; exact hh j
    | cons _ k =>
      change ip (oZ z) (p3caBack z (i z j)) (p3caBack z (i z k)) = _
      rw [p3ra_back_pair]
      exact ih k (fun h => hn (congrArg TreeN.succ h))

def p3raRead (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  sc (oZ z) (ip (oZ z) (r z TreeN.zero) (p3csStep z x)) (r z TreeN.zero)

theorem p3ra_read_add (z : TreeZ) (x v : H (oZ z)) :
    p3raRead z (ad (oZ z) x v) = ad (oZ z) (p3raRead z x) (p3raRead z v) := by
  unfold p3raRead
  rw [p3ca_step_add,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_scale_add_scalar]

theorem p3ra_read_scale (z : TreeZ) (a : TreeR QStar) (x : H (oZ z)) :
    p3raRead z (sc (oZ z) a x) = sc (oZ z) a (p3raRead z x) := by
  unfold p3raRead
  rw [p3ca_step_scale,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_scale_mul]

theorem p3ra_read_delayed (z : TreeZ) (k : TreeN) :
    p3raRead z (i z (TreeN.succ k)) = zV (oZ z) := by
  unfold p3raRead
  rw [p3ra_incoming_step,p3ra_r_i,omegaHaarCompletion_scale_zero]

theorem p3ra_r_h (z : TreeZ) : ip (oZ z) (r z TreeN.zero) (hold z) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm]
  exact p3pp_packet_pair (oZ z) _ TreeN.one [lch] _ _ (p3cs_spine_ne TreeN.zero [lch])
    (p3pp_seed_packet (oZ z) _ _) (p3pp_emission_packet (oZ z) _)

theorem p3ra_read_held (z : TreeZ) :
    p3raRead z (hold z) = sc (oZ z) d (r z TreeN.zero) := by
  unfold p3raRead
  rw [p3ca_actual_h,r169Frame_pair_right,p3ra_r_h,p3cs_emitted_unit,mul_zero,zero_add,mul_one]

theorem p3ra_read_incoming (z : TreeZ) :
    p3raRead z (i z TreeN.zero) = sc (oZ z) c (r z TreeN.zero) := by
  unfold p3raRead
  change sc (oZ z) (ip (oZ z) (r z TreeN.zero) (p3csStep z (p3daBinaryMode (oZ z) []))) _ = _
  rw [p3ca_actual_i,r169Frame_pair_right,p3ra_r_h,p3cs_emitted_unit,mul_zero,zero_add,mul_one]

def p3raQuiet (z : TreeZ) : H (oZ z) :=
  p3prQuiet (oZ z) (i z TreeN.one) (i z (TreeN.succ TreeN.one)) (i z d3) (i z d4)

def p3raCollision (z : TreeZ) : H (oZ z) := p3prMatching (oZ z) (i z TreeN.zero) (p3raQuiet z)

theorem p3ra_actual_record_collision (z : TreeZ) :
    p3raRead z (p3raCollision z) = p3raRead z (hold z) := by
  apply p3pr_match_read (oZ z) _ _ _ _ (r z TreeN.zero)
    (p3ra_read_add z) (p3ra_read_scale z) (p3ra_read_held z) (p3ra_read_incoming z)
  exact p3pr_quiet_read (oZ z) _ _ _ _ _
    (p3ra_read_add z) (p3ra_read_scale z) (p3ra_read_delayed z TreeN.zero)
    (p3ra_read_delayed z TreeN.one) (p3ra_read_delayed z (TreeN.succ TreeN.one))
    (p3ra_read_delayed z d3)

theorem p3ra_actual_record_unit (z : TreeZ) :
    ip (oZ z) (p3raCollision z) (p3raCollision z) = 𝟙 := by
  let k1 := TreeN.one
  let k2 := TreeN.succ k1
  let k3 := TreeN.succ k2
  let k4 := TreeN.succ k3
  have hQ := p3pr_quiet_energy (oZ z) (i z k1) (i z k2) (i z k3) (i z k4)
    (p3ra_i_unit z k1) (p3ra_i_unit z k2) (p3ra_i_unit z k3) (p3ra_i_unit z k4)
    (p3ra_i_orth z k1 k2 (by decide)) (p3ra_i_orth z k1 k3 (by decide))
    (p3ra_i_orth z k1 k4 (by decide)) (p3ra_i_orth z k2 k3 (by decide))
    (p3ra_i_orth z k2 k4 (by decide)) (p3ra_i_orth z k3 k4 (by decide))
  have hI := p3pr_quiet_orth (oZ z) (i z TreeN.zero) (i z k1) (i z k2) (i z k3) (i z k4)
    (p3ra_i_orth z TreeN.zero k1 (by decide)) (p3ra_i_orth z TreeN.zero k2 (by decide))
    (p3ra_i_orth z TreeN.zero k3 (by decide)) (p3ra_i_orth z TreeN.zero k4 (by decide))
  exact p3pr_match_energy (oZ z) (i z TreeN.zero) (p3raQuiet z) (p3ra_i_unit z TreeN.zero) hQ hI

theorem p3ra_actual_record_distinct (z : TreeZ) :
    ip (oZ z) (hold z) (p3raCollision z) = 𝟘 := by
  apply p3pr_match_dark (oZ z) _ _ _ (p3ra_h_i z _)
  apply p3pr_quiet_orth <;> exact p3ra_h_i z _


theorem p3ra_emitted_held_orth (z : TreeZ) (n : TreeN) :
    ip (oZ z) (hold z) (r z n) = 𝟘 :=
  p3pp_packet_pair (oZ z) _ (TreeN.succ n) [lch] _ _ (p3cs_spine_ne n [lch])
    (p3pp_seed_packet (oZ z) _ _) (p3pp_emission_packet (oZ z) _)

theorem p3ra_concrete_corrected_emission (z : TreeZ) (n : TreeN) (k : TreeR QStar) :
    let q := r249Deep (oZ z) TreeN.zero (TreeN.succ TreeN.one) [lch,lch]
    let v := omegaHaarCompletion_reminimize (oZ z) q (hold z)
    p3outCorrected (oZ z) q v k (r z n) = r z n := by
  intro q v
  have hn := p3pp_spine_le (oZ z) (TreeN.succ TreeN.one) n [lch,lch]
  have hcut : omegaHaarCompletion_reminimize (oZ z) q (r z n) = r z n := by
    have hc := p3cs_packet_cut (oZ z) (TreeN.succ TreeN.one) _ _ (p3pp_emission_packet (oZ z)
      (p3ppSpine n [lch,lch]))
    have he := omegaHaarCompletion_reminimize_nested_up (oZ z) _ _ hn (r z n)
    exact (congrArg (omegaHaarCompletion_reminimize (oZ z) q) hc.symm).trans he |>.trans hc
  apply p3out_fixed (oZ z) q v _ k hcut
  change ip (oZ z) (omegaHaarCompletion_reminimize (oZ z) q (hold z)) (r z n) = _
  rw [omegaHaarCompletion_reminimize_selfAdjoint,hcut,p3ra_emitted_held_orth]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ra_incoming_step
#print axioms LocalStar.Rootless.p3ra_back_pair
#print axioms LocalStar.Rootless.p3ra_r_i
#print axioms LocalStar.Rootless.p3ra_h_i
#print axioms LocalStar.Rootless.p3ra_i_unit
#print axioms LocalStar.Rootless.p3ra_i_orth
#print axioms LocalStar.Rootless.p3ra_read_add
#print axioms LocalStar.Rootless.p3ra_read_scale
#print axioms LocalStar.Rootless.p3ra_read_delayed
#print axioms LocalStar.Rootless.p3ra_r_h
#print axioms LocalStar.Rootless.p3ra_read_held
#print axioms LocalStar.Rootless.p3ra_read_incoming
#print axioms LocalStar.Rootless.p3ra_actual_record_collision
#print axioms LocalStar.Rootless.p3ra_actual_record_unit
#print axioms LocalStar.Rootless.p3ra_actual_record_distinct
#print axioms LocalStar.Rootless.p3ra_emitted_held_orth
#print axioms LocalStar.Rootless.p3ra_concrete_corrected_emission
