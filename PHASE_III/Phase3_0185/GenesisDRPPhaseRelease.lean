import Phase3_0185.GenesisDRPDelayDilation
import Phase3_0184.GenesisDRPSharpPackets

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i2" => s (s o)
local notation "i4" => s (s i2)
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "L" => ffLateralLimit

private def releaseC0 : Child (r248Arity i4) := ⟨o, by decide⟩
private def releaseC1 : Child (r248Arity i4) := ⟨s o, by decide⟩
private def releaseC2 : Child (r248Arity i4) := ⟨i2, by decide⟩
private def releaseC4 : Child (r248Arity i4) := ⟨i4, by decide⟩

def ffDRPReleaseMode (p : N) (g : FFLateralSite) (c : Child (r248Arity i4)) (j : TreeN) : H p :=
  ffBufferMode p g.node i4 (ffBufferWord i4 c j)

private theorem release_unit (p : N) (g : FFLateralSite) (c : Child (r248Arity i4)) (j : TreeN) :
    B p (ffDRPReleaseMode p g c j) (ffDRPReleaseMode p g c j) = 𝟙 :=
  (ff_buffer_arm_gram p g.node i4 c).1 j

private theorem release_cross (p : N) (g : FFLateralSite) (c d : Child (r248Arity i4))
    (h : c.idx ≠ d.idx) (j k : TreeN) :
    B p (ffDRPReleaseMode p g c j) (ffDRPReleaseMode p g d k) = 𝟘 := by
  have hf : P p (ffBufferRead g.node i4 c) (ffDRPReleaseMode p g c j) = ffDRPReleaseMode p g c j :=
    ff_buffer_read_same p g.node i4 c j
  have hz : P p (ffBufferRead g.node i4 c) (ffDRPReleaseMode p g d k) = Z p :=
    ff_buffer_read_cross p g.node i4 c d h k
  rw [← hf,omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]

private theorem release_age (p : N) (g : FFLateralSite) (c : Child (r248Arity i4)) (j k : TreeN)
    (h : j ≠ k) : B p (ffDRPReleaseMode p g c j) (ffDRPReleaseMode p g c k) = 𝟘 :=
  (ff_buffer_arm_gram p g.node i4 c).2 j k h

def ffDRPPhaseReady (p : N) (g : FFLateralSite) : H p :=
  A p (ffDRPReleaseMode p g releaseC0 o) (ffDRPReleaseMode p g releaseC1 o)

def ffDRPPhaseArmed (p : N) (g : FFLateralSite) : H p :=
  D p (ffDRPReleaseMode p g releaseC0 o) (ffDRPReleaseMode p g releaseC1 o)

def ffDRPPhaseRecord (p : N) (g : FFLateralSite) (j : TreeN) : H p :=
  A p (ffDRPReleaseMode p g releaseC2 j) (ffDRPReleaseMode p g releaseC4 j)

def ffDRPPhaseReleaseGate (p : N) (g : FFLateralSite) (x : H p) : H p :=
  ffDRPDelayCell p (ffDRPPhaseArmed p g) (ffDRPPhaseRecord p g o) x

theorem ff_drp_phase_release_gram (p : N) (g : FFLateralSite) :
    B p (ffDRPPhaseArmed p g) (ffDRPPhaseArmed p g) = 𝟙+𝟙 ∧
    B p (ffDRPPhaseRecord p g o) (ffDRPPhaseRecord p g o) = 𝟙+𝟙 ∧
    B p (ffDRPPhaseRecord p g o) (ffDRPPhaseArmed p g) = 𝟘 ∧
    B p (ffDRPPhaseArmed p g) (ffDRPPhaseReady p g) = 𝟘 ∧
    B p (ffDRPPhaseRecord p g o) (ffDRPPhaseReady p g) = 𝟘 := by
  simp only [ffDRPPhaseArmed,ffDRPPhaseRecord,ffDRPPhaseReady,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    release_unit,release_cross p g releaseC0 releaseC1 (by decide),
    release_cross p g releaseC1 releaseC0 (by decide),
    release_cross p g releaseC2 releaseC4 (by decide),
    release_cross p g releaseC4 releaseC2 (by decide),
    release_cross p g releaseC2 releaseC0 (by decide),
    release_cross p g releaseC2 releaseC1 (by decide),
    release_cross p g releaseC4 releaseC0 (by decide),
    release_cross p g releaseC4 releaseC1 (by decide),
    neg_zero,add_zero,zero_add,neg_neg,add_neg_cancel,true_and]

theorem ff_drp_phase_release_gate_pair (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffDRPPhaseReleaseGate p g x) (ffDRPPhaseReleaseGate p g y) = B p x y := by
  obtain ⟨hd,hm,hmd,_,_⟩ := ff_drp_phase_release_gram p g
  exact ff_drp_delay_cell_pair p _ _ x y hd hm hmd

theorem ff_drp_phase_release_gate_exact (p : N) (g : FFLateralSite) :
    ffDRPPhaseReleaseGate p g (ffDRPPhaseReady p g) = ffDRPPhaseReady p g ∧
    ffDRPPhaseReleaseGate p g (ffDRPPhaseArmed p g) = ffDRPPhaseRecord p g o := by
  obtain ⟨hd,hm,hmd,hds,hms⟩ := ff_drp_phase_release_gram p g
  have hs := ff_drp_delay_cell_action p (ffDRPPhaseReady p g) (ffDRPPhaseArmed p g)
    (ffDRPPhaseRecord p g o) 𝟙 𝟘 𝟘 hd hm hmd hds hms
  have ht := ff_drp_delay_cell_action p (ffDRPPhaseReady p g) (ffDRPPhaseArmed p g)
    (ffDRPPhaseRecord p g o) 𝟘 𝟙 𝟘 hd hm hmd hds hms
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero] at hs ht
  exact ⟨hs,ht⟩

theorem ff_drp_phase_release_initial_same (p : N) (g : FFLateralSite) :
    P p (ffBufferRead g.node i4 releaseC0) (ffDRPPhaseReady p g) = ffDRPReleaseMode p g releaseC0 o ∧
    P p (ffBufferRead g.node i4 releaseC0) (ffDRPPhaseArmed p g) = ffDRPReleaseMode p g releaseC0 o := by
  have hf : P p (ffBufferRead g.node i4 releaseC0) (ffDRPReleaseMode p g releaseC0 o) =
      ffDRPReleaseMode p g releaseC0 o := ff_buffer_read_same p g.node i4 releaseC0 o
  have hz : P p (ffBufferRead g.node i4 releaseC0) (ffDRPReleaseMode p g releaseC1 o) = Z p :=
    ff_buffer_read_cross p g.node i4 releaseC0 releaseC1 (by decide) o
  constructor
  · unfold ffDRPPhaseReady
    rw [omegaHaarCompletion_reminimize_add,hf,hz,omegaHaarCompletion_add_zero]
  · unfold ffDRPPhaseArmed
    rw [omegaHaarCompletion_reminimize_difference,hf,hz,p3gp_difference_zero_right]

theorem ff_drp_phase_release_old_record_pass (p : N) (g : FFLateralSite) (j : TreeN) :
    ffDRPPhaseReleaseGate p g (ffDRPPhaseRecord p g (s j)) = ffDRPPhaseRecord p g (s j) := by
  unfold ffDRPPhaseReleaseGate ffDRPDelayCell
  apply ff_outlet_rank_pass
  simp only [ffDRPPhaseArmed,ffDRPPhaseRecord,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    release_cross p g releaseC0 releaseC2 (by decide),release_cross p g releaseC0 releaseC4 (by decide),
    release_cross p g releaseC1 releaseC2 (by decide),release_cross p g releaseC1 releaseC4 (by decide),
    release_cross p g releaseC2 releaseC4 (by decide),release_cross p g releaseC4 releaseC2 (by decide),
    release_age p g releaseC2 o (s j) (Ne.symm (TreeN.succ_ne_zero j)),
    release_age p g releaseC4 o (s j) (Ne.symm (TreeN.succ_ne_zero j)),neg_zero,add_zero]

private theorem release_register_advance (p : N) (g : FFLateralSite) (j : TreeN) :
    ffPairedLateralStep p (ffDRPRegisterSite g) (ffDRPPhaseRecord p g j) = ffDRPPhaseRecord p g (s j) := by
  let r := ffDRPRegisterSite g
  have h1 : ffDRPReleaseMode p g releaseC2 j = ffLateralOut p r.first j := rfl
  have h2 : ffDRPReleaseMode p g releaseC4 j = ffLateralOut p r.second j := rfl
  have h3 : ffDRPReleaseMode p g releaseC2 (s j) = ffLateralOut p r.first (s j) := rfl
  have h4 : ffDRPReleaseMode p g releaseC4 (s j) = ffLateralOut p r.second (s j) := rfl
  have hf : L p r.first false (ffLateralOut p r.second j) = ffLateralOut p r.second j := by
    have hh := ff_lateral_other_cut_fixed p r.first false r.secondOut (Ne.symm r.outOut) (Ne.symm r.inOut)
      (ffLateralOut p r.second j)
    rw [show P p (ffBufferRead r.first.node r.first.arity r.secondOut) (ffLateralOut p r.second j) =
        ffLateralOut p r.second j from ff_buffer_read_same p r.first.node r.first.arity r.secondOut j] at hh
    exact hh
  have hg : L p r.second false (ffLateralOut p r.first (s j)) = ffLateralOut p r.first (s j) := by
    have hh := ff_lateral_other_cut_fixed p r.second false r.first.out r.outOut r.outIn
      (ffLateralOut p r.first (s j))
    rw [show P p (ffBufferRead r.second.node r.second.arity r.first.out) (ffLateralOut p r.first (s j)) =
        ffLateralOut p r.first (s j) from ff_buffer_read_same p r.first.node r.first.arity r.first.out (s j)] at hh
    exact hh
  unfold ffDRPPhaseRecord
  rw [h1,h2,h3,h4]
  change L p r.second false (L p r.first false (A p (ffLateralOut p r.first j) (ffLateralOut p r.second j))) = _
  rw [ff_lateral_limit_add,(ff_lateral_limit_arrows p r.first j).2.1,hf,
      ff_lateral_limit_add,hg,(ff_lateral_limit_arrows p r.second j).2.1]

def ffDRPPhaseReleaseRound (p : N) (g : FFLateralSite) (x : H p) : H p :=
  ffPairedLateralStep p (ffDRPRegisterSite g) (ffDRPPhaseReleaseGate p g x)

theorem ff_drp_phase_release_round_pair (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffDRPPhaseReleaseRound p g x) (ffDRPPhaseReleaseRound p g y) = B p x y := by
  unfold ffDRPPhaseReleaseRound ffPairedLateralStep
  rw [ff_lateral_limit_pair,ff_lateral_limit_pair,ff_drp_phase_release_gate_pair]

theorem ff_drp_phase_release_round_armed (p : N) (g : FFLateralSite) :
    ffDRPPhaseReleaseRound p g (ffDRPPhaseArmed p g) = ffDRPPhaseRecord p g (s o) := by
  unfold ffDRPPhaseReleaseRound
  rw [(ff_drp_phase_release_gate_exact p g).2,release_register_advance]

theorem ff_drp_phase_release_round_old (p : N) (g : FFLateralSite) (j : TreeN) :
    ffDRPPhaseReleaseRound p g (ffDRPPhaseRecord p g (s j)) = ffDRPPhaseRecord p g (s (s j)) := by
  unfold ffDRPPhaseReleaseRound
  rw [ff_drp_phase_release_old_record_pass,release_register_advance]

private theorem release_ready_mode_advance (p : N) (g : FFLateralSite) (c : Child (r248Arity i4))
    (hc2 : c.idx ≠ (ffDRPRegisterSite g).first.out.idx)
    (hc3 : c.idx ≠ (ffDRPRegisterSite g).first.inlet.idx)
    (hc4 : c.idx ≠ (ffDRPRegisterSite g).second.out.idx)
    (hc5 : c.idx ≠ (ffDRPRegisterSite g).second.inlet.idx) :
    ffPairedLateralStep p (ffDRPRegisterSite g) (ffDRPReleaseMode p g c o) = ffDRPReleaseMode p g c o := by
  let r := ffDRPRegisterSite g
  have hf : P p (ffBufferRead r.first.node r.first.arity c) (ffDRPReleaseMode p g c o) = ffDRPReleaseMode p g c o :=
    ff_buffer_read_same p r.first.node r.first.arity c o
  have h1 := ff_lateral_other_cut_fixed p r.first false c hc2 hc3 (ffDRPReleaseMode p g c o)

  rw [hf] at h1
  have h2 := ff_lateral_other_cut_fixed p r.second false c hc4 hc5 (ffDRPReleaseMode p g c o)
  have hf2 : P p (ffBufferRead r.second.node r.second.arity c) (ffDRPReleaseMode p g c o) = ffDRPReleaseMode p g c o := ff_buffer_read_same p r.second.node r.second.arity c o
  rw [hf2] at h2
  unfold ffPairedLateralStep
  rw [h1,h2]

theorem ff_drp_phase_release_round_ready (p : N) (g : FFLateralSite) :
    ffDRPPhaseReleaseRound p g (ffDRPPhaseReady p g) = ffDRPPhaseReady p g := by
  have h0 := release_ready_mode_advance p g releaseC0 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  have h1 := release_ready_mode_advance p g releaseC1 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  unfold ffDRPPhaseReleaseRound
  rw [(ff_drp_phase_release_gate_exact p g).1]
  unfold ffDRPPhaseReady ffPairedLateralStep
  rw [ff_lateral_limit_add,ff_lateral_limit_add]
  change A p (ffPairedLateralStep p (ffDRPRegisterSite g) (ffDRPReleaseMode p g releaseC0 o))
      (ffPairedLateralStep p (ffDRPRegisterSite g) (ffDRPReleaseMode p g releaseC1 o)) = _
  rw [h0,h1]

theorem ff_drp_phase_release_record_cut (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffBufferRead g.node i4 releaseC0) (ffDRPPhaseRecord p g j) = Z p ∧
    P p (ffBufferRead g.node i4 releaseC2) (ffDRPPhaseRecord p g j) = ffDRPReleaseMode p g releaseC2 j := by
  unfold ffDRPPhaseRecord ffDRPReleaseMode
  constructor
  · rw [omegaHaarCompletion_reminimize_add,ff_buffer_read_cross p g.node i4 releaseC0 releaseC2 (by decide),
      ff_buffer_read_cross p g.node i4 releaseC0 releaseC4 (by decide),omegaHaarCompletion_zero_add]
  · rw [omegaHaarCompletion_reminimize_add,ff_buffer_read_same p g.node i4 releaseC2,
      ff_buffer_read_cross p g.node i4 releaseC2 releaseC4 (by decide),omegaHaarCompletion_add_zero]

theorem ff_drp_phase_release_initial_dark (p : N) (g : FFLateralSite) :
    P p (ffBufferRead g.node i4 releaseC2) (ffDRPPhaseReady p g) = Z p ∧
    P p (ffBufferRead g.node i4 releaseC2) (ffDRPPhaseArmed p g) = Z p := by
  unfold ffDRPPhaseReady ffDRPPhaseArmed ffDRPReleaseMode
  constructor
  · rw [omegaHaarCompletion_reminimize_add,ff_buffer_read_cross p g.node i4 releaseC2 releaseC0 (by decide),
      ff_buffer_read_cross p g.node i4 releaseC2 releaseC1 (by decide),omegaHaarCompletion_zero_add]
  · rw [omegaHaarCompletion_reminimize_difference,ff_buffer_read_cross p g.node i4 releaseC2 releaseC0 (by decide),
      ff_buffer_read_cross p g.node i4 releaseC2 releaseC1 (by decide)]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl

theorem ff_drp_phase_release_energy_read (p : N) (g : FFLateralSite) (j : TreeN) :
    E p (P p (ffBufferRead g.node i4 releaseC0) (ffDRPPhaseReady p g)) = 𝟙 ∧
    E p (P p (ffBufferRead g.node i4 releaseC0) (ffDRPPhaseArmed p g)) = 𝟙 ∧
    E p (P p (ffBufferRead g.node i4 releaseC0) (ffDRPPhaseRecord p g j)) = 𝟘 ∧
    E p (P p (ffBufferRead g.node i4 releaseC2) (ffDRPPhaseRecord p g j)) = 𝟙 := by
  obtain ⟨h1,h2⟩ := ff_drp_phase_release_initial_same p g
  obtain ⟨h3,h4⟩ := ff_drp_phase_release_record_cut p g j
  have h0 : E p (ffDRPReleaseMode p g releaseC0 o) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self,release_unit]
  have hj : E p (ffDRPReleaseMode p g releaseC2 j) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self,release_unit]
  have hz : E p (Z p) = 𝟘 := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
  rw [h1,h2,h3,h4,h0,hj,hz]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem ff_drp_phase_release_concrete_delay (p : N) (g : FFLateralSite) (a b c : TreeR QStar) :
    ffDRPDelayCell p (ffDRPPacket p g o true) (ffDRPPacket p g i2 false)
      (A p (omegaHaarCompletion_scale p a (ffDRPPacket p g o false))
        (A p (omegaHaarCompletion_scale p b (ffDRPPacket p g o true))
          (omegaHaarCompletion_scale p c (ffDRPPacket p g i2 false)))) =
      A p (omegaHaarCompletion_scale p a (ffDRPPacket p g o false))
        (A p (omegaHaarCompletion_scale p b (ffDRPPacket p g i2 false))
          (omegaHaarCompletion_scale p c (ffDRPPacket p g o true))) := by
  apply ff_drp_delay_cell_action
  · rw [ff_drp_packet_gram,ite_eq_left rfl]
  · rw [ff_drp_packet_gram,ite_eq_left rfl]
  · rw [omegaHaarCompletion_pair_comm]
    exact ff_drp_packets_disjoint p g o i2 (by decide) true false
  · rw [ff_drp_packet_gram,ite_eq_right (by decide : true ≠ false)]
  · rw [omegaHaarCompletion_pair_comm]
    exact ff_drp_packets_disjoint p g o i2 (by decide) false false

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_phase_release_gram
#print axioms LocalStar.Rootless.ff_drp_phase_release_gate_pair
#print axioms LocalStar.Rootless.ff_drp_phase_release_gate_exact
#print axioms LocalStar.Rootless.ff_drp_phase_release_initial_same
#print axioms LocalStar.Rootless.ff_drp_phase_release_old_record_pass
#print axioms LocalStar.Rootless.ff_drp_phase_release_round_pair
#print axioms LocalStar.Rootless.ff_drp_phase_release_round_armed
#print axioms LocalStar.Rootless.ff_drp_phase_release_round_old
#print axioms LocalStar.Rootless.ff_drp_phase_release_concrete_delay

#print axioms LocalStar.Rootless.ff_drp_phase_release_round_ready
#print axioms LocalStar.Rootless.ff_drp_phase_release_record_cut
#print axioms LocalStar.Rootless.ff_drp_phase_release_initial_dark

#print axioms LocalStar.Rootless.ff_drp_phase_release_energy_read
