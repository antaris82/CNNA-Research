import Phase3_0271.WindowRelease

/-! Running contacts may populate several record ages before saturation.
We prove the exact subspace and projected energy, without assigning an
unsupported discrete first-click time to a continuous partial transfer. -/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i4" => s (s (s (s o)))
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Ready" => ffDRPPhaseReady
local notation "Armed" => ffDRPPhaseArmed
local notation "Record" => ffDRPPhaseRecord
local notation "Round" => ffDRPPhaseReleaseRound

theorem round_add (p : N) (g : FFLateralSite) (x y : H p) :
    Round p g (A p x y) = A p (Round p g x) (Round p g y) := by
  unfold ffDRPPhaseReleaseRound ffPairedLateralStep ffDRPPhaseReleaseGate ffDRPDelayCell
  rw [ff_outlet_rank_add,ff_lateral_limit_add,ff_lateral_limit_add]

theorem round_scale (p : N) (g : FFLateralSite) (r : F) (x : H p) :
    Round p g (S p r x) = S p r (Round p g x) := by
  unfold ffDRPPhaseReleaseRound ffPairedLateralStep ffDRPPhaseReleaseGate ffDRPDelayCell
  rw [ff_outlet_rank_scale,ff_lateral_limit_scale,ff_lateral_limit_scale]

theorem contact_add (p : N) (g : FFLateralSite) (k x : F) (v w : H p) :
    contact p g k x (A p v w) = A p (contact p g k x v) (contact p g k x w) := by
  unfold contact gate
  rw [ff_outlet_rank_add,round_add]

theorem contact_scale (p : N) (g : FFLateralSite) (k x r : F) (v : H p) :
    contact p g k x (S p r v) = S p r (contact p g k x v) := by
  unfold contact gate
  rw [ff_outlet_rank_scale,round_scale]

private theorem diff (p : N) (v w : H p) : D p v w = A p v (S p (-𝟙) w) := by
  apply omegaHaarCompletion_pair_ext
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

/-- Linear span of protected age-positive records, optionally allowing Ready.
The index q is a proof parameter and never enters detector dynamics. -/
inductive Span (p : N) (g : FFLateralSite) (q : Prop) : H p → Prop where
  | ready : q → Span p g q (Ready p g)
  | old (n : TreeN) : Span p g q (Record p g (s n))
  | add {v w : H p} : Span p g q v → Span p g q w → Span p g q (A p v w)
  | scale (r : F) {v : H p} : Span p g q v → Span p g q (S p r v)

abbrev Stored (p : N) (g : FFLateralSite) := Span p g False

theorem contact_span (p : N) (g : FFLateralSite) (k x : F) {v : H p} {q t : Prop}
    (hv : Span p g q v) (u : q → t ∨ 𝟙 ≤ k*x) :
    Span p g t (contact p g k x v) := by
  induction hv with
  | ready h =>
    rcases u h with a|b
    · unfold contact gate ffOutletRankReflection normal
      rw [diff,round_add,ff_drp_phase_release_round_ready,round_scale,round_scale,
          diff,round_add,round_scale,ff_drp_phase_release_round_ready,
          round_scale,round_scale,ff_drp_phase_release_round_armed]
      exact .add (.ready a) (.scale _ (.scale _ (.add (.scale _ (.ready a))
        (.scale _ (.scale _ (.old o))))))
    · rw [contact_fire p g k x b]
      exact .old o
  | old n =>
    rw [contact_old]
    exact .old (s n)
  | add _ _ h₁ h₂ =>
    rw [contact_add]
    exact .add h₁ h₂
  | scale r _ h =>
    rw [contact_scale]
    exact .scale r h

theorem stored_orthogonal (p : N) (g : FFLateralSite) {v : H p} (h : Stored p g v) :
    B p (Ready p g) v = 𝟘 := by
  induction h with
  | ready f => exact False.elim f
  | old n => exact ready_record p g (s n)
  | add _ _ h₁ h₂ => rw [omegaHaarCompletion_pair_add_right,h₁,h₂,add_zero]
  | scale _ _ hv => rw [omegaHaarCompletion_pair_scale_right,hv,mul_zero]

private def i2 : Child (r248Arity i4) := ⟨s (s o),by decide +kernel⟩
private def iF : Child (r248Arity i4) := ⟨i4,by decide +kernel⟩

private theorem component_pair (p : N) (g : FFLateralSite) (c d : Child (r248Arity i4))
    (h : c.idx ≠ d.idx) (j k : TreeN) :
    B p (ffDRPReleaseMode p g c j) (ffDRPReleaseMode p g d k) = 𝟘 := by
  have hf : P p (ffBufferRead g.node i4 c) (ffDRPReleaseMode p g c j) =
      ffDRPReleaseMode p g c j := ff_buffer_read_same p g.node i4 c j
  have hz : P p (ffBufferRead g.node i4 c) (ffDRPReleaseMode p g d k) =
      omegaHaarCompletion_zero p := ff_buffer_read_cross p g.node i4 c d h k
  rw [← hf,omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]

private theorem component_match (p : N) (g : FFLateralSite) (j k : TreeN) :
    B p (ffDRPReleaseMode p g iF j) (ffDRPReleaseMode p g iF k) =
      B p (ffDRPReleaseMode p g i2 j) (ffDRPReleaseMode p g i2 k) := by
  by_cases h : j = k
  · subst k
    exact ((ff_buffer_arm_gram p g.node i4 iF).1 j).trans
      ((ff_buffer_arm_gram p g.node i4 i2).1 j).symm
  · exact ((ff_buffer_arm_gram p g.node i4 iF).2 j k h).trans
      ((ff_buffer_arm_gram p g.node i4 i2).2 j k h).symm

def lampPair (p : N) (g : FFLateralSite) (v w : H p) : F :=
  B p (P p (lampCut g) v) (P p (lampCut g) w)

theorem record_pair (p : N) (g : FFLateralSite) (j k : TreeN) :
    B p (Record p g j) (Record p g k) =
      lampPair p g (Record p g j) (Record p g k) +
      lampPair p g (Record p g j) (Record p g k) := by
  have e (n : TreeN) : Record p g n =
      A p (ffDRPReleaseMode p g i2 n) (ffDRPReleaseMode p g iF n) := rfl
  have t (n : TreeN) : P p (lampCut g) (Record p g n) = ffDRPReleaseMode p g i2 n :=
    (ff_drp_phase_release_record_cut p g n).2
  rw [lampPair,t,t,e,e,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    component_pair p g i2 iF (by decide +kernel),component_pair p g iF i2 (by decide +kernel),
    component_match,zero_add,add_zero]

theorem record_cross (p : N) (g : FFLateralSite) (j k : TreeN) (h : j ≠ k) :
    B p (Record p g j) (Record p g k) = 𝟘 := by
  have t (n : TreeN) : P p (lampCut g) (Record p g n) = ffDRPReleaseMode p g i2 n :=
    (ff_drp_phase_release_record_cut p g n).2
  have f : B p (ffDRPReleaseMode p g i2 j) (ffDRPReleaseMode p g i2 k) = 𝟘 :=
    (ff_buffer_arm_gram p g.node i4 i2).2 j k h
  rw [record_pair,lampPair,t,t,f,zero_add]

theorem stored_pair (p : N) (g : FFLateralSite) {v w : H p} (h : Stored p g v)
    (u : Stored p g w) : B p v w = lampPair p g v w + lampPair p g v w := by
  unfold lampPair
  induction h with
  | ready f => exact False.elim f
  | old n =>
    induction u with
    | ready f => exact False.elim f
    | old m => exact record_pair p g (s n) (s m)
    | add _ _ h₁ h₂ =>
      rw [omegaHaarCompletion_pair_add_right,h₁,h₂,
        omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_right,
        add_add_add_comm]
    | scale _ _ hw =>
      rw [omegaHaarCompletion_pair_scale_right,hw,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_pair_scale_right,left_distrib]
  | add _ _ h₁ h₂ =>
    rw [omegaHaarCompletion_pair_add_left,h₁,h₂,
      omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_left,
      add_add_add_comm]
  | scale _ _ hv =>
    rw [omegaHaarCompletion_pair_scale_left,hv,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_pair_scale_left,left_distrib]

theorem stored_lamp (p : N) (g : FFLateralSite) {v : H p} (h : Stored p g v)
    (he : E p v = 𝟙+𝟙) : lamp p g v = 𝟙 := by
  have t := stored_pair p g h h
  rw [omegaHaarCompletion_pair_self,he,lampPair,omegaHaarCompletion_pair_self] at t
  have u := congrArg (fun z : F => z*c109Half) t
  rw [right_distrib,one_mul,c109_half_double,right_distrib,← left_distrib,
      c109_half_double,mul_one] at u
  exact u.symm

/-- No fresh age-one excitation on any subsequent contact. -/
theorem stored_no_repeat (p : N) (g : FFLateralSite) (k x : F) {v : H p}
    (h : Stored p g v) : B p (Record p g (s o)) (contact p g k x v) = 𝟘 := by
  induction h with
  | ready f => exact False.elim f
  | old n =>
    rw [contact_old]
    exact record_cross _ _ _ _ (fun e => TreeN.succ_ne_zero n (TreeN.succ_injective e.symm))
  | add _ _ h₁ h₂ => rw [contact_add,omegaHaarCompletion_pair_add_right,h₁,h₂,add_zero]
  | scale _ _ hv => rw [contact_scale,omegaHaarCompletion_pair_scale_right,hv,mul_zero]

end CNNA.PaperEWindow
