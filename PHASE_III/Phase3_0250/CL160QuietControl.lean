import Phase3_0250.CL160NativeSourceRecordBirth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PersistentRecordFeedback CNNA.RetentionFeedback
namespace CNNA.SourceRecordBirth

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "gg" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p gg
local notation "I" => ffLateralIn p g
local notation "J" => ffLateralIn p gg
local notation "U" => cl104U p g c.k
local notation "q" => cl104Beta b
local notation "aa" => cl104A b
local notation "H" => ewBridgeOutletStep p g c.k b
local notation "T" => CNNA.ClosedReturn.round p c b
local notation "BK" => CNNA.ClosedReturn.bank p c
local notation "RC" => CNNA.ClosedReturn.record p c
local notation "SL" => CNNA.ClosedReturn.slot p c
local notation "FR" => CNNA.ClosedReturn.fresh p c
local notation "DR" => CNNA.ClosedReturn.drive p c b
local notation "C" => ffBufferRead c.g.first.node c.g.first.arity c.g.first.out
local notation "D" => ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut

def silentSource (x y : F) : V p :=
    A p (source p c x y 𝟘) (I (s (s o)))

theorem silent_empty (x y : F) :
    P p C (silentSource p c x y) = Z p ∧ P p D (silentSource p c x y) = Z p := by
    have hl : P p C (I (s (s o))) = Z p :=
        ff_buffer_read_cross p c.g.first.node c.g.first.arity c.g.first.out c.g.first.inlet c.g.first.separate _
    have hr : P p D (I (s (s o))) = Z p :=
        ff_buffer_read_cross p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.inlet c.g.inOut.symm _
    obtain ⟨le,re⟩ := source_empty p c x y 𝟘
    rw [silentSource,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        le,re,hl,hr,omegaHaarCompletion_add_zero]
    exact ⟨rfl,rfl⟩

theorem silent_energy (x y : F) :
    B p (silentSource p c x y) (silentSource p c x y) =
        B p (source p c x y 𝟙) (source p c x y 𝟙) := by
    have h : B p (I (s (s o))) (source p c x y 𝟘) = 𝟘 := by
        rw [source,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,cl104_gWU p g c.k c.ki,
            cl104_gWWne p g (s (s o)) o (TreeN.succ_ne_zero _),mul_zero,mul_zero,
            zero_mul,zero_add,zero_add]
    rw [silentSource,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p _ (I (s (s o))),
        h,cl104_gWW,source_energy,source_energy,zero_mul,add_zero,add_zero,zero_add,
        one_mul,add_assoc]

theorem silent_capture (x y : F) :
    H (H (H (silentSource p c x y))) = A p (capture p c b x y 𝟘) (X o) := by
    rw [silentSource,cl104_step_add,cl104_step_ws p g c.k c.ki,
        cl104_step_add,cl104_step_ws p g c.k c.ki,cl104_step_add,cl104_step_w0 p g c.k c.ki]
    rfl

theorem quiet_fixed : T (X o) = X o := by
    apply unit_on_axis p _ _ (cl104_gVV p g o)
    · rw [CNNA.ClosedReturn.round_pair,cl104_gVV]
    · rw [CNNA.ClosedReturn.round,(ff_lateral_limit_arrows p g o).2.2.2.1,run,
          cl104_step_w0 p g c.k c.ki]
      exact (cross_read p gg c.k c.lo b (X o) c.g.first.out c.g.outOut c.g.outIn c.ko o).trans
          (cl104_gVV p g o)

theorem quiet_bank (z : V p) : BK (A p z (X o)) = BK z := by
    rw [CNNA.ClosedReturn.bank,omegaHaarCompletion_pair_add_right,cl104_gUV p g c.k c.ko,add_zero]
    rfl

theorem quiet_record (z : V p) : RC (A p z (X o)) = RC z := by
    rw [CNNA.ClosedReturn.record,omegaHaarCompletion_pair_add_right,
        cl104_gVVne p g _ _ (TreeN.succ_ne_zero o),add_zero]
    rfl

theorem quiet_active (z : V p) :
    CNNA.ClosedReturn.activeEnergy p c (A p z (X o)) = CNNA.ClosedReturn.activeEnergy p c z := by
    rw [CNNA.ClosedReturn.activeEnergy,quiet_bank,quiet_record]
    rfl

theorem quiet_tail (z : V p) (j : TreeN) :
    tailRead p c j (A p z (X o)) = tailRead p c j z := by
    rw [tailRead,omegaHaarCompletion_pair_add_right,
        cl104_gVVne p g _ _ (TreeN.succ_ne_zero (s j)),add_zero]
    rfl

theorem quiet_label (z : V p) :
    phaseLabel p c (A p z (X o)) = phaseLabel p c z := by
    rw [phaseLabel,quiet_tail,quiet_tail]
    rfl

theorem quiet_right (j : TreeN) : B p (Y j) (X o) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
        (fun e => c.g.outOut (congrArg Child.idx e.symm)) j o

theorem quiet_fresh (z : V p) : FR (A p z (X o)) = FR z := by
    rw [CNNA.ClosedReturn.fresh,omegaHaarCompletion_pair_add_right,quiet_right,add_zero]
    rfl

theorem quiet_clean (z : V p) (hz : CNNA.ClosedReturn.clean p c z) :
    CNNA.ClosedReturn.clean p c (A p z (X o)) := by
    constructor
    · have h : B p (Y o) z = 𝟘 := hz.1
      rw [CNNA.ClosedReturn.slot,omegaHaarCompletion_pair_add_right,quiet_right,h,zero_add]
    · intro j
      have h : B p (J j) (X o) = 𝟘 :=
          ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondIn c.g.first.out
              (fun e => c.g.outIn (congrArg Child.idx e.symm)) j o
      rw [omegaHaarCompletion_pair_add_right,h,add_zero]
      exact hz.2 j

end CNNA.SourceRecordBirth
