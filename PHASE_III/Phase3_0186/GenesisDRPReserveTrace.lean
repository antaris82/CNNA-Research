import Phase3_0186.GenesisDRPNightSupport
import Phase3_0185.GenesisDRPLoadOptimality
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "c" => ffRecordSelfAmplitude
local notation "d" => ffDRPPortTransfer
local notation "q" => ffDRPLoadWeight
local notation "pw" => ffDRPLoadPower

theorem ff_drp_reserve_reverse_step (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    ffDRPNext g f (-ffDRPEmit g f a t) (ffDRPNext g f a t) = t := by
    have hc := ff_drp_phase_prep_coeff_sum p g f hf
    let w := omegaRealTwo
    have ha : (a*(-w))*c g f = -(a*c g f*w) := by
        rw [mul_neg,neg_mul,mul_assoc a w,mul_comm w (c g f),← mul_assoc]
    change -(a*c g f+t*d g f)*(-w)+(a*(-w)+t*c g f)*c g f = _
    rw [neg_mul_neg,right_distrib,right_distrib,ha,← add_assoc,add_assoc (a*c g f*w),
        add_comm (t*d g f*w) (-(a*c g f*w)),← add_assoc (a*c g f*w),add_neg_cancel,zero_add,
        mul_assoc t (d g f),mul_assoc t (c g f),← left_distrib,mul_comm (d g f) w,add_comm]
    change t*(c g f*c g f+omegaRealTwo*d g f) = t
    rw [hc,mul_one]

def ffDRPNegatedBank (bs : List R) : List R := bs.map (fun x => -x)

theorem ff_drp_reserve_reverse_trace (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R) (bs : List R) :
    ffDRPFoldMemory g f (ffDRPNegatedBank (ffDRPFoldBank g f xs t bs))
        (ffDRPFoldMemory g f xs t) = ffDRPFoldMemory g f (ffDRPNegatedBank bs) t := by
    induction xs generalizing t bs with
    | nil => rfl
    | cons a xs ih =>
        rw [ffDRPFoldBank,ffDRPFoldMemory,ih]
        unfold ffDRPNegatedBank
        rw [List.map_cons,ffDRPFoldMemory,ff_drp_reserve_reverse_step p g f hf]

private theorem drp_reverse_bank_length (g : FFLateralSite) (f : TreeN) (xs : List R) (t : R) (bs : List R) :
    (LocalStar.countL (ffDRPFoldBank g f xs t bs)) = (LocalStar.countL xs) + (LocalStar.countL bs) := by
    induction xs generalizing t bs with
    | nil => rw [ffDRPFoldBank,ff_drp_count_nil,TreeN.zero_add]
    | cons a xs ih =>
        rw [ffDRPFoldBank,ih,ff_drp_count_cons,ff_drp_count_cons]
        exact (TreeN.add_succ _ _).trans (TreeN.succ_add _ _).symm

private theorem drp_neg_bank_energy (p : N) (g : FFLateralSite) (j : TreeN) (bs : List R) :
    E p (ffDRPTrain p g j (ffDRPNegatedBank bs)) = E p (ffDRPBank p g j bs) := by
    rw [ff_drp_train_input_energy_exact,ff_drp_load_bank_energy]
    unfold ffDRPNegatedBank
    induction bs with
    | nil => rfl
    | cons b bs ih =>
        rw [List.map_cons,ffDRPTrainInputEnergy,ffDRPTrainInputEnergy,neg_mul_neg,ih]

theorem ff_drp_reserve_reverse_bound (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R) :
    let b := ffDRPFoldMemory g f xs t
    let v := pw (c g f) (LocalStar.countL xs)
    let bs := ffDRPFoldBank g f xs t []
    E p (S p (t + -(b*v)) (ffRecordTransverse p g f)) ≤
        (𝟙 + -(v*v))*E p (ffDRPBank p g o bs) := by
    dsimp only
    let b := ffDRPFoldMemory g f xs t
    let v := pw (c g f) (LocalStar.countL xs)
    let bs := ffDRPFoldBank g f xs t []
    let ys := ffDRPNegatedBank bs
    have hl : (LocalStar.countL ys) = (LocalStar.countL xs) := by
        unfold ys ffDRPNegatedBank bs
        rw [p3ps_count_map,drp_reverse_bank_length,ff_drp_count_nil,TreeN.add_zero]
    have hr : ffDRPFoldMemory g f ys b = t := ff_drp_reserve_reverse_trace p g f hf xs t []
    have hm := ff_drp_memory_moment g f ys b
    rw [hr,hl] at hm
    have hk : ffDRPKernelMoment g f ys = t + -(b*v) := by
        change t = ffDRPKernelMoment g f ys + b*v at hm
        rw [hm,add_assoc,add_neg_cancel,add_zero]
    have h := ff_drp_load_optimal_bound p g f o hf ys
    rw [ff_drp_memory_moment g f ys,zero_mul,add_zero,hk,hl] at h
    change E p (S p (t + -(b*v)) (ffRecordTransverse p g f)) ≤
        (𝟙 + -(v*v))*E p (ffDRPTrain p g o (ffDRPNegatedBank bs)) at h
    rw [drp_neg_bank_energy] at h
    exact h

theorem ff_drp_reserve_terminal_output (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (bs : List R) :
    P p (ffDRPFuelVisible g) (ffDRPState p g f 𝟘 t [] bs) = ffDRPBank p g o bs := by
    have hb : P p (ffDRPFuelVisible g) (ffDRPBank p g o bs) = ffDRPBank p g o bs :=
        (ff_drp_bank_fixed p g o bs).1
    have hz : P p (ffDRPFuelVisible g) (ffRecordTransverse p g f) = Z p :=
        ff_record_foreign_transverse_dark p g f hf
    unfold ffDRPState
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
        show ffDRPTrain p g o [] = Z p from rfl,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hz,
        omegaHaarCompletion_scale_zeroVector,hb,omegaHaarCompletion_zero_add]

theorem ff_drp_reserve_observed_bound (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R) :
    let b := ffDRPFoldMemory g f xs t
    let v := pw (c g f) (LocalStar.countL xs)
    let y := ffDRPRun p g f (LocalStar.countL xs) (ffDRPFoldState p g f t [] xs)
    E p (S p (t + -(b*v)) (ffRecordTransverse p g f)) ≤
        (𝟙 + -(v*v))*E p (P p (ffDRPFuelVisible g) y) := by
    dsimp only
    rw [ff_drp_memory_terminal p g f hf,ff_drp_reserve_terminal_output p g f hf]
    exact ff_drp_reserve_reverse_bound p g f hf xs t

theorem ff_drp_reserve_empty_needs_record (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R)
    (he : ffDRPFoldMemory g f xs t = 𝟘) :
    let v := pw (c g f) (LocalStar.countL xs)
    let y := ffDRPRun p g f (LocalStar.countL xs) (ffDRPFoldState p g f t [] xs)
    E p (S p t (ffRecordTransverse p g f)) ≤
        (𝟙 + -(v*v))*E p (P p (ffDRPFuelVisible g) y) := by
    have h := ff_drp_reserve_observed_bound p g f hf xs t
    dsimp only at h
    rw [he,zero_mul,neg_zero,add_zero] at h
    exact h

#print axioms LocalStar.Rootless.ff_drp_reserve_reverse_step
#print axioms LocalStar.Rootless.ff_drp_reserve_reverse_trace
#print axioms LocalStar.Rootless.ff_drp_reserve_reverse_bound
#print axioms LocalStar.Rootless.ff_drp_reserve_terminal_output
#print axioms LocalStar.Rootless.ff_drp_reserve_observed_bound
#print axioms LocalStar.Rootless.ff_drp_reserve_empty_needs_record


def ffDRPDischargeSource (p : N) (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) : H p :=
    let u := pw (c g f) n
    let a := -(b*u)
    ffDRPState p g f (ffDRPLoadMouth g f a n) (b*(𝟙 + -(u*u)))
        (ffDRPLoadTrain g f a n) []

theorem ff_drp_reserve_discharge_exact (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    ffDRPRun p g f n (ffDRPDischargeSource p g f b n) =
        ffDRPState p g f 𝟘 𝟘 [] (ffDRPLoadBank g f n b []) := by
    let u := pw (c g f) n
    let a := -(b*u)
    have h := ff_drp_load_run p g f hf a n b []
    have ht : a*u+b = b*(𝟙 + -(u*u)) := by
        change (-(b*u))*u+b = _
        rw [neg_mul,mul_assoc,left_distrib,mul_one,mul_neg,add_comm]
    have hz : a+b*u = 𝟘 := neg_add_cancel _
    change ffDRPRun p g f n (ffDRPState p g f (ffDRPLoadMouth g f a n) (a*u+b)
        (ffDRPLoadTrain g f a n) []) = ffDRPState p g f 𝟘 (a+b*u) [] (ffDRPLoadBank g f n b []) at h
    rw [ht,hz] at h
    exact h

private theorem drp_rev_budget_factor (b u w z : R)
    (h : z+(b*u)*(b*u)*w = b*b*w) :
    z = b*b*w*(𝟙 + -(u*u)) := by
    calc
        z = (z+(b*u)*(b*u)*w)+ -((b*u)*(b*u)*w) := by
            rw [add_assoc,add_neg_cancel,add_zero]
        _ = _ := by
            rw [h,left_distrib,mul_one,mul_neg]
            have ha : (b*u)*(b*u)*w = b*b*w*(u*u) := by
                simp only [mul_comm,mul_left_comm]
            rw [ha]

theorem ff_drp_reserve_discharge_budget (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    let u := pw (c g f) n
    let w := 𝟙 + -(u*u)
    let out := E p (P p (ffDRPFuelVisible g) (ffDRPRun p g f n (ffDRPDischargeSource p g f b n)))
    let incident := ffDRPLoadSum g f (-(b*u)) n
    let reserve := E p (S p (b*w) (ffRecordTransverse p g f))
    out = b*b*q g f*w ∧ incident = (u*u)*out ∧ reserve = w*out := by
    dsimp only
    let u := pw (c g f) n
    let w := 𝟙 + -(u*u)
    rw [ff_drp_reserve_discharge_exact p g f hf,ff_drp_reserve_terminal_output p g f hf,
        ff_drp_load_bank_energy,omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf]
    have hb := ff_drp_load_bank_budget p g f hf n b []
    rw [ffDRPTrainInputEnergy,zero_add] at hb
    have ho := drp_rev_budget_factor b u (q g f) _ hb
    have hi := drp_rev_budget_factor (-(b*u)) u (q g f) _ (ff_drp_load_inlet_budget p g f hf (-(b*u)) n)
    rw [ho,hi,neg_mul_neg]
    refine ⟨rfl,?_,?_⟩
    · change (b*u)*(b*u)*q g f*w = (u*u)*(b*b*q g f*w)
      simp only [mul_assoc,mul_comm,mul_left_comm]
    · change (b*w)*(b*w)*q g f = w*(b*b*q g f*w)
      simp only [mul_assoc,mul_comm,mul_left_comm]

#print axioms LocalStar.Rootless.ff_drp_reserve_discharge_exact
#print axioms LocalStar.Rootless.ff_drp_reserve_discharge_budget


private theorem drp_rev_cell_energy (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    E p (ffDRPFuelCell p g f j a t) = a*a+t*t*q g f := by
    rw [omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g),
        ff_drp_fuel_visible_energy p g f j hf]
    change a*a+ffDRPFuelReserve p g (ffDRPFuelCell p g f j a t) = _
    rw [ff_drp_fuel_reserve_exact p g f j hf]
    rfl

theorem ff_drp_reserve_port_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    let b := ffDRPEmit g f a t
    let u := ffDRPNext g f a t
    b*b+u*u*q g f = a*a+t*t*q g f := by
    dsimp only
    have h := ff_record_mixed_global_energy p g f (ffDRPFuelCell p g f o a t) TreeN.one
    change E p (ffRecordMixedStep p g f (ffDRPFuelCell p g f o a t)) = _ at h
    rw [ff_drp_fuel_after_port p g f hf,drp_rev_cell_energy p g f _ hf,
        drp_rev_cell_energy p g f _ hf] at h
    exact h

theorem ff_drp_reserve_trace_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R) (bs : List R) :
    let u := ffDRPFoldMemory g f xs t
    ffDRPTrainInputEnergy (ffDRPFoldBank g f xs t bs)+u*u*q g f =
        ffDRPTrainInputEnergy xs+t*t*q g f+ffDRPTrainInputEnergy bs := by
    dsimp only
    induction xs generalizing t bs with
    | nil =>
        rw [ffDRPFoldBank,ffDRPFoldMemory,ffDRPTrainInputEnergy,zero_add,add_comm]
    | cons a xs ih =>
        rw [ffDRPFoldBank,ffDRPFoldMemory,ih,ffDRPTrainInputEnergy,ffDRPTrainInputEnergy]
        let b := ffDRPEmit g f a t
        let u := ffDRPNext g f a t
        let x := ffDRPTrainInputEnergy xs
        let y := ffDRPTrainInputEnergy bs
        change x+u*u*q g f+(b*b+y) = a*a+x+t*t*q g f+y
        calc
            _ = x+(b*b+u*u*q g f)+y := by
                simp only [add_assoc,add_comm,add_left_comm]
            _ = _ := by
                rw [show b*b+u*u*q g f = _ from ff_drp_reserve_port_balance p g f hf a t]
                simp only [add_assoc,add_comm,add_left_comm]

theorem ff_drp_reserve_discharge_min_incident (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R)
    (hz : ffDRPFoldMemory g f xs t = 𝟘) :
    let u := pw (c g f) (LocalStar.countL xs)
    let r := E p (S p t (ffRecordTransverse p g f))
    (u*u)*r ≤ (𝟙 + -(u*u))*E p (ffDRPTrain p g o xs) := by
    dsimp only
    let u := pw (c g f) (LocalStar.countL xs)
    let r := t*t*q g f
    let a := ffDRPTrainInputEnergy xs
    let y := ffDRPTrainInputEnergy (ffDRPFoldBank g f xs t [])
    have hb := ff_drp_reserve_trace_balance p g f hf xs t []
    dsimp only at hb
    rw [hz,zero_mul,zero_mul,add_zero,ffDRPTrainInputEnergy,add_zero] at hb
    have ha := ff_drp_reserve_reverse_bound p g f hf xs t
    dsimp only at ha
    rw [hz,zero_mul,neg_zero,add_zero,omegaHaarCompletion_energy_scale,
        ff_record_foreign_transverse_energy p g f hf,ff_drp_load_bank_energy] at ha
    change r ≤ (𝟙 + -(u*u))*y at ha
    rw [show y=a+r from hb,left_distrib] at ha
    have h := TreeR.add_le_add_right (-((𝟙 + -(u*u))*r)) ha
    rw [add_assoc,add_neg_cancel,add_zero] at h
    have hr : r + -((𝟙 + -(u*u))*r) = (u*u)*r := by
        rw [right_distrib,one_mul,neg_mul,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [hr] at h
    rw [omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf,
        ff_drp_train_input_energy_exact]
    exact h

#print axioms LocalStar.Rootless.ff_drp_reserve_port_balance
#print axioms LocalStar.Rootless.ff_drp_reserve_trace_balance
#print axioms LocalStar.Rootless.ff_drp_reserve_discharge_min_incident


private theorem drp_rev_pulse_pad (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    ffDRPMatchedPulses g f b n ++ [𝟘] =
        ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n := by
    induction n with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPMatchedPulses,List.cons_append,ih,ffDRPLoadTrain]; rfl

theorem ff_drp_reserve_discharge_native_pulses (p : N) (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    let u := pw (c g f) n
    ffDRPDischargeSource p g f b n =
        ffDRPFoldState p g f (b*(𝟙 + -(u*u))) [] (ffDRPMatchedPulses g f (-(b*u)) n) := by
    cases n with
    | nil => rfl
    | cons drpUnit n =>
        cases drpUnit
        unfold ffDRPDischargeSource
        dsimp only
        rw [ffDRPMatchedPulses,ffDRPFoldState,drp_rev_pulse_pad,ffDRPLoadTrain]; rfl

theorem ff_drp_reserve_discharge_pulse_energy (p : N) (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    E p (ffDRPTrain p g o (ffDRPMatchedPulses g f b n)) = ffDRPLoadSum g f b n := by
    rw [← ff_drp_arbitrary_train_pad_energy p g o (ffDRPMatchedPulses g f b n),
        drp_rev_pulse_pad,ff_drp_load_incident_energy]

#print axioms LocalStar.Rootless.ff_drp_reserve_discharge_native_pulses
#print axioms LocalStar.Rootless.ff_drp_reserve_discharge_pulse_energy

end LocalStar.Rootless
