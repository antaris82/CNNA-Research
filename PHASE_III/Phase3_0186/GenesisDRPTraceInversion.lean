import Phase3_0186.GenesisDRPNightSupport
import Phase3_0186.GenesisDRPReserveTrace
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
local notation "c" => ffRecordSelfAmplitude
local notation "d" => ffDRPPortTransfer
local notation "w" => omegaRealTwo
local notation "pw" => ffDRPLoadPower

theorem ff_drp_reserve_reverse_emit (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    ffDRPEmit g f (-ffDRPEmit g f a t) (ffDRPNext g f a t) = -a := by
    have hc := ff_drp_phase_prep_coeff_sum p g f hf
    let x := c g f
    let y := d g f
    have ht : (t*y)*x = (t*x)*y := by
        simp only [mul_assoc,mul_comm,mul_left_comm]
    have ha : (a*(-w))*y = -((a*w)*y) := by
        rw [mul_neg,neg_mul]
    change -(a*x+t*y)*x + (a*(-w)+t*x)*y = -a
    rw [neg_add,right_distrib,neg_mul,neg_mul,right_distrib,ha,ht]
    calc
        _ = (-((a*x)*x) + -((a*w)*y)) + (-((t*x)*y)+(t*x)*y) := by
            simp only [add_assoc,add_comm,add_left_comm]
        _ = -((a*x)*x) + -((a*w)*y) := by rw [neg_add_cancel,add_zero]
        _ = -(a*(x*x+w*y)) := by
            rw [left_distrib,neg_add,mul_assoc,mul_assoc]
        _ = _ := by rw [hc,mul_one]

def ffDRPTraceInverse (g : FFLateralSite) (f : TreeN) (terminal : R) : List R → R × List R
    | [] => (terminal,[])
    | b :: bs =>
        let y := ffDRPTraceInverse g f terminal bs
        (ffDRPNext g f (-b) y.1, (-ffDRPEmit g f (-b) y.1) :: y.2)

theorem ff_drp_trace_inverse_length (g : FFLateralSite) (f : TreeN) (u : R) (bs : List R) :
    (LocalStar.countL (ffDRPTraceInverse g f u bs).2) = (LocalStar.countL bs) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
        rw [ffDRPTraceInverse,ff_drp_count_cons,ih,ff_drp_count_cons]

theorem ff_drp_trace_inverse_right (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    ffDRPFoldMemory g f x.2 x.1 = u ∧ ffDRPEmissionHistory g f x.1 x.2 = bs := by
    induction bs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs ih =>
        dsimp only at ih ⊢
        rw [ffDRPTraceInverse]
        dsimp only
        let t := (ffDRPTraceInverse g f u bs).1
        rw [ffDRPFoldMemory,ffDRPEmissionHistory,
            ff_drp_reserve_reverse_step p g f hf (-b) t,
            ff_drp_reserve_reverse_emit p g f hf (-b) t,neg_neg,ih.1,ih.2]
        exact ⟨rfl,rfl⟩

theorem ff_drp_trace_inverse_left (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (xs : List R) :
    ffDRPTraceInverse g f (ffDRPFoldMemory g f xs t) (ffDRPEmissionHistory g f t xs) = (t,xs) := by
    induction xs generalizing t with
    | nil => rfl
    | cons a xs ih =>
        rw [ffDRPFoldMemory,ffDRPEmissionHistory,ffDRPTraceInverse,ih]
        dsimp only
        rw [ff_drp_reserve_reverse_step p g f hf a t,ff_drp_reserve_reverse_emit p g f hf a t,neg_neg]

theorem ff_drp_trace_bank_reverse (g : FFLateralSite) (f : TreeN) (t : R) (xs ps : List R) :
    ffDRPFoldBank g f xs t ps = (ffDRPEmissionHistory g f t xs).reverse ++ ps := by
    induction xs generalizing t ps with
    | nil => rfl
    | cons a xs ih =>
        rw [ffDRPFoldBank,ffDRPEmissionHistory,ih,List.reverse_cons,List.append_assoc]
        rfl

theorem ff_drp_trace_inverse_on_response (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    ffDRPRun p g f (LocalStar.countL bs) (ffDRPFoldState p g f x.1 [] x.2) =
        ffDRPState p g f 𝟘 u [] bs.reverse := by
    dsimp only
    let x := ffDRPTraceInverse g f u bs
    obtain ⟨ht,hh⟩ := ff_drp_trace_inverse_right p g f hf u bs
    change ffDRPRun p g f (LocalStar.countL bs) (ffDRPFoldState p g f x.1 [] x.2) = _
    rw [← ff_drp_trace_inverse_length g f u bs,ff_drp_memory_terminal p g f hf]
    change ffDRPState p g f 𝟘 (ffDRPFoldMemory g f x.2 x.1) []
        (ffDRPFoldBank g f x.2 x.1 []) = _
    rw [ff_drp_trace_bank_reverse,ht,hh,List.append_nil]

theorem ff_drp_trace_inverse_visible (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL bs) (ffDRPFoldState p g f x.1 [] x.2)) =
        ffDRPBank p g o bs.reverse := by
    dsimp only
    rw [ff_drp_trace_inverse_on_response p g f hf u bs,ff_drp_reserve_terminal_output p g f hf]

theorem ff_drp_trace_inverse_affine (g : FFLateralSite) (f : TreeN) (u : R) (bs : List R) :
    (ffDRPTraceInverse g f u bs).1 =
        (ffDRPTraceInverse g f 𝟘 bs).1+u*pw (c g f) (LocalStar.countL bs) := by
    induction bs with
    | nil => rw [ffDRPTraceInverse,ffDRPTraceInverse,ff_drp_count_nil,show ffDRPLoadPower (c g f) TreeN.zero = 𝟙 from rfl,mul_one,zero_add]
    | cons b bs ih =>
        rw [ffDRPTraceInverse,ffDRPTraceInverse]
        dsimp only
        rw [ih,ffDRPNext,ffDRPNext,right_distrib,← add_assoc,mul_assoc,ff_drp_count_cons,show ffDRPLoadPower (c g f) (TreeN.succ (LocalStar.countL bs)) = ffDRPLoadPower (c g f) (LocalStar.countL bs) * c g f from rfl]

def ffDRPTraceInputCost (g : FFLateralSite) (f : TreeN) (t : R) (xs : List R) : R :=
    ffDRPTrainInputEnergy xs+t*t*ffDRPLoadWeight g f

theorem ff_drp_trace_inverse_cost (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    ffDRPTraceInputCost g f x.1 x.2 = E p (ffDRPBank p g o bs.reverse)+u*u*ffDRPLoadWeight g f := by
    dsimp only
    let x := ffDRPTraceInverse g f u bs
    obtain ⟨ht,hh⟩ := ff_drp_trace_inverse_right p g f hf u bs
    have he := ff_drp_reserve_trace_balance p g f hf x.2 x.1 []
    dsimp only at he
    rw [ff_drp_trace_bank_reverse,ht,hh,List.append_nil,ffDRPTrainInputEnergy,add_zero] at he
    rw [ff_drp_load_bank_energy]
    exact he.symm

theorem ff_drp_trace_inverse_zero_terminal_min (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f 𝟘 bs
    let y := ffDRPTraceInverse g f u bs
    ffDRPTraceInputCost g f x.1 x.2 ≤ ffDRPTraceInputCost g f y.1 y.2 := by
    dsimp only
    rw [ff_drp_trace_inverse_cost p g f hf,ff_drp_trace_inverse_cost p g f hf,zero_mul,zero_mul,add_zero]
    have hq : 𝟘 ≤ ffDRPLoadWeight g f := by
        rw [show ffDRPLoadWeight g f = E p (ffRecordTransverse p g f) from
            (ff_record_foreign_transverse_energy p g f hf).symm]
        exact omegaHaarCompletion_energy_nonneg p _
    have hu := TreeR.mul_le_mul_of_nonneg_left hq (omegaReal_square_nonneg u)
    rw [mul_zero,mul_comm (ffDRPLoadWeight g f)] at hu
    have hh := TreeR.add_le_add_right (E p (ffDRPBank p g o bs.reverse)) hu
    rw [zero_add,add_comm (u*u*ffDRPLoadWeight g f)] at hh
    exact hh

theorem ff_drp_trace_inverse_same_cost_opposite_terminal (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    let y := ffDRPTraceInverse g f (-u) bs
    ffDRPTraceInputCost g f x.1 x.2 = ffDRPTraceInputCost g f y.1 y.2 ∧
        x.1 + -y.1 = omegaRealTwo*(u*pw (c g f) (LocalStar.countL bs)) := by
    dsimp only
    constructor
    · rw [ff_drp_trace_inverse_cost p g f hf,ff_drp_trace_inverse_cost p g f hf,neg_mul_neg]
    · rw [ff_drp_trace_inverse_affine g f u bs,ff_drp_trace_inverse_affine g f (-u) bs,add_sub_add_left,neg_mul,neg_neg]
      unfold omegaRealTwo
      rw [right_distrib,one_mul]

theorem ff_drp_trace_run_energy (p : N) (g : FFLateralSite) (f : TreeN) (n : TreeN) (v : H p) :
    E p (ffDRPRun p g f n v) = E p v := by
    induction n generalizing v with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPRun,ih]
        exact ff_record_mixed_global_energy p g f v TreeN.one

theorem ff_drp_trace_terminal_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    E p (ffDRPState p g f 𝟘 u [] bs) = E p (ffDRPBank p g o bs)+u*u*ffDRPLoadWeight g f := by
    let x := S p u (ffRecordTransverse p g f)
    let y := ffDRPBank p g o bs
    let v := ffDRPState p g f 𝟘 u [] bs
    have hv : v = omegaHaarCompletion_add p x y := by
        unfold v ffDRPState x y
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
            show ffDRPTrain p g o [] = omegaHaarCompletion_zero p from rfl,omegaHaarCompletion_zero_add]
    have hr : omegaHaarCompletion_residual p (ffDRPFuelVisible g) v = x := by
        unfold omegaHaarCompletion_residual
        change omegaHaarCompletion_difference p v (P p (ffDRPFuelVisible g) v) = x
        rw [show P p (ffDRPFuelVisible g) v = y from ff_drp_reserve_terminal_output p g f hf u bs,hv]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_assoc,add_neg_cancel,add_zero]
    change E p v = E p y+u*u*ffDRPLoadWeight g f
    rw [omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g) v,
        show P p (ffDRPFuelVisible g) v = y from ff_drp_reserve_terminal_output p g f hf u bs,
        hr,omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf]
    rfl

theorem ff_drp_trace_inverse_initial_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    E p (ffDRPFoldState p g f x.1 [] x.2) = E p (ffDRPBank p g o bs.reverse)+u*u*ffDRPLoadWeight g f := by
    dsimp only
    rw [← ff_drp_trace_run_energy p g f (LocalStar.countL bs),ff_drp_trace_inverse_on_response p g f hf,
        ff_drp_trace_terminal_energy p g f hf]

theorem ff_drp_trace_visible_min_global (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (bs : List R) (y : H p)
    (hy : P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL bs) y) = ffDRPBank p g o bs.reverse) :
    let x := ffDRPTraceInverse g f 𝟘 bs
    E p (ffDRPFoldState p g f x.1 [] x.2) ≤ E p y := by
    dsimp only
    rw [ff_drp_trace_inverse_initial_energy p g f hf,zero_mul,zero_mul,add_zero]
    let z := ffDRPRun p g f (LocalStar.countL bs) y
    have hh := omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g) z
    change E p z = E p (P p (ffDRPFuelVisible g) z)+
        E p (omegaHaarCompletion_residual p (ffDRPFuelVisible g) z) at hh
    rw [hy] at hh
    rw [← ff_drp_trace_run_energy p g f (LocalStar.countL bs) y,hh]
    have hn := TreeR.add_le_add_right (E p (ffDRPBank p g o bs.reverse))
        (omegaHaarCompletion_energy_nonneg p (omegaHaarCompletion_residual p (ffDRPFuelVisible g) z))
    rw [zero_add,add_comm (E p (omegaHaarCompletion_residual p (ffDRPFuelVisible g) z))] at hn
    exact hn

theorem ff_drp_trace_reconstruction_error (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    let z := ffDRPTraceInverse g f 𝟘 bs
    let v := pw (c g f) (LocalStar.countL bs)
    E p (S p (x.1 + -z.1) (ffRecordTransverse p g f)) =
        (v*v)*(E p (ffDRPFoldState p g f x.1 [] x.2) + -E p (ffDRPBank p g o bs.reverse)) := by
    dsimp only
    rw [ff_drp_trace_inverse_initial_energy p g f hf]
    let m := (ffDRPTraceInverse g f 𝟘 bs).1
    let v := pw (c g f) (LocalStar.countL bs)
    let e := E p (ffDRPBank p g o bs.reverse)
    change E p (S p ((ffDRPTraceInverse g f u bs).1 + -m) (ffRecordTransverse p g f)) =
        (v*v)*((e+u*u*ffDRPLoadWeight g f)+ -e)
    rw [ff_drp_trace_inverse_affine g f u bs]
    change E p (S p ((m+u*v)+ -m) (ffRecordTransverse p g f)) = _
    rw [add_comm m (u*v),add_assoc,add_neg_cancel,add_zero,
        add_comm e (u*u*ffDRPLoadWeight g f),add_assoc,add_neg_cancel,add_zero,
        omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf]
    change (u*v)*(u*v)*ffDRPLoadWeight g f = (v*v)*(u*u*ffDRPLoadWeight g f)
    simp only [mul_assoc,mul_comm,mul_left_comm]

private theorem trace_zero_bank (p : N) (g : FFLateralSite) (j : TreeN) (n : TreeN) :
    ffDRPBank p g j (ffDRPRepeat (𝟘 : R) n) = omegaHaarCompletion_zero p := by
    induction n generalizing j with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPRepeat,ffDRPBank,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,ih]

private theorem trace_zero_head (g : FFLateralSite) (f : TreeN) (n : TreeN) :
    (ffDRPTraceInverse g f 𝟘 (ffDRPRepeat (𝟘 : R) n)).1 = 𝟘 := by
    induction n with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPRepeat,ffDRPTraceInverse]
        dsimp only
        rw [ih,neg_zero,ffDRPNext,zero_mul,zero_mul,zero_add]

theorem ff_drp_trace_dark_exact_capacity (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) (u : R) :
    let x := ffDRPTraceInverse g f u (ffDRPRepeat (𝟘 : R) n)
    let v := pw (c g f) n
    E p (S p x.1 (ffRecordTransverse p g f)) =
        (v*v)*E p (ffDRPFoldState p g f x.1 [] x.2) := by
    dsimp only
    have hh := ff_drp_trace_reconstruction_error p g f hf u (ffDRPRepeat 𝟘 n)
    dsimp only at hh
    have hz : E p (omegaHaarCompletion_zero p) = 𝟘 := by
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    rw [trace_zero_head g f,neg_zero,add_zero,ff_drp_repeat_count,ff_drp_night_repeat_reverse,
        trace_zero_bank,hz,neg_zero,add_zero] at hh
    exact hh

def ffDRPTraceCarry (p : N) (g : FFLateralSite) (f : TreeN) (a t : R) (bs : List R) : List R → H p
    | [] => ffDRPState p g f a t [] bs
    | b :: ys => ffDRPState p g f b t (ys++[a]) bs

theorem ff_drp_trace_carry_terminal (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (a t : R) (bs : List R) :
    ffDRPRun p g f (LocalStar.countL xs) (ffDRPTraceCarry p g f a t bs xs) =
        ffDRPState p g f a (ffDRPFoldMemory g f xs t) [] (ffDRPFoldBank g f xs t bs) := by
    induction xs generalizing t bs with
    | nil => rfl
    | cons b xs ih =>
        rw [ff_drp_count_cons,show ∀ y, ffDRPRun p g f (TreeN.succ (LocalStar.countL xs)) y = ffDRPRun p g f (LocalStar.countL xs) (ffRecordMixedStep p g f y) from fun _ => rfl,ffDRPTraceCarry,ffDRPFoldMemory,ffDRPFoldBank,← ih]
        cases xs with
        | nil =>
            rw [show ([] : List R)++[a] = [a] from rfl,ff_drp_autonomous_round p g f hf]
            rfl
        | cons m ys =>
            rw [List.cons_append,ff_drp_autonomous_round p g f hf]
            rfl

theorem ff_drp_trace_inverse_with_common_mouth (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    ffDRPRun p g f (LocalStar.countL bs) (ffDRPTraceCarry p g f a x.1 [] x.2) =
        ffDRPState p g f a u [] bs.reverse := by
    dsimp only
    let x := ffDRPTraceInverse g f u bs
    obtain ⟨ht,hh⟩ := ff_drp_trace_inverse_right p g f hf u bs
    change ffDRPRun p g f (LocalStar.countL bs) (ffDRPTraceCarry p g f a x.1 [] x.2) = _
    rw [← ff_drp_trace_inverse_length g f u bs,ff_drp_trace_carry_terminal p g f hf]
    change ffDRPState p g f a (ffDRPFoldMemory g f x.2 x.1) []
        (ffDRPFoldBank g f x.2 x.1 []) = _
    rw [ff_drp_trace_bank_reverse,ht,hh,List.append_nil]

theorem ff_drp_trace_common_mouth_total_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a u : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u bs
    let y := ffDRPTraceInverse g f (-u) bs
    E p (ffDRPTraceCarry p g f a x.1 [] x.2) = E p (ffDRPTraceCarry p g f a y.1 [] y.2) := by
    dsimp only
    rw [← ff_drp_trace_run_energy p g f (LocalStar.countL bs),ff_drp_trace_inverse_with_common_mouth p g f hf]
    have hy := ff_drp_trace_inverse_with_common_mouth p g f hf a (-u) bs
    dsimp only at hy
    rw [← ff_drp_trace_run_energy p g f (LocalStar.countL bs)
        (ffDRPTraceCarry p g f a (ffDRPTraceInverse g f (-u) bs).1 [] (ffDRPTraceInverse g f (-u) bs).2),hy]
    let m := S p a (ffLateralOut p g o)
    let r := ffDRPBank p g o bs.reverse
    let A := omegaHaarCompletion_add p
    have ht (t : R) : E p (ffDRPState p g f a t [] bs.reverse) =
        E p (A m r)+t*t*ffDRPLoadWeight g f := by
        let z := S p t (ffRecordTransverse p g f)
        have hstate : ffDRPState p g f a t [] bs.reverse = A (A m r) z := by
            unfold ffDRPState
            change omegaHaarCompletion_add p (A m z) (omegaHaarCompletion_add p (omegaHaarCompletion_zero p) r) =
                omegaHaarCompletion_add p (A m r) z
            dsimp only [A]
            rw [omegaHaarCompletion_zero_add,omegaHaarCompletion_add_assoc p m,
                omegaHaarCompletion_add_comm p z r,← omegaHaarCompletion_add_assoc p m]
        have hr : P p (ffDRPFuelVisible g) r = r := (ff_drp_bank_fixed p g o bs.reverse).1
        have hm : P p (ffDRPFuelVisible g) m = m := by
            unfold m
            rw [omegaHaarCompletion_reminimize_scale]
            exact congrArg (S p a) (ff_buffer_read_same p g.node g.arity g.out o)
        have hz : P p (ffDRPFuelVisible g) z = omegaHaarCompletion_zero p := by
            unfold z
            rw [omegaHaarCompletion_reminimize_scale,
                show P p (ffDRPFuelVisible g) (ffRecordTransverse p g f) = omegaHaarCompletion_zero p from
                  ff_record_foreign_transverse_dark p g f hf,omegaHaarCompletion_scale_zeroVector]
        have hP : P p (ffDRPFuelVisible g) (A (A m r) z) = A m r := by
            change P p (ffDRPFuelVisible g) (omegaHaarCompletion_add p (omegaHaarCompletion_add p m r) z) = _
            rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,hm,hr,hz,omegaHaarCompletion_add_zero]
        have hres : omegaHaarCompletion_residual p (ffDRPFuelVisible g) (A (A m r) z) = z := by
            unfold omegaHaarCompletion_residual
            rw [hP]
            apply omegaHaarCompletion_pair_ext p
            intro b
            change omegaHaarCompletion_pair p b
              (omegaHaarCompletion_difference p (omegaHaarCompletion_add p (A m r) z) (A m r)) = _
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
                add_comm (omegaHaarCompletion_pair p b (A m r)),add_assoc,add_neg_cancel,add_zero]
        rw [hstate,omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g),hP,hres,
            omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf]
        rfl
    rw [ht,ht,neg_mul_neg]

theorem ff_drp_trace_phase_contrast_after_history (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k : R) (bs : List R) :
    let a := -(k*d g f)
    let u := k*c g f
    let x := ffDRPTraceInverse g f u bs
    let y := ffDRPTraceInverse g f (-u) bs
    let v := ffDRPRun p g f (LocalStar.countL bs) (ffDRPTraceCarry p g f a x.1 [] x.2)
    let v' := ffDRPRun p g f (LocalStar.countL bs) (ffDRPTraceCarry p g f a y.1 [] y.2)
    let read := fun z => omegaHaarCompletion_pair p (ffLateralOut p g (TreeN.succ o))
        (ffRecordMixedStep p g f z)
    P p (ffDRPFuelVisible g) v = P p (ffDRPFuelVisible g) v' ∧
        read v = 𝟘 ∧ read v' = -((k*c g f)*d g f) + -((k*c g f)*d g f) := by
    dsimp only
    rw [ff_drp_trace_inverse_with_common_mouth p g f hf,
        ff_drp_trace_inverse_with_common_mouth p g f hf]
    constructor
    · exact ff_drp_same_local_initial p g f hf _ _ _ [] _
    · have h (t a : R) :
        omegaHaarCompletion_pair p (ffLateralOut p g (TreeN.succ o))
            (ffRecordMixedStep p g f (ffDRPState p g f a t [] bs.reverse)) = ffDRPEmit g f a t := by
          have he : ffDRPState p g f a t [] bs.reverse = ffDRPState p g f a t [𝟘] bs.reverse := by
            simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
          rw [he,ff_drp_fixed_readout p g f hf]
      rw [h,h]
      have hp : (k*d g f)*c g f = (k*c g f)*d g f := by
          simp only [mul_assoc,mul_comm,mul_left_comm]
      unfold ffDRPEmit
      change -(k*d g f)*c g f +(k*c g f)*d g f = 𝟘 ∧
          -(k*d g f)*c g f + (-(k*c g f))*d g f = _
      rw [neg_mul,neg_mul,hp,neg_add_cancel]
      exact ⟨rfl,rfl⟩

theorem ff_drp_trace_no_local_prediction_with_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (hd : d g f ≠ 𝟘) (hw : omegaRealTwo ≠ 𝟘)
    (bs : List R) (predict : H p → R → R) :
    ¬ ∀ z : H p,
      let v := ffDRPRun p g f (LocalStar.countL bs) z
      predict (P p (ffDRPFuelVisible g) v) (E p z) =
        omegaHaarCompletion_pair p (ffLateralOut p g (TreeN.succ o)) (ffRecordMixedStep p g f v) := by
    intro hp
    let a := -(𝟙*d g f)
    let u := 𝟙*c g f
    let x := ffDRPTraceInverse g f u bs
    let y := ffDRPTraceInverse g f (-u) bs
    let s := ffDRPTraceCarry p g f a x.1 [] x.2
    let t := ffDRPTraceCarry p g f a y.1 [] y.2
    obtain ⟨hl,hs,ht⟩ := ff_drp_trace_phase_contrast_after_history p g f hf 𝟙 bs
    dsimp only at hl hs ht
    have he : E p s = E p t := ff_drp_trace_common_mouth_total_energy p g f hf a u bs
    have h₀ := hp s
    have h₁ := hp t
    dsimp only at h₀ h₁
    change P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL bs) s) =
      P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL bs) t) at hl
    rw [hl,he] at h₀
    rw [h₁] at h₀
    change omegaHaarCompletion_pair p (ffLateralOut p g (TreeN.succ o))
        (ffRecordMixedStep p g f (ffDRPRun p g f (LocalStar.countL bs) s)) = 𝟘 at hs
    change omegaHaarCompletion_pair p (ffLateralOut p g (TreeN.succ o))
        (ffRecordMixedStep p g f (ffDRPRun p g f (LocalStar.countL bs) t)) = -(u*d g f)+ -(u*d g f) at ht
    rw [hs,ht] at h₀
    have hn : w*(u*d g f) ≠ 𝟘 := by
        apply TreeR.mul_ne_zero' hw
        apply TreeR.mul_ne_zero' _ hd
        unfold u
        rw [one_mul]
        exact hc
    apply hn
    unfold omegaRealTwo
    rw [right_distrib,one_mul]
    have hneg := congrArg (fun r : R => -r) h₀
    rwa [← neg_add,neg_neg,neg_zero] at hneg

set_option maxRecDepth 8192 in
theorem ff_drp_trace_binary_ternary_no_local_prediction (p : N) (g : FFLateralSite) (h : g.arity = o)
    (bs : List R) (predict : H p → R → R) :
    ¬ ∀ z : H p,
      let v := ffDRPRun p g TreeN.one (LocalStar.countL bs) z
      predict (P p (ffDRPFuelVisible g) v) (E p z) =
        omegaHaarCompletion_pair p (ffLateralOut p g (TreeN.succ o))
          (ffRecordMixedStep p g TreeN.one v) := by
    have hf : TreeN.PathLE g.arity TreeN.one := h ▸ TreeN.zero_le TreeN.one
    obtain ⟨hc,hd⟩ := ff_drp_binary_ternary_coeffs g h
    change d g TreeN.one = ofQ ffDRPDQ at hd
    apply ff_drp_trace_no_local_prediction_with_energy p g TreeN.one hf _ _ _ bs predict
    · rw [hc]
      intro he
      have hh : ffDRPCQ ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
      exact hh (TreeR.ofQ_injective he)
    · rw [hd]
      intro he
      have hh : ffDRPDQ ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
      exact hh (TreeR.ofQ_injective he)
    · change ofQ (𝟙 : QStar)+ofQ (𝟙 : QStar) ≠ 𝟘
      rw [← ofQ_add]
      intro he
      have hh : (𝟙+𝟙 : QStar) ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
      exact hh (TreeR.ofQ_injective he)

#print axioms LocalStar.Rootless.ff_drp_reserve_reverse_emit
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_length
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_right
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_left
#print axioms LocalStar.Rootless.ff_drp_trace_bank_reverse
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_on_response
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_visible
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_affine
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_cost
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_zero_terminal_min
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_same_cost_opposite_terminal
#print axioms LocalStar.Rootless.ff_drp_trace_run_energy
#print axioms LocalStar.Rootless.ff_drp_trace_terminal_energy
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_initial_energy
#print axioms LocalStar.Rootless.ff_drp_trace_reconstruction_error
#print axioms LocalStar.Rootless.ff_drp_trace_carry_terminal
#print axioms LocalStar.Rootless.ff_drp_trace_inverse_with_common_mouth
#print axioms LocalStar.Rootless.ff_drp_trace_phase_contrast_after_history
#print axioms LocalStar.Rootless.ff_drp_trace_common_mouth_total_energy
#print axioms LocalStar.Rootless.ff_drp_trace_visible_min_global
#print axioms LocalStar.Rootless.ff_drp_trace_dark_exact_capacity
#print axioms LocalStar.Rootless.ff_drp_trace_no_local_prediction_with_energy
#print axioms LocalStar.Rootless.ff_drp_trace_binary_ternary_no_local_prediction
end LocalStar.Rootless
