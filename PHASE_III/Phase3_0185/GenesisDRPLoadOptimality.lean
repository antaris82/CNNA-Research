import Phase3_0185.GenesisDRPIntrinsicLists
import Phase3_0185.GenesisDRPMatchedLoading

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Y" => ffLateralIn
local notation "c" => ffRecordSelfAmplitude
local notation "q" => ffDRPLoadWeight
local notation "pw" => ffDRPLoadPower

def ffDRPLoadKernel (g : FFLateralSite) (f : TreeN) : TreeN → List R
    | [] => []
    | _ :: n => ((-omegaRealTwo)*pw (c g f) n) :: ffDRPLoadKernel g f n

def ffDRPFoldMemory (g : FFLateralSite) (f : TreeN) : List R → R → R
    | [], t => t
    | a :: xs, t => ffDRPFoldMemory g f xs (ffDRPNext g f a t)

def ffDRPKernelMoment (g : FFLateralSite) (f : TreeN) : List R → R
    | [] => 𝟘
    | a :: xs => a*((-omegaRealTwo)*pw (c g f) (LocalStar.countL xs)) + ffDRPKernelMoment g f xs

theorem ff_drp_memory_moment (g : FFLateralSite) (f : TreeN) (xs : List R) (t : R) :
    ffDRPFoldMemory g f xs t = ffDRPKernelMoment g f xs + t*pw (c g f) (LocalStar.countL xs) := by
    induction xs generalizing t with
    | nil => show t = 𝟘 + t*𝟙; rw [zero_add,mul_one]
    | cons a xs ih =>
        rw [ffDRPFoldMemory,ih,ffDRPKernelMoment,ff_drp_count_cons,show pw (c g f) (s (LocalStar.countL xs)) = pw (c g f) (LocalStar.countL xs) * c g f from rfl,ffDRPNext,right_distrib,
            mul_assoc a,mul_assoc t,mul_comm (c g f) (pw (c g f) (LocalStar.countL xs))]
        rw [← add_assoc,add_comm (ffDRPKernelMoment g f xs)]

private theorem drp_opt_train_preceding (p : N) (g : FFLateralSite) (i j : TreeN)
    (hij : TreeN.PathLT i j) (xs : List R) : B p (Y p g i) (ffDRPTrain p g j xs) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
        have hn : i ≠ j := fun he => TreeN.lt_irrefl _ (he ▸ hij)
        rw [ffDRPTrain,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            show B p (Y p g i) (Y p g j) = 𝟘 from (ff_buffer_arm_gram p g.node g.arity g.inlet).2 i j hn,
            ih (s j) (TreeN.lt_of_lt_of_le hij (TreeN.le_of_lt (TreeN.lt_succ_self j))),mul_zero,add_zero]

theorem ff_drp_input_moment_pair (p : N) (g : FFLateralSite) (f j : TreeN) (xs : List R) :
    B p (ffDRPTrain p g j xs) (ffDRPTrain p g j (ffDRPLoadKernel g f (LocalStar.countL xs))) =
        ffDRPKernelMoment g f xs := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
        let y := Y p g j
        let v := ffDRPTrain p g (s j) xs
        let k := (-omegaRealTwo)*pw (c g f) (LocalStar.countL xs)
        let w := ffDRPTrain p g (s j) (ffDRPLoadKernel g f (LocalStar.countL xs))
        have hw : B p y w = 𝟘 := drp_opt_train_preceding p g j (s j) (TreeN.lt_succ_self j) _
        have hv : B p v y = 𝟘 := by
            rw [omegaHaarCompletion_pair_comm]
            exact drp_opt_train_preceding p g j (s j) (TreeN.lt_succ_self j) _
        have hy : B p y y = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.inlet).1 j
        change B p (A p (S p a y) v) (A p (S p k y) w) = a*k+ffDRPKernelMoment g f xs
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right,hy,hw,hv,mul_one,mul_zero,mul_zero,add_zero,zero_add,ih]

private theorem drp_opt_weight_step (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (v : R) :
    q g f*((-omegaRealTwo)*v*((-omegaRealTwo)*v))+(v*c g f)*(v*c g f) = v*v := by
    have hc := ff_drp_phase_prep_coeff_sum p g f hf
    let w := omegaRealTwo
    let z := q g f
    have hh : z*(w*w) = w*ffDRPPortTransfer g f := by
        change z*(w*w) = w*(w*z)
        rw [← mul_assoc z w w,mul_comm z w,mul_assoc,mul_comm z w]
    have hs (x y : R) : (x*y)*(x*y) = y*y*(x*x) := by
        rw [mul_comm x y,mul_assoc y x,← mul_assoc x y,mul_comm x y,mul_assoc y x,← mul_assoc y y]
    change z*((-w)*v*((-w)*v))+(v*c g f)*(v*c g f) = _
    rw [hs (-w) v,neg_mul_neg,mul_left_comm z (v*v),hh,
        hs v (c g f),mul_comm (c g f*c g f) (v*v),← left_distrib,add_comm _ (c g f*c g f),hc,mul_one]

theorem ff_drp_load_kernel_budget (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    q g f * ffDRPTrainInputEnergy (ffDRPLoadKernel g f n) +
        pw (c g f) n*pw (c g f) n = 𝟙 := by
    induction n with
    | nil => simp only [ffDRPLoadKernel,ffDRPTrainInputEnergy,ffDRPLoadPower,mul_zero,one_mul,zero_add]
    | cons k n ih =>
        cases k
        rw [ffDRPLoadKernel,ffDRPTrainInputEnergy,ffDRPLoadPower,left_distrib,add_comm (_ * (_ * _)),
            add_assoc,drp_opt_weight_step p g f hf,ih]

theorem ff_drp_load_kernel_energy (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    q g f*E p (ffDRPTrain p g j (ffDRPLoadKernel g f n)) =
        𝟙 + -(pw (c g f) n*pw (c g f) n) := by
    rw [ff_drp_train_input_energy_exact]
    let x := q g f*ffDRPTrainInputEnergy (ffDRPLoadKernel g f n)
    let v := pw (c g f) n*pw (c g f) n
    change x = 𝟙 + -v
    calc
        x = (x+v)+ -v := by rw [add_assoc,add_neg_cancel,add_zero]
        _ = _ := by rw [show x+v = 𝟙 from ff_drp_load_kernel_budget p g f hf n]

theorem ff_drp_load_optimal_bound (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    E p (S p (ffDRPFoldMemory g f xs 𝟘) (ffRecordTransverse p g f)) ≤
        (𝟙 + -(pw (c g f) (LocalStar.countL xs)*pw (c g f) (LocalStar.countL xs)))*E p (ffDRPTrain p g j xs) := by
    let v := ffDRPTrain p g j xs
    let w := ffDRPTrain p g j (ffDRPLoadKernel g f (LocalStar.countL xs))
    have hq : 𝟘 ≤ q g f := by
        change 𝟘 ≤ (𝟙 + -ffRecordAngle g f)*ffRecordAngle g f
        rw [← ff_record_foreign_transverse_energy p g f hf]
        exact omegaHaarCompletion_energy_nonneg p _
    have hc := r61C_haarPair_cauchySchwarz p v w
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,mul_comm (E p v)] at hc
    have hh := TreeR.mul_le_mul_of_nonneg_left hq hc
    rw [mul_comm (q g f) (B p v w * B p v w),← mul_assoc (q g f) (E p w) (E p v),ff_drp_load_kernel_energy p g f j hf] at hh
    rw [ff_drp_memory_moment,zero_mul,add_zero,omegaHaarCompletion_energy_scale,
        ff_record_foreign_transverse_energy p g f hf,← ff_drp_input_moment_pair p g f j xs]
    exact hh

#print axioms LocalStar.Rootless.ff_drp_memory_moment
#print axioms LocalStar.Rootless.ff_drp_input_moment_pair
#print axioms LocalStar.Rootless.ff_drp_load_kernel_budget
#print axioms LocalStar.Rootless.ff_drp_load_kernel_energy
#print axioms LocalStar.Rootless.ff_drp_load_optimal_bound


def ffDRPFoldBank (g : FFLateralSite) (f : TreeN) : List R → R → List R → List R
    | [], _, bs => bs
    | a :: xs, t, bs => ffDRPFoldBank g f xs (ffDRPNext g f a t) (ffDRPEmit g f a t :: bs)

def ffDRPFoldState (p : N) (g : FFLateralSite) (f : TreeN) (t : R) (bs : List R) : List R → H p
    | [] => ffDRPState p g f 𝟘 t [] bs
    | a :: xs => ffDRPState p g f a t (xs++[𝟘]) bs

theorem ff_drp_memory_terminal (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R) (bs : List R) :
    ffDRPRun p g f (LocalStar.countL xs) (ffDRPFoldState p g f t bs xs) =
        ffDRPState p g f 𝟘 (ffDRPFoldMemory g f xs t) [] (ffDRPFoldBank g f xs t bs) := by
    induction xs generalizing t bs with
    | nil => rfl
    | cons a xs ih =>
        rw [ff_drp_count_cons,show ∀ y, ffDRPRun p g f (s (LocalStar.countL xs)) y = ffDRPRun p g f (LocalStar.countL xs) (ffRecordMixedStep p g f y) from fun _ => rfl,ffDRPFoldState,ffDRPFoldMemory,ffDRPFoldBank]
        rw [← ih]
        cases xs with
        | nil =>
            rw [show ([] : List R)++[𝟘] = [𝟘] from rfl,ff_drp_autonomous_round p g f hf]
            rfl
        | cons b ys =>
            rw [List.cons_append,ff_drp_autonomous_round p g f hf]
            rfl

theorem ff_drp_arbitrary_train_terminal (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    ffDRPRun p g f (s (LocalStar.countL xs)) (ffDRPTrain p g o (xs++[𝟘])) =
        ffDRPState p g f 𝟘 (ffDRPFoldMemory g f xs 𝟘) [] (ffDRPFoldBank g f xs 𝟘 []) := by
    rw [show ∀ y, ffDRPRun p g f (s (LocalStar.countL xs)) y = ffDRPRun p g f (LocalStar.countL xs) (ffRecordMixedStep p g f y) from fun _ => rfl,← ff_drp_memory_terminal p g f hf]
    congr 1
    have h₀ : ffDRPBank p g o [] = omegaHaarCompletion_zero p := rfl
    cases xs with
    | nil =>
        rw [show ([] : List R)++[𝟘] = [𝟘] from rfl,ff_drp_train_at_mouth]
        rw [ffDRPFoldState]
        unfold ffDRPState
        simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,h₀]
    | cons a ys =>
        rw [List.cons_append,ff_drp_train_at_mouth]
        rw [ffDRPFoldState]
        unfold ffDRPState
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,h₀,omegaHaarCompletion_add_zero]

theorem ff_drp_arbitrary_train_pad_energy (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    E p (ffDRPTrain p g j (xs++[𝟘])) = E p (ffDRPTrain p g j xs) := by
    rw [ff_drp_train_input_energy_exact,ff_drp_train_input_energy_exact]
    induction xs with
    | nil => simp only [List.nil_append,ffDRPTrainInputEnergy,zero_mul,zero_add]
    | cons a xs ih => rw [List.cons_append,ffDRPTrainInputEnergy,ffDRPTrainInputEnergy,ih]

#print axioms LocalStar.Rootless.ff_drp_memory_terminal
#print axioms LocalStar.Rootless.ff_drp_arbitrary_train_terminal
#print axioms LocalStar.Rootless.ff_drp_arbitrary_train_pad_energy


local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "F" => ffDRPFuelVisible

private theorem drp_opt_bank_visible (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    P p (F g) (ffDRPBank p g j xs) = ffDRPBank p g j xs := by
    induction xs generalizing j with
    | nil =>
        change P p (F g) (Z p) = Z p
        exact omegaHaarCompletion_reminimize_zero p (F g)
    | cons a xs ih =>
        rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            show P p (F g) (ffLateralOut p g (s j)) = ffLateralOut p g (s j) from
                ff_buffer_read_same p g.node g.arity g.out (s j),ih]

theorem ff_drp_empty_inlet_reserve (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (bs : List R) :
    ffDRPFuelReserve p g (ffDRPState p g f 𝟘 t [] bs) = E p (S p t (ffRecordTransverse p g f)) := by
    let x := S p t (ffRecordTransverse p g f)
    let y := ffDRPBank p g o bs
    have hh : ffDRPState p g f 𝟘 t [] bs = A p x y := by
        unfold ffDRPState
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
            show ffDRPTrain p g o [] = Z p from rfl,omegaHaarCompletion_zero_add]
    have hx : P p (F g) x = Z p := by
        change P p (ffBufferRead g.node g.arity g.out) (S p t (ffRecordTransverse p g f)) = Z p
        rw [omegaHaarCompletion_reminimize_scale,ff_record_foreign_transverse_dark p g f hf,
            omegaHaarCompletion_scale_zeroVector]
    unfold ffDRPFuelReserve omegaHaarCompletion_residual
    rw [hh,omegaHaarCompletion_reminimize_add,hx,drp_opt_bank_visible,
        omegaHaarCompletion_zero_add]
    have he : D p (A p x y) y = x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_assoc,add_neg_cancel,add_zero]
    change E p (D p (A p x y) y) = E p x
    rw [he]

theorem ff_drp_load_actual_optimal_bound (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    let source := ffDRPTrain p g o (xs++[𝟘])
    ffDRPFuelReserve p g (ffDRPRun p g f (s (LocalStar.countL xs)) source) ≤
        (𝟙 + -(pw (c g f) (LocalStar.countL xs)*pw (c g f) (LocalStar.countL xs)))*E p source := by
    dsimp only
    rw [ff_drp_arbitrary_train_terminal p g f hf,ff_drp_empty_inlet_reserve p g f hf,
        ff_drp_arbitrary_train_pad_energy]
    exact ff_drp_load_optimal_bound p g f o hf xs

#print axioms LocalStar.Rootless.ff_drp_empty_inlet_reserve
#print axioms LocalStar.Rootless.ff_drp_load_actual_optimal_bound


def ffDRPMatchedPulses (g : FFLateralSite) (f : TreeN) (b : R) : TreeN → List R
    | [] => []
    | _ :: n => ffDRPLoadMouth g f b (TreeN.succ n) :: ffDRPMatchedPulses g f b n

private theorem drp_opt_matched_pad (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    ffDRPMatchedPulses g f b n ++ [𝟘] =
        ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        rw [ffDRPMatchedPulses,List.cons_append,ih,ffDRPLoadTrain]; rfl

private theorem drp_opt_matched_length (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    LocalStar.countL (ffDRPMatchedPulses g f b n) = n := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        rw [ffDRPMatchedPulses,ff_drp_count_cons,ih]; rfl

theorem ff_drp_load_actual_optimal_attained (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    let source := ffDRPTrain p g o (ffDRPMatchedPulses g f b n ++ [𝟘])
    ffDRPFuelReserve p g (ffDRPRun p g f (TreeN.succ n) source) =
        (𝟙 + -(pw (c g f) n*pw (c g f) n))*E p source := by
    dsimp only
    rw [drp_opt_matched_pad,ff_drp_load_inlet_realization p g f hf,
        ff_drp_empty_inlet_reserve p g f hf]
    exact ff_drp_load_native_store_fraction p g f hf b n

#print axioms LocalStar.Rootless.ff_drp_load_actual_optimal_attained


private theorem drp_opt_run_energy (p : N) (g : FFLateralSite) (f : TreeN) (n : TreeN) (x : H p) :
    E p (ffDRPRun p g f n x) = E p x := by
    induction n generalizing x with
    | nil => rfl
    | cons k n ih =>
        cases k
        rw [ffDRPRun,ih]
        exact ff_record_mixed_global_energy p g f x TreeN.one

theorem ff_drp_unavoidable_emission (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    let source := ffDRPTrain p g o (xs++[𝟘])
    let u := pw (c g f) (LocalStar.countL xs)
    (u*u)*E p source ≤ E p (P p (F g) (ffDRPRun p g f (s (LocalStar.countL xs)) source)) := by
    dsimp only
    let x := ffDRPTrain p g o (xs++[𝟘])
    let y := ffDRPRun p g f (s (LocalStar.countL xs)) x
    let r := ffDRPFuelReserve p g y
    let b := E p (P p (F g) y)
    let u := pw (c g f) (LocalStar.countL xs)
    let l := (u*u)*E p x
    have hh : b+r = E p x := by
        change E p (P p (F g) y) + E p (omegaHaarCompletion_residual p (F g) y) = E p x
        rw [← omegaHaarCompletion_reminimize_pythagoras,drp_opt_run_energy]
    have hb : r ≤ (𝟙 + -(u*u))*E p x := ff_drp_load_actual_optimal_bound p g f hf xs
    have hs := TreeR.add_le_add_right l hb
    change r+l ≤ (𝟙 + -(u*u))*E p x+(u*u)*E p x at hs
    rw [right_distrib,one_mul,neg_mul,add_assoc,neg_add_cancel,add_zero,← hh,add_comm r l] at hs
    have h := TreeR.add_le_add_right (-r) hs
    rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at h
    exact h

#print axioms LocalStar.Rootless.ff_drp_unavoidable_emission

end LocalStar.Rootless
