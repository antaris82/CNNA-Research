import Phase3_0186.GenesisDRPNightSupport
import Phase3_0186.GenesisDRPTraceInversion
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "c" => ffRecordSelfAmplitude
local notation "d" => ffDRPPortTransfer
local notation "pw" => ffDRPLoadPower

def ffDRPTraceFirst (g : FFLateralSite) (f : TreeN) (u : R) (bs : List R) : R :=
    (ffDRPTraceInverse g f u bs).2.headD 𝟘

theorem ff_drp_trace_inverse_split (g : FFLateralSite) (f : TreeN) (u : R) (as bs : List R) :
    ffDRPTraceInverse g f u (as ++ bs) =
        let q := ffDRPTraceInverse g f u bs
        let r := ffDRPTraceInverse g f q.1 as
        (r.1,r.2 ++ q.2) := by
    induction as with
    | nil => rfl
    | cons a as ih =>
        rw [List.cons_append,ffDRPTraceInverse,ih]
        dsimp only
        rw [ffDRPTraceInverse]
        rfl

theorem ff_drp_trace_first_difference (g : FFLateralSite) (f : TreeN) (u v b : R) (bs : List R) :
    ffDRPTraceFirst g f u (b::bs) + -ffDRPTraceFirst g f v (b::bs) =
        (-d g f)*((u + -v)*pw (c g f) (LocalStar.countL bs)) := by
    let x := (ffDRPTraceInverse g f u bs).1
    let y := (ffDRPTraceInverse g f v bs).1
    let z := (ffDRPTraceInverse g f 𝟘 bs).1
    let k := pw (c g f) (LocalStar.countL bs)
    have hu : x = z+u*k := ff_drp_trace_inverse_affine g f u bs
    have hv : y = z+v*k := ff_drp_trace_inverse_affine g f v bs
    change -(ffDRPEmit g f (-b) x) + -(-(ffDRPEmit g f (-b) y)) = _
    rw [neg_neg]
    unfold ffDRPEmit
    change -((-b)*c g f+x*d g f)+((-b)*c g f+y*d g f) = _
    rw [add_comm (-((-b)*c g f+x*d g f)),add_sub_add_left,hu,hv,right_distrib,right_distrib,add_sub_add_left,
        ← neg_mul (u*k) (d g f),← right_distrib]
    have ht : v*k+ -(u*k) = -((u + -v)*k) := by
        rw [right_distrib,neg_mul,neg_add,neg_neg,add_comm]
    rw [ht,neg_mul,neg_mul]
    simp only [mul_comm,mul_left_comm]
    rfl

theorem ff_drp_trace_first_identifies_terminal (g : FFLateralSite) (f : TreeN)
    (hc : c g f ≠ 𝟘) (hd : d g f ≠ 𝟘) (b u v : R) (bs : List R)
    (h : ffDRPTraceFirst g f u (b::bs) = ffDRPTraceFirst g f v (b::bs)) : u = v := by
    have hpow (k : TreeN) : pw (c g f) k ≠ 𝟘 := by
        induction k with
        | nil => exact Ne.symm TreeR.zero_ne_one
        | cons drpUnit k ih =>
            cases drpUnit
            exact TreeR.mul_ne_zero' ih hc
    have hd' : -d g f ≠ 𝟘 := by
        intro hn
        have hn' := congrArg (fun t : R => -t) hn
        rw [neg_neg,neg_zero] at hn'
        exact hd hn'
    have hh := ff_drp_trace_first_difference g f u v b bs
    rw [h,add_neg_cancel] at hh
    have he := TreeR.mul_left_cancel_of_ne hd' (show (-d g f)*((u + -v)*pw (c g f) (LocalStar.countL bs)) = (-d g f)*𝟘 from
        hh.symm.trans (mul_zero _).symm)
    rw [mul_comm] at he
    have he' := TreeR.mul_left_cancel_of_ne (hpow (LocalStar.countL bs))
        (he.trans (mul_zero _).symm)
    have h₀ := congrArg (fun t : R => t+v) he'
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at h₀

theorem ff_drp_access_train_dark (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    P p (ffDRPFuelVisible g) (ffDRPTrain p g j xs) = Z p := by
    induction xs generalizing j with
    | nil =>
        change P p (ffDRPFuelVisible g) (Z p) = Z p
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,
            omegaHaarCompletion_pair_zero_right]
    | cons a xs ih =>
        have hfix : P p (ffBufferRead g.node g.arity g.inlet) (ffLateralIn p g j) = ffLateralIn p g j :=
            ff_buffer_read_same p g.node g.arity g.inlet j
        have ht : P p (ffDRPFuelVisible g) (ffLateralIn p g j) = Z p := by
            change P p (ffBufferRead g.node g.arity g.out) (ffLateralIn p g j) = Z p
            rw [← hfix]
            exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
                (ff_tail_arms_disjoint g.node g.arity g.arity g.out g.inlet g.separate o o)
        rw [ffDRPTrain,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            ht,ih,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem ff_drp_access_state_projection (p : N) (g : FFLateralSite) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a t : R) (xs ys : List R) :
    P p (ffDRPFuelVisible g) (ffDRPState p g f a t xs ys) = A p (S p a (ffLateralOut p g o)) (ffDRPBank p g o ys) := by
    have hb : P p (ffDRPFuelVisible g) (ffDRPBank p g o ys) = ffDRPBank p g o ys := (ff_drp_bank_fixed p g o ys).1
    have ht : P p (ffDRPFuelVisible g) (ffRecordTransverse p g f) = Z p :=
        ff_record_foreign_transverse_dark p g f hf
    have hm : P p (ffDRPFuelVisible g) (ffLateralOut p g o) = ffLateralOut p g o :=
        ff_buffer_read_same p g.node g.arity g.out o
    unfold ffDRPState
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        ff_drp_access_train_dark,hm,ht,hb,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_access_inverse_projection (p : N) (g : FFLateralSite) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a u b : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u (b::bs)
    P p (ffDRPFuelVisible g) (ffDRPTraceCarry p g f a x.1 [] x.2) =
        S p (ffDRPTraceFirst g f u (b::bs)) (ffLateralOut p g o) := by
    dsimp only
    rw [ffDRPTraceInverse,ffDRPTraceCarry,ff_drp_access_state_projection p g f hf]
    change A p (S p _ (ffLateralOut p g o)) (Z p) = _
    rw [omegaHaarCompletion_add_zero]
    rfl

theorem ff_drp_access_projected_pair_identifies_terminal (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (hd : d g f ≠ 𝟘) (a b u v : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u (b::bs)
    let y := ffDRPTraceInverse g f v (b::bs)
    let m := fun (z : H p) => B p (ffLateralOut p g o) (P p (ffDRPFuelVisible g) z)
    m (ffDRPTraceCarry p g f a x.1 [] x.2) = m (ffDRPTraceCarry p g f a y.1 [] y.2) → u = v := by
    dsimp only
    intro hm
    rw [ff_drp_access_inverse_projection p g f hf a u b bs,
        ff_drp_access_inverse_projection p g f hf a v b bs,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        show B p (ffLateralOut p g o) (ffLateralOut p g o) = 𝟙 from
            (ff_buffer_arm_gram p g.node g.arity g.out).1 o,mul_one,mul_one] at hm
    exact ff_drp_trace_first_identifies_terminal g f hc hd b u v bs hm

theorem ff_drp_access_inverse_region_squared_distance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b u v : R) (bs : List R) :
    let x := ffDRPTraceInverse g f u (b::bs)
    let y := ffDRPTraceInverse g f v (b::bs)
    let l := P p (ffDRPFuelVisible g) (ffDRPTraceCarry p g f a x.1 [] x.2)
    let r := P p (ffDRPFuelVisible g) (ffDRPTraceCarry p g f a y.1 [] y.2)
    let h := d g f*(u + -v)
    let k := pw (c g f) (LocalStar.countL bs)
    E p (D p l r) = (k*k)*(h*h) := by
    dsimp only
    rw [ff_drp_access_inverse_projection p g f hf a u b bs,
        ff_drp_access_inverse_projection p g f hf a v b bs]
    let m := ffLateralOut p g o
    let i := ffDRPTraceFirst g f u (b::bs)
    let j := ffDRPTraceFirst g f v (b::bs)
    have hh : D p (S p i m) (S p j m) = S p (i + -j) m := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]
    have hn : E p m = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact (ff_buffer_arm_gram p g.node g.arity g.out).1 o
    rw [hh,omegaHaarCompletion_energy_scale,hn,mul_one,
        ff_drp_trace_first_difference g f u v b bs,neg_mul,neg_mul_neg]
    simp only [mul_assoc,mul_comm,mul_left_comm]

theorem ff_drp_access_carry_append (p : N) (g : FFLateralSite) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a t : R) (xs ys os : List R) :
    ffDRPRun p g f (LocalStar.countL xs) (ffDRPTraceCarry p g f a t os (xs ++ ys)) =
        ffDRPTraceCarry p g f a (ffDRPFoldMemory g f xs t) (ffDRPFoldBank g f xs t os) ys := by
    induction xs generalizing t os with
    | nil => rfl
    | cons b xs ih =>
        rw [ff_drp_count_cons,show ∀ y, ffDRPRun p g f (TreeN.succ (LocalStar.countL xs)) y = ffDRPRun p g f (LocalStar.countL xs) (ffRecordMixedStep p g f y) from fun _ => rfl,List.cons_append,ffDRPTraceCarry,ffDRPFoldMemory,ffDRPFoldBank,← ih]
        cases xs with
        | nil =>
            cases ys with
            | nil =>
                simp only [List.nil_append]
                rw [ff_drp_autonomous_round p g f hf]
                rfl
            | cons q qs =>
                simp only [List.nil_append,List.cons_append]
                rw [ff_drp_autonomous_round p g f hf]
                rfl
        | cons q qs =>
            rw [List.cons_append,List.cons_append,ff_drp_autonomous_round p g f hf]
            rfl

theorem ff_drp_access_inverse_prefix (p : N) (g : FFLateralSite) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a u : R) (as bs os : List R) :
    let x := ffDRPTraceInverse g f u (as ++ bs)
    let y := ffDRPTraceInverse g f u bs
    ffDRPRun p g f (LocalStar.countL as) (ffDRPTraceCarry p g f a x.1 os x.2) =
        ffDRPTraceCarry p g f a y.1 (as.reverse ++ os) y.2 := by
    dsimp only
    rw [ff_drp_trace_inverse_split]
    dsimp only
    let y := ffDRPTraceInverse g f u bs
    let z := ffDRPTraceInverse g f y.1 as
    change ffDRPRun p g f (LocalStar.countL as) (ffDRPTraceCarry p g f a z.1 os (z.2++y.2)) = _
    obtain ⟨hm,hh⟩ := ff_drp_trace_inverse_right p g f hf y.1 as
    have hl := ff_drp_trace_inverse_length g f y.1 as
    rw [← hl,ff_drp_access_carry_append p g f hf,ff_drp_trace_bank_reverse,hm,hh]

theorem ff_drp_access_projected_prefix (p : N) (g : FFLateralSite) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a u b : R) (as bs os : List R) :
    let x := ffDRPTraceInverse g f u (as ++ b::bs)
    P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL as) (ffDRPTraceCarry p g f a x.1 os x.2)) =
        A p (S p (ffDRPTraceFirst g f u (b::bs)) (ffLateralOut p g o))
            (ffDRPBank p g o (as.reverse++os)) := by
    dsimp only
    rw [ff_drp_access_inverse_prefix p g f hf]
    rw [ffDRPTraceInverse,ffDRPTraceCarry,ff_drp_access_state_projection p g f hf]
    rfl

private theorem access_shared_list_distance (p : N) (g : FFLateralSite) (a b : R) (z : H p) :
    E p (D p (A p (S p a (ffLateralOut p g o)) z) (A p (S p b (ffLateralOut p g o)) z)) =
        (a + -b)*(a + -b) := by
    let m := ffLateralOut p g o
    have hh : D p (A p (S p a m) z) (A p (S p b m) z) = S p (a + -b) m := by
        apply omegaHaarCompletion_pair_ext p
        intro v
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,
            add_comm (B p v (S p a m)),add_comm (B p v (S p b m)),add_sub_add_left,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]
    have hn : E p m = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact (ff_buffer_arm_gram p g.node g.arity g.out).1 o
    change E p (D p (A p (S p a m) z) (A p (S p b m) z)) = _
    rw [hh,omegaHaarCompletion_energy_scale,hn,mul_one]

theorem ff_drp_access_condition_at_prefix (p : N) (g : FFLateralSite) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a u v b : R) (as bs os : List R) :
    let x := ffDRPTraceInverse g f u (as ++ b::bs)
    let y := ffDRPTraceInverse g f v (as ++ b::bs)
    let p₀ := fun z => P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL as) z)
    let h := d g f*(u + -v)
    let k := pw (c g f) (LocalStar.countL bs)
    E p (D p (p₀ (ffDRPTraceCarry p g f a x.1 os x.2)) (p₀ (ffDRPTraceCarry p g f a y.1 os y.2))) =
        (k*k)*(h*h) := by
    dsimp only
    rw [ff_drp_access_projected_prefix p g f hf a u b as bs os,
        ff_drp_access_projected_prefix p g f hf a v b as bs os,
        access_shared_list_distance,ff_drp_trace_first_difference g f u v b bs,neg_mul,neg_mul_neg]
    simp only [mul_assoc,mul_comm,mul_left_comm]

theorem ff_drp_access_early_to_late (p : N) (g : FFLateralSite) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (k b : R) (as bs : List R) :
    let a := -(k*d g f)
    let u := k*c g f
    let events := as ++ b::bs
    let x := ffDRPTraceInverse g f u events
    let y := ffDRPTraceInverse g f (-u) events
    let x₀ := ffDRPTraceCarry p g f a x.1 [] x.2
    let y₀ := ffDRPTraceCarry p g f a y.1 [] y.2
    let see := fun z => P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL as) z)
    let out := B p (ffLateralOut p g (s o)) (ffRecordMixedStep p g f (ffDRPRun p g f (LocalStar.countL events) y₀))
    let v := pw (c g f) (LocalStar.countL bs)
    E p (D p (see x₀) (see y₀)) = (v*v)*(out*out) := by
    dsimp only
    rw [ff_drp_access_condition_at_prefix p g f hf (-(k*d g f)) (k*c g f) (-(k*c g f)) b as bs []]
    have h := (ff_drp_trace_phase_contrast_after_history p g f hf k (as ++ b::bs)).2.2
    dsimp only at h
    rw [h,neg_neg]
    let t := (k*c g f)*d g f
    have hh : d g f*(k*c g f+k*c g f) = t+t := by
        unfold t
        rw [left_distrib,mul_comm (d g f)]
    rw [hh,← neg_add,neg_mul_neg]

theorem ff_drp_access_energy_attenuation (g : FFLateralSite) (f : TreeN) (n : TreeN) :
    pw (c g f) n * pw (c g f) n = pw (c g f*c g f) n := by
    induction n with
    | nil => rw [ffDRPLoadPower,ffDRPLoadPower,one_mul]
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPLoadPower,ffDRPLoadPower,← ih]
        simp only [mul_assoc,mul_comm,mul_left_comm]

private def accessNineSixteen : QStar :=
    (natCast : TreeN → QStar) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) *
        eps (K := QStar) ((TreeN.succ (TreeN.succ TreeN.two)))

theorem ff_drp_access_binary_ternary_attenuation (g : FFLateralSite) (h : g.arity = o) (n : TreeN) :
    pw (c g TreeN.one) n * pw (c g TreeN.one) n = pw (ofQ accessNineSixteen) n := by
    have hh := ff_drp_binary_ternary_block_relaxation g h 𝟘 𝟘 𝟙 𝟘
    rw [ff_drp_memory_delta_after_block,neg_zero,add_zero,one_mul,one_mul] at hh
    change c g TreeN.one*c g TreeN.one = ofQ accessNineSixteen at hh
    rw [ff_drp_access_energy_attenuation,hh]

private theorem access_mixed_pair (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    B p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) = B p x y := by
    unfold ffRecordMixedStep
    rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]

theorem ff_drp_access_global_distance_invariant (p : N) (g : FFLateralSite) (f : TreeN) (j : TreeN) (x y : H p) :
    E p (D p (ffDRPRun p g f j x) (ffDRPRun p g f j y)) = E p (D p x y) := by
    induction j generalizing x y with
    | nil => rfl
    | cons drpUnit j ih =>
        cases drpUnit
        rw [ffDRPRun,ffDRPRun,ih,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
        simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            access_mixed_pair]

theorem ff_drp_access_terminal_global_distance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a u v : R) (os : List R) :
    E p (D p (ffDRPState p g f a u [] os) (ffDRPState p g f a v [] os)) =
        (u + -v)*(u + -v)*ffDRPLoadWeight g f := by
    let m := ffRecordTransverse p g f
    let l := S p a (ffLateralOut p g o)
    let z := ffDRPBank p g o os
    have hh : D p (ffDRPState p g f a u [] os) (ffDRPState p g f a v [] os) = S p (u + -v) m := by
        apply omegaHaarCompletion_pair_ext p
        intro y
        unfold ffDRPState
        change B p y (D p (A p (A p l (S p u m)) (A p (Z p) z))
            (A p (A p l (S p v m)) (A p (Z p) z))) = _
        rw [omegaHaarCompletion_zero_add]
        simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]
        let L := B p y l
        let U := u*B p y m
        let V := v*B p y m
        let C := B p y z
        change (L+U+C)+ -(L+V+C) = U+ -V
        rw [add_assoc L U C,add_assoc L V C,add_sub_add_left,add_comm U C,add_comm V C,add_sub_add_left]
    rw [hh,omegaHaarCompletion_energy_scale]
    unfold m
    rw [ff_record_foreign_transverse_energy p g f hf]
    rfl

theorem ff_drp_access_fraction_of_global_distance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a u v b : R) (as bs os : List R) :
    let events := as ++ b::bs
    let x := ffDRPTraceInverse g f u events
    let y := ffDRPTraceInverse g f v events
    let z := ffDRPTraceCarry p g f a x.1 os x.2
    let z' := ffDRPTraceCarry p g f a y.1 os y.2
    let see := fun z => P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL as) z)
    let h := pw (c g f) (LocalStar.countL bs)
    E p (D p (see z) (see z')) =
        (h*h)*(𝟙 + -(c g f*c g f))*E p (D p z z') := by
    dsimp only
    rw [ff_drp_access_condition_at_prefix p g f hf]
    let events := as ++ b::bs
    let x := ffDRPTraceInverse g f u events
    let y := ffDRPTraceInverse g f v events
    let z := ffDRPTraceCarry p g f a x.1 os x.2
    let z' := ffDRPTraceCarry p g f a y.1 os y.2
    have h₀ := ff_drp_access_inverse_prefix p g f hf a u events [] os
    have h₁ := ff_drp_access_inverse_prefix p g f hf a v events [] os
    dsimp only at h₀ h₁
    rw [List.append_nil,ffDRPTraceInverse,ffDRPTraceCarry] at h₀ h₁
    change ffDRPRun p g f (LocalStar.countL events) z = ffDRPState p g f a u [] (events.reverse++os) at h₀
    change ffDRPRun p g f (LocalStar.countL events) z' = ffDRPState p g f a v [] (events.reverse++os) at h₁
    rw [← ff_drp_access_global_distance_invariant p g f (LocalStar.countL events) z z',h₀,h₁,
        ff_drp_access_terminal_global_distance p g f hf]
    have hs := ff_drp_phase_prep_coeff_sum p g f hf
    let j := c g f*c g f
    let q := d g f
    let m := omegaRealTwo
    change j+m*q = 𝟙 at hs
    have hcoeff : 𝟙 + -j = m*q := by
        rw [← hs,add_comm j (m*q),add_assoc,add_neg_cancel,add_zero]
    rw [hcoeff]
    let r := ffDRPLoadWeight g f
    change (pw (c g f) (LocalStar.countL bs) * pw (c g f) (LocalStar.countL bs)) * ((m*r*(u + -v))*(m*r*(u + -v))) =
        (pw (c g f) (LocalStar.countL bs) * pw (c g f) (LocalStar.countL bs)) * (m*(m*r))*((u + -v)*(u + -v)*r)
    simp only [mul_assoc,mul_comm,mul_left_comm]

theorem ff_drp_access_prefix_tap_identifies_terminal (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (hd : d g f ≠ 𝟘)
    (a u v b : R) (as bs os : List R) :
    let x := ffDRPTraceInverse g f u (as ++ b::bs)
    let y := ffDRPTraceInverse g f v (as ++ b::bs)
    let m := fun (z : H p) => B p (ffLateralOut p g o)
        (P p (ffDRPFuelVisible g) (ffDRPRun p g f (LocalStar.countL as) z))
    m (ffDRPTraceCarry p g f a x.1 os x.2) = m (ffDRPTraceCarry p g f a y.1 os y.2) → u = v := by
    dsimp only
    intro hm
    rw [ff_drp_access_projected_prefix p g f hf a u b as bs os,
        ff_drp_access_projected_prefix p g f hf a v b as bs os,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        show B p (ffLateralOut p g o) (ffLateralOut p g o) = 𝟙 from
            (ff_buffer_arm_gram p g.node g.arity g.out).1 o,mul_one,mul_one] at hm
    let h := B p (ffLateralOut p g o) (ffDRPBank p g o (as.reverse ++ os))
    have hj := congrArg (fun z : R => z + -h) hm
    change (ffDRPTraceFirst g f u (b::bs)+h)+ -h =
        (ffDRPTraceFirst g f v (b::bs)+h)+ -h at hj
    simp only [add_assoc,add_neg_cancel,add_zero] at hj
    exact ff_drp_trace_first_identifies_terminal g f hc hd b u v bs hj

#print axioms LocalStar.Rootless.ff_drp_trace_inverse_split
#print axioms LocalStar.Rootless.ff_drp_trace_first_difference
#print axioms LocalStar.Rootless.ff_drp_trace_first_identifies_terminal
#print axioms LocalStar.Rootless.ff_drp_access_train_dark
#print axioms LocalStar.Rootless.ff_drp_access_state_projection
#print axioms LocalStar.Rootless.ff_drp_access_inverse_projection
#print axioms LocalStar.Rootless.ff_drp_access_projected_pair_identifies_terminal
#print axioms LocalStar.Rootless.ff_drp_access_inverse_region_squared_distance
#print axioms LocalStar.Rootless.ff_drp_access_carry_append
#print axioms LocalStar.Rootless.ff_drp_access_inverse_prefix
#print axioms LocalStar.Rootless.ff_drp_access_projected_prefix
#print axioms LocalStar.Rootless.ff_drp_access_condition_at_prefix
#print axioms LocalStar.Rootless.ff_drp_access_early_to_late
#print axioms LocalStar.Rootless.ff_drp_access_energy_attenuation
#print axioms LocalStar.Rootless.ff_drp_access_binary_ternary_attenuation
#print axioms LocalStar.Rootless.ff_drp_access_global_distance_invariant
#print axioms LocalStar.Rootless.ff_drp_access_terminal_global_distance
#print axioms LocalStar.Rootless.ff_drp_access_fraction_of_global_distance
#print axioms LocalStar.Rootless.ff_drp_access_prefix_tap_identifies_terminal
end LocalStar.Rootless
