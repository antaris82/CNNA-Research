import Phase3_0186.GenesisDRPFivePulse
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN12" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))
local notation "drpN16" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))
local notation "drpN20" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))
local notation "drpN21" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) + TreeN.one)
local notation "drpN252" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + TreeN.one) + TreeN.one) + TreeN.one)))
local notation "drpN320" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))
local notation "drpN352" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))) + TreeN.one))))))
local notation "drpN420" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + TreeN.one))) + TreeN.one)))
local notation "drpN672" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) + TreeN.one))))))
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn

def ffDRPLagTwo (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : R :=
    B p x (ffRecordMixedStep p g f (ffRecordMixedStep p g f x))

def ffDRPFixedTailLag (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : R :=
    ffDRPLagTwo p g f (P p (ffTailArm g.node g.arity g.out i1) x)

private theorem drp_lag_step_pair (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    B p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) = B p x y := by
    unfold ffRecordMixedStep
    rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]

theorem ff_drp_lag_two_global_invariant (p : N) (g : FFLateralSite) (f n : TreeN) (x : H p) :
    ffDRPLagTwo p g f (cnnaMemory_iter p (ffRecordMixedStep p g f) n x) = ffDRPLagTwo p g f x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        let y := cnnaMemory_iter p (ffRecordMixedStep p g f) n x
        change ffDRPLagTwo p g f (ffRecordMixedStep p g f y) = _
        unfold ffDRPLagTwo
        rw [drp_lag_step_pair]
        exact ih

private theorem drp_lag_train_pad (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    ffDRPTrain p g j (𝟘 :: xs) = ffDRPTrain p g (s j) xs := by
    rw [ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_lag_two_train (p : N) (g : FFLateralSite) (f : TreeN) (xs : List R) :
    ffDRPLagTwo p g f (ffDRPTrain p g o xs) = ffDRPTrainPair (𝟘 :: 𝟘 :: xs) xs := by
    unfold ffDRPLagTwo
    let u := ffRecordMixedStep p g f
    have hu : u (u (ffDRPTrain p g i2 xs)) = ffDRPTrain p g o xs := by
        unfold u
        rw [ff_drp_train_advance p g f i1 xs,ff_drp_train_advance p g f o xs]
    have hh := drp_lag_step_pair p g f (u (ffDRPTrain p g i2 xs)) (u (ffDRPTrain p g o xs))
    change B p (u (u (ffDRPTrain p g i2 xs))) (u (u (ffDRPTrain p g o xs))) =
        B p (u (ffDRPTrain p g i2 xs)) (u (ffDRPTrain p g o xs)) at hh
    rw [hu] at hh
    rw [hh,drp_lag_step_pair p g f,← drp_lag_train_pad p g i1 xs,
        ← drp_lag_train_pad p g o (𝟘 :: xs),ff_drp_train_pair]

private theorem drp_lag_out_pair_before (p : N) (g : FFLateralSite) (k j : TreeN)
    (hk : k ≠ j) (hlt : TreeN.PathLT k j) (bs : List R) :
    B p (X p g (s k)) (ffDRPBank p g j bs) = 𝟘 := by
    induction bs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons b bs ih =>
        have hj : k ≠ s j := by
            intro h
            have hh := TreeN.lt_trans hlt (TreeN.lt_succ_self j)
            rw [h] at hh
            exact TreeN.lt_irrefl _ hh
        have hh : B p (X p g (s k)) (X p g (s j)) = 𝟘 :=
            (ff_buffer_arm_gram p g.node g.arity g.out).2 (s k) (s j)
                (fun h => hk (TreeN.succ_injective h))
        rw [ffDRPBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            hh,ih (s j) hj (TreeN.lt_trans hlt (TreeN.lt_succ_self j)),mul_zero,zero_add]

theorem ff_drp_bank_pair (p : N) (g : FFLateralSite) (j : TreeN) (xs ys : List R) :
    B p (ffDRPBank p g j xs) (ffDRPBank p g j ys) = ffDRPTrainPair xs ys := by
    induction xs generalizing j ys with
    | nil => exact omegaHaarCompletion_pair_zero_left p _
    | cons a xs ih =>
        cases ys with
        | nil => exact omegaHaarCompletion_pair_zero_right p _
        | cons b ys =>
            have h₀ : B p (X p g (s j)) (X p g (s j)) = 𝟙 :=
                (ff_buffer_arm_gram p g.node g.arity g.out).1 (s j)
            have hj := TreeN.lt_succ_self j
            have he : j ≠ s j := fun h => (TreeN.lt_irrefl _)
                ((congrArg (fun k => TreeN.PathLT k (s j)) h).mp hj)
            have h₁ := drp_lag_out_pair_before p g j (s j) he hj ys
            have h₂ : B p (ffDRPBank p g (s j) xs) (X p g (s j)) = 𝟘 := by
                rw [omegaHaarCompletion_pair_comm]
                exact drp_lag_out_pair_before p g j (s j) he hj xs
            rw [ffDRPBank,ffDRPBank,ffDRPTrainPair]
            simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
                h₀,h₁,h₂,ih (s j) ys,mul_one,mul_zero,zero_add,add_zero]
            rw [mul_comm b a]

private theorem drp_lag_bank_pad (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    ffDRPBank p g j (𝟘 :: xs) = ffDRPBank p g (s j) xs := by
    rw [ffDRPBank,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_lag_two_bank (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    ffDRPLagTwo p g f (ffDRPBank p g o xs) = ffDRPTrainPair xs (𝟘 :: 𝟘 :: xs) := by
    unfold ffDRPLagTwo
    rw [ff_drp_bank_advance p g f hf o xs,ff_drp_bank_advance p g f hf i1 xs,
        ← drp_lag_bank_pad p g i1 xs,← drp_lag_bank_pad p g o (𝟘 :: xs),ff_drp_bank_pair]

private theorem drp_lag_tail_fixes_bank (p : N) (g : FFLateralSite) (j : TreeN)
    (hj : TreeN.PathLE i1 (s j)) (xs : List R) :
    P p (ffTailArm g.node g.arity g.out i1) (ffDRPBank p g j xs) = ffDRPBank p g j xs := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons a xs ih =>
        rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            ff_record_tail_contains_age p g i1 (s j) hj,
            ih (s j) (TreeN.le_of_lt (TreeN.lt_succ_of_le hj))]

theorem ff_drp_fixed_tail_lag_on_state (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) (xs : List R) :
    ffDRPFixedTailLag p g f (ffDRPState p g f a t [] xs) = ffDRPTrainPair xs (𝟘 :: 𝟘 :: xs) := by
    let d := ffTailArm g.node g.arity g.out i1
    let c := ffBufferRead g.node g.arity g.out
    have h₀ : P p d (X p g o) = Z p :=
        ff_record_tail_before_age_dark p g i1 o (TreeN.lt_succ_self _)
    have h₁ : P p d (ffRecordTransverse p g f) = Z p := by
        have hn := omegaHaarCompletion_reminimize_nested_down p d c
            (ff_record_aperture_cuts_nested g i1) (ffRecordTransverse p g f)
        rw [← hn]
        have hr : P p c (ffRecordTransverse p g f) = Z p :=
            ff_record_foreign_transverse_dark p g f hf
        rw [hr,omegaHaarCompletion_reminimize_zero]
    have h₂ : P p d (ffDRPBank p g o xs) = ffDRPBank p g o xs :=
        drp_lag_tail_fixes_bank p g o (TreeN.le_refl _) xs
    unfold ffDRPFixedTailLag ffDRPState ffDRPTrain
    change ffDRPLagTwo p g f (P p d (A p (A p (S p a (X p g o)) (S p t (ffRecordTransverse p g f)))
        (A p (Z p) (ffDRPBank p g o xs)))) = _
    simp only [omegaHaarCompletion_zero_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,h₀,h₁,h₂,omegaHaarCompletion_scale_zeroVector]
    exact ff_drp_lag_two_bank p g f hf xs

private theorem drp_lag_nat_add (m n : TreeN) : ffDRPFiveNat (m+n) = ffDRPFiveNat m + ffDRPFiveNat n := by
    change ofQ (natCast (K := QStar) (m+n)) =
        ofQ (natCast m) + ofQ (natCast n)
    rw [natCast_add,ofQ_add]

private theorem drp_lag_nat_mul (m n : TreeN) : ffDRPFiveNat (m*n) = ffDRPFiveNat m * ffDRPFiveNat n := by
    change ofQ (natCast (K := QStar) (m*n)) =
        ofQ (natCast m) * ofQ (natCast n)
    rw [natCast_mul,ofQ_mul]

def ffDRPLagSource (b : Bool) : List R :=
    [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,
      (if b then ffDRPFiveNat drpN20 else -ffDRPFiveNat drpN20),
      (if b then -ffDRPFiveNat drpN21 else ffDRPFiveNat drpN21),-ffDRPFiveNat drpN21]
set_option maxRecDepth 8192 in
theorem ff_drp_lag_two_five_exact (p : N) (g : FFLateralSite) (f : TreeN) :
    ffDRPLagTwo p g f (ffDRPTrain p g o (ffDRPLagSource false)) = ffDRPFiveNat drpN352 ∧
    ffDRPLagTwo p g f (ffDRPTrain p g o (ffDRPLagSource true)) = -ffDRPFiveNat drpN352 := by
    rw [ff_drp_lag_two_train,ff_drp_lag_two_train]
    simp only [ffDRPLagSource,Bool.false_eq_true,ite_false,ite_true,ffDRPTrainPair,
        zero_mul,zero_add,add_zero,neg_mul,mul_neg,neg_neg]
    rw [← drp_lag_nat_mul drpN16 drpN20,← drp_lag_nat_mul drpN12 drpN21,← drp_lag_nat_mul drpN20 drpN21]
    change (-ffDRPFiveNat drpN320 + (ffDRPFiveNat drpN252 + ffDRPFiveNat drpN420) = ffDRPFiveNat drpN352) ∧
        (ffDRPFiveNat drpN320 + (-ffDRPFiveNat drpN252 + -ffDRPFiveNat drpN420) = -ffDRPFiveNat drpN352)
    rw [← drp_lag_nat_add drpN252 drpN420,← neg_add,← drp_lag_nat_add drpN252 drpN420]
    have h : ffDRPFiveNat drpN672 = ffDRPFiveNat drpN320 + ffDRPFiveNat drpN352 := drp_lag_nat_add drpN320 drpN352
    rw [show ffDRPFiveNat (drpN252+drpN420) = ffDRPFiveNat drpN672 from rfl,h,← add_assoc,neg_add_cancel,zero_add,neg_add,← add_assoc,add_neg_cancel,zero_add]
    exact ⟨rfl,rfl⟩

def ffDRPFixedTailScore (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : R :=
    let y := P p (ffTailArm g.node g.arity g.out i1) x
    omegaHaarCompletion_energy p (A p y (ffRecordMixedStep p g f (ffRecordMixedStep p g f y)))

theorem ff_drp_fixed_tail_score_exact (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) :
    ffDRPFixedTailScore p g f x =
        omegaRealTwo * (omegaHaarCompletion_energy p (P p (ffTailArm g.node g.arity g.out i1) x) +
            ffDRPFixedTailLag p g f x) := by
    let y := P p (ffTailArm g.node g.arity g.out i1) x
    let z := ffRecordMixedStep p g f (ffRecordMixedStep p g f y)
    change omegaHaarCompletion_energy p (A p y z) =
        omegaRealTwo * (omegaHaarCompletion_energy p y + B p y z)
    have hz : B p z z = B p y y := by
        unfold z
        rw [drp_lag_step_pair,drp_lag_step_pair]
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p z y,hz]
    change B p y y + B p y z + (B p y z + B p y y) = (𝟙+𝟙)*(B p y y + B p y z)
    rw [right_distrib,one_mul,add_comm (B p y z) (B p y y)]

theorem ff_drp_lag_autonomous_coast (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (xs : List R) :
    ffRecordMixedStep p g f (ffDRPState p g f 𝟘 t [] xs) =
        ffDRPState p g f 𝟘 (t*ffRecordSelfAmplitude g f) [] (ffDRPEmit g f 𝟘 t :: xs) := by
    have hh : ffDRPState p g f 𝟘 t [] xs = ffDRPState p g f 𝟘 t [𝟘] xs := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add]
    rw [hh,ff_drp_autonomous_round p g f hf]
    unfold ffDRPNext
    rw [zero_mul,zero_add]

theorem ff_drp_fixed_tail_lag_increment (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t b₀ b₁ : R) (xs : List R) :
    let x := ffDRPState p g f 𝟘 t [] (b₀ :: b₁ :: xs)
    ffDRPFixedTailLag p g f (ffRecordMixedStep p g f x) =
        ffDRPFixedTailLag p g f x + b₁ * ffDRPEmit g f 𝟘 t := by
    dsimp only
    rw [ff_drp_lag_autonomous_coast p g f hf,ff_drp_fixed_tail_lag_on_state p g f hf,
        ff_drp_fixed_tail_lag_on_state p g f hf]
    simp only [ffDRPTrainPair, mul_zero,zero_add]
    rw [add_comm]

private theorem drp_lag_memory_bank_orthogonal (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    B p (ffRecordTransverse p g f) (ffDRPBank p g o xs) = 𝟘 := by
    let d := ffTailArm g.node g.arity g.out i1
    let c := ffBufferRead g.node g.arity g.out
    have hh : P p d (ffDRPBank p g o xs) = ffDRPBank p g o xs :=
        drp_lag_tail_fixes_bank p g o (TreeN.le_refl _) xs
    rw [← hh,← omegaHaarCompletion_reminimize_selfAdjoint]
    have hn := omegaHaarCompletion_reminimize_nested_down p d c
        (ff_record_aperture_cuts_nested g i1) (ffRecordTransverse p g f)
    rw [← hn]
    have hz : P p c (ffRecordTransverse p g f) = Z p := ff_record_foreign_transverse_dark p g f hf
    rw [hz,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_pair_zero_left]

private theorem drp_lag_coast_state_split (p : N) (g : FFLateralSite) (f : TreeN) (t : R) (xs : List R) :
    ffDRPState p g f 𝟘 t [] xs = A p (S p t (ffRecordTransverse p g f)) (ffDRPBank p g o xs) := by
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_lag_fixed_after_two_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (xs : List R) :
    let x := ffDRPState p g f 𝟘 t [] xs
    let u := ffRecordMixedStep p g f
    let c := ffRecordSelfAmplitude g f
    let q := (𝟙 + -ffRecordAngle g f)*ffRecordAngle g f
    ffDRPLagTwo p g f x = ffDRPFixedTailLag p g f (u (u x)) + ((t*t)*q)*(c*c) := by
    dsimp only
    unfold ffDRPLagTwo
    rw [ff_drp_lag_autonomous_coast p g f hf,ff_drp_lag_autonomous_coast p g f hf]
    let c := ffRecordSelfAmplitude g f
    let m := ffRecordTransverse p g f
    let ys := ffDRPEmit g f 𝟘 (t*c) :: ffDRPEmit g f 𝟘 t :: xs
    let bank := ffDRPBank p g o
    let q := (𝟙 + -ffRecordAngle g f)*ffRecordAngle g f
    change B p (ffDRPState p g f 𝟘 t [] xs) (ffDRPState p g f 𝟘 ((t*c)*c) [] ys) =
        ffDRPFixedTailLag p g f (ffDRPState p g f 𝟘 ((t*c)*c) [] ys) + ((t*t)*q)*(c*c)
    rw [ff_drp_fixed_tail_lag_on_state p g f hf,drp_lag_coast_state_split,drp_lag_coast_state_split]
    have hz₀ : B p m (bank ys) = 𝟘 := drp_lag_memory_bank_orthogonal p g f hf ys
    have hz₁ : B p (bank xs) m = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm]
        exact drp_lag_memory_bank_orthogonal p g f hf xs
    have hm : B p m m = q := by
        rw [omegaHaarCompletion_pair_self,ff_record_foreign_transverse_energy p g f hf]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
    change (t*c*c)*(t*B p m m + B p (bank xs) m) +
        (t*B p m (bank ys) + B p (bank xs) (bank ys)) = _
    rw [hz₀,hz₁,hm,mul_zero,add_zero,zero_add]
    rw [show B p (bank xs) (bank ys) = ffDRPTrainPair xs ys from ff_drp_bank_pair p g o xs ys]
    have hl : ffDRPTrainPair ys (𝟘 :: 𝟘 :: ys) = ffDRPTrainPair xs ys := by
        unfold ys
        simp only [ffDRPTrainPair,mul_zero,zero_add]
    rw [hl,add_comm]
    simp only [mul_assoc,mul_comm,mul_left_comm]

def ffDRPFixedLagDefect (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : R :=
    ffDRPLagTwo p g f x + -ffDRPFixedTailLag p g f (ffRecordMixedStep p g f (ffRecordMixedStep p g f x))

theorem ff_drp_lag_defect_coast_factor (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (xs : List R) :
    let x := ffDRPState p g f 𝟘 t [] xs
    let c := ffRecordSelfAmplitude g f
    ffDRPFixedLagDefect p g f (ffRecordMixedStep p g f x) =
        (c*c) * ffDRPFixedLagDefect p g f x := by
    dsimp only
    let c := ffRecordSelfAmplitude g f
    let q := (𝟙 + -ffRecordAngle g f)*ffRecordAngle g f
    have h (z : R) (bs : List R) : ffDRPFixedLagDefect p g f (ffDRPState p g f 𝟘 z [] bs) =
        ((z*z)*q)*(c*c) := by
        unfold ffDRPFixedLagDefect
        rw [ff_drp_lag_fixed_after_two_balance p g f hf z bs,add_comm]
        rw [← add_assoc,neg_add_cancel,zero_add]
    rw [ff_drp_lag_autonomous_coast p g f hf t xs,h,h]
    change (t*c*(t*c)*q)*(c*c) = (c*c)*((t*t*q)*(c*c))
    simp only [mul_assoc,mul_comm,mul_left_comm]

#print axioms LocalStar.Rootless.ff_drp_lag_two_global_invariant
#print axioms LocalStar.Rootless.ff_drp_lag_two_train
#print axioms LocalStar.Rootless.ff_drp_bank_pair
#print axioms LocalStar.Rootless.ff_drp_lag_two_bank
#print axioms LocalStar.Rootless.ff_drp_fixed_tail_lag_on_state
#print axioms LocalStar.Rootless.ff_drp_lag_two_five_exact
#print axioms LocalStar.Rootless.ff_drp_fixed_tail_score_exact
#print axioms LocalStar.Rootless.ff_drp_lag_autonomous_coast
#print axioms LocalStar.Rootless.ff_drp_fixed_tail_lag_increment
#print axioms LocalStar.Rootless.ff_drp_lag_fixed_after_two_balance
#print axioms LocalStar.Rootless.ff_drp_lag_defect_coast_factor
end LocalStar.Rootless
