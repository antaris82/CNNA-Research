import Phase3_0186.GenesisDRPFixedLag
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN3" => (TreeN.succ TreeN.two)
local notation "drpN4" => (TreeN.succ (TreeN.succ TreeN.two))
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
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut

def ffDRPLagAll (p : N) (g : FFLateralSite) (f n : TreeN) (x : H p) : R :=
    B p x (cnnaMemory_iter p (ffRecordMixedStep p g f) n x)

private theorem drp_all_lags_step_pair (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    B p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) = B p x y := by
    unfold ffRecordMixedStep
    rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]

private theorem drp_all_lags_iter_pair (p : N) (g : FFLateralSite) (f n : TreeN) (x y : H p) :
    B p (cnnaMemory_iter p (ffRecordMixedStep p g f) n x)
        (cnnaMemory_iter p (ffRecordMixedStep p g f) n y) = B p x y := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (ffRecordMixedStep p g f (cnnaMemory_iter p (ffRecordMixedStep p g f) n x))
            (ffRecordMixedStep p g f (cnnaMemory_iter p (ffRecordMixedStep p g f) n y)) = _
        rw [drp_all_lags_step_pair,ih]

private theorem drp_all_lags_train_advance (p : N) (g : FFLateralSite) (f n j : TreeN)
    (xs : List R) :
    cnnaMemory_iter p (ffRecordMixedStep p g f) n (ffDRPTrain p g (n+j) xs) = ffDRPTrain p g j xs := by
    induction n generalizing j with
    | nil => rfl
    | cons h n ih =>
        cases h
        show ffRecordMixedStep p g f
            (cnnaMemory_iter p (ffRecordMixedStep p g f) n (ffDRPTrain p g ((s n)+j) xs)) =
            ffDRPTrain p g j xs
        rw [show (s n)+j = n+(s j) from (TreeN.succ_add n j).trans (TreeN.add_succ n j).symm]
        rw [ih (s j),ff_drp_train_advance]

def ffDRPZeroPad : TreeN → List R → List R
    | [], xs => xs
    | _ :: n, xs => 𝟘 :: ffDRPZeroPad n xs

private theorem drp_all_lags_train_pad (p : N) (g : FFLateralSite) (n j : TreeN)
    (xs : List R) :
    ffDRPTrain p g j (ffDRPZeroPad n xs) = ffDRPTrain p g (n+j) xs := by
    induction n generalizing j with
    | nil => rfl
    | cons h n ih =>
        cases h
        rw [ffDRPZeroPad,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,ih (s j)]
        exact congrArg (fun k => ffDRPTrain p g k xs)
            ((TreeN.add_succ n j).trans (TreeN.succ_add n j).symm)

private theorem drp_all_lags_bank_pad (p : N) (g : FFLateralSite) (n j : TreeN) (xs : List R) :
    ffDRPBank p g j (ffDRPZeroPad n xs) = ffDRPBank p g (n+j) xs := by
    induction n generalizing j with
    | nil => rfl
    | cons h n ih =>
        cases h
        rw [ffDRPZeroPad,ffDRPBank,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,ih (s j)]
        exact congrArg (fun k => ffDRPBank p g k xs)
            ((TreeN.add_succ n j).trans (TreeN.succ_add n j).symm)

private theorem drp_all_lags_bank_advance (p : N) (g : FFLateralSite) (f n j : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    cnnaMemory_iter p (ffRecordMixedStep p g f) n (ffDRPBank p g j xs) = ffDRPBank p g (n+j) xs := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change ffRecordMixedStep p g f
            (cnnaMemory_iter p (ffRecordMixedStep p g f) n (ffDRPBank p g j xs)) =
            ffDRPBank p g (s (n+j)) xs
        rw [ih,ff_drp_bank_advance p g f hf]

theorem ff_drp_lag_all_bank (p : N) (g : FFLateralSite) (f n : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    ffDRPLagAll p g f n (ffDRPBank p g o xs) = ffDRPTrainPair xs (ffDRPZeroPad n xs) := by
    unfold ffDRPLagAll
    rw [drp_all_lags_bank_advance p g f n o hf,← drp_all_lags_bank_pad p g n o,ff_drp_bank_pair]

theorem ff_drp_lag_all_invariant (p : N) (g : FFLateralSite) (f n k : TreeN) (x : H p) :
    ffDRPLagAll p g f n (cnnaMemory_iter p (ffRecordMixedStep p g f) k x) =
        ffDRPLagAll p g f n x := by
    let u := ffRecordMixedStep p g f
    have hc (z : H p) : cnnaMemory_iter p u n (u z) = u (cnnaMemory_iter p u n z) := by
        induction n with
        | nil => rfl
        | cons h n ih =>
            cases h
            change u (cnnaMemory_iter p u n (u z)) = u (u (cnnaMemory_iter p u n z))
            rw [ih]
    induction k with
    | nil => rfl
    | cons h k ih =>
        cases h
        let z := cnnaMemory_iter p u k x
        change ffDRPLagAll p g f n (u z) = _
        unfold ffDRPLagAll
        change B p (u z) (cnnaMemory_iter p u n (u z)) = _
        rw [hc,drp_all_lags_step_pair p g f]
        exact ih

theorem ff_drp_lag_all_train (p : N) (g : FFLateralSite) (f n : TreeN) (xs : List R) :
    ffDRPLagAll p g f n (ffDRPTrain p g o xs) = ffDRPTrainPair (ffDRPZeroPad n xs) xs := by
    unfold ffDRPLagAll
    have hh := drp_all_lags_iter_pair p g f n (ffDRPTrain p g (n+o) xs) (ffDRPTrain p g o xs)
    rw [drp_all_lags_train_advance p g f n o xs] at hh
    rw [hh,← drp_all_lags_train_pad p g n o xs,ff_drp_train_pair]

theorem ff_drp_homometric_source_all_lags (p : N) (g : FFLateralSite) (f n : TreeN) (a b : R) :
    ffDRPLagAll p g f n (ffDRPTrain p g o [a,b,-a]) =
        ffDRPLagAll p g f n (ffDRPTrain p g o [a,-b,-a]) := by
    have hnil (xs : List R) : ffDRPTrainPair xs [] = 𝟘 := by cases xs <;> rfl
    rw [ff_drp_lag_all_train,ff_drp_lag_all_train]
    cases n with
    | nil =>
        simp only [ffDRPZeroPad,ffDRPTrainPair,add_zero,neg_mul_neg]
    | cons k n =>
        cases k
        cases n with
        | nil =>
            simp only [ffDRPZeroPad,ffDRPTrainPair,add_zero,zero_mul,zero_add,mul_neg,neg_mul,neg_neg]
            rw [mul_comm b a,add_neg_cancel,neg_add_cancel]
        | cons k n =>
            cases k
            cases n with
            | nil => simp only [ffDRPZeroPad,ffDRPTrainPair,zero_mul,zero_add,add_zero]
            | cons k n =>
                cases k
                simp only [ffDRPZeroPad,ffDRPTrainPair,zero_mul,zero_add,hnil]

#print axioms LocalStar.Rootless.ff_drp_lag_all_bank
#print axioms LocalStar.Rootless.ff_drp_lag_all_invariant
#print axioms LocalStar.Rootless.ff_drp_lag_all_train
#print axioms LocalStar.Rootless.ff_drp_homometric_source_all_lags

def ffDRPHomometricSource (p : N) (g : FFLateralSite) (a b : R) : H p :=
    ffDRPTrain p g o [a,b,-a]

theorem ff_drp_homometric_load (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b : R) :
    ffDRPRun p g f drpN3 (ffDRPHomometricSource p g a b) =
        ffDRPState p g f (-a) (ffDRPNext g f b (ffDRPNext g f a 𝟘)) []
            [ffDRPEmit g f b (ffDRPNext g f a 𝟘),ffDRPEmit g f a 𝟘,𝟘] := by
    unfold ffDRPHomometricSource
    have hh := ff_drp_train_pure_load p g f hf [a,b,-a]
    change ffDRPRun p g f drpN3 (ffDRPTrain p g o [a,b,-a]) = _ at hh
    rw [hh]
    have h₀ : ffDRPNext g f 𝟘 𝟘 = 𝟘 := by simp only [ffDRPNext,zero_mul,add_zero]
    have h₁ : ffDRPEmit g f 𝟘 𝟘 = 𝟘 := by simp only [ffDRPEmit,zero_mul,add_zero]
    dsimp only [ffDRPTerminal]
    rw [h₀,h₁]

theorem ff_drp_homometric_mouth (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b : R) :
    ffRecordAperture p g i1 (ffDRPRun p g f drpN3 (ffDRPHomometricSource p g a b)) =
        S p (-a) (X p g o) := by
    rw [ff_drp_homometric_load p g f hf,ff_drp_state_mouth_aperture p g f hf]

theorem ff_drp_homometric_read (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b : R) :
    B p (X p g i1) (ffDRPRun p g f drpN4 (ffDRPHomometricSource p g a b)) =
        ffDRPEmit g f (-a) (ffDRPNext g f b (ffDRPNext g f a 𝟘)) := by
    let x := ffDRPRun p g f drpN3 (ffDRPHomometricSource p g a b)
    change B p (X p g i1) (ffRecordMixedStep p g f x) = _
    unfold x
    rw [ff_drp_homometric_load p g f hf]
    let t := ffDRPNext g f b (ffDRPNext g f a 𝟘)
    let bs := [ffDRPEmit g f b (ffDRPNext g f a 𝟘),ffDRPEmit g f a 𝟘,𝟘]
    have he : ffDRPState p g f (-a) t [] bs = ffDRPState p g f (-a) t [𝟘] bs := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    change B p (X p g i1) (ffRecordMixedStep p g f (ffDRPState p g f (-a) t [] bs)) = _
    rw [he,ff_drp_fixed_readout p g f hf]

def ffDRPHomometricA (g : FFLateralSite) (f : TreeN) : R :=
    omegaRealTwo*(omegaRealTwo*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f))

def ffDRPHomometricB (g : FFLateralSite) (f : TreeN) : R :=
    -(ffRecordSelfAmplitude g f*(𝟙+ffDRPHomometricA g f))

theorem ff_drp_homometric_cancel (g : FFLateralSite) (f : TreeN) :
    let a := ffDRPHomometricA g f
    let b := ffDRPHomometricB g f
    ffDRPEmit g f (-a) (ffDRPNext g f b (ffDRPNext g f a 𝟘)) = 𝟘 := by
    dsimp only
    let a := ffDRPHomometricA g f
    let c := ffRecordSelfAmplitude g f
    let w := omegaRealTwo
    let d := omegaRealTwo*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f)
    have h : ffDRPNext g f (-(c*(𝟙+a))) (ffDRPNext g f a 𝟘) = w*c := by
        unfold ffDRPNext
        rw [zero_mul,add_zero]
        change (-(c*(𝟙+a)))*(-w)+(a*(-w))*c = _
        rw [neg_mul_neg,mul_neg,neg_mul]
        have he : a*w*c = c*a*w := by simp only [mul_assoc,mul_comm]
        rw [he,left_distrib,mul_one,right_distrib,add_assoc,add_neg_cancel,add_zero,mul_comm]
    have hh : ffDRPNext g f (ffDRPHomometricB g f) (ffDRPNext g f a 𝟘) = w*c := h
    change ffDRPEmit g f (-a) (ffDRPNext g f (ffDRPHomometricB g f) (ffDRPNext g f a 𝟘)) = _
    rw [hh]
    change (-a)*c + (w*c)*d = _
    rw [neg_mul]
    change -(w*d*c) + w*c*d = _
    rw [mul_assoc w d c,mul_comm d c,← mul_assoc,neg_add_cancel]

theorem ff_drp_homometric_read_difference (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b : R) :
    B p (X p g i1) (ffDRPRun p g f drpN4 (ffDRPHomometricSource p g a (-b))) =
        B p (X p g i1) (ffDRPRun p g f drpN4 (ffDRPHomometricSource p g a b)) +
        ffDRPHomometricA g f * (omegaRealTwo*b) := by
    rw [ff_drp_homometric_read p g f hf,ff_drp_homometric_read p g f hf]
    let t := ffDRPNext g f a 𝟘
    let w := omegaRealTwo
    let d := omegaRealTwo*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f)
    let c := ffRecordSelfAmplitude g f
    change (-a)*c + (((-b)*(-w)+t*c)*d) =
        ((-a)*c + ((b*(-w)+t*c)*d)) + (w*d)*(w*b)
    rw [neg_mul_neg,mul_neg,right_distrib,right_distrib,add_assoc]
    have h₁ : (w*d)*(w*b) = (𝟙+𝟙)*(b*w*d) := by
        change (w*d)*(w*b) = w*(b*w*d)
        simp only [mul_assoc,mul_comm,mul_left_comm]
    rw [h₁,right_distrib,one_mul,neg_mul]
    rw [neg_mul (b*w) d]
    apply congrArg (fun x : R => -(a*c) + x)
    let q := b*w*d
    let v := t*c*d
    change q+v = (-q+v)+(q+q)
    rw [add_assoc,← add_assoc v,add_comm v q,← add_assoc (-q),← add_assoc (-q) q v,neg_add_cancel,zero_add,add_comm]

theorem ff_drp_homometric_quiet_bright (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    let a := ffDRPHomometricA g f
    let b := ffDRPHomometricB g f
    B p (X p g i1) (ffDRPRun p g f drpN4 (ffDRPHomometricSource p g a b)) = 𝟘 ∧
    B p (X p g i1) (ffDRPRun p g f drpN4 (ffDRPHomometricSource p g a (-b))) =
        a*(omegaRealTwo*b) := by
    dsimp only
    have h₀ : B p (X p g i1)
        (ffDRPRun p g f drpN4 (ffDRPHomometricSource p g (ffDRPHomometricA g f) (ffDRPHomometricB g f))) = 𝟘 := by
        rw [ff_drp_homometric_read p g f hf]
        exact ff_drp_homometric_cancel g f
    refine ⟨h₀,?_⟩
    rw [ff_drp_homometric_read_difference p g f hf,h₀,zero_add]

theorem ff_drp_homometric_no_lag_predictor (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f)
    (hn : ffDRPHomometricA g f * (omegaRealTwo * ffDRPHomometricB g f) ≠ 𝟘)
    (predict : (TreeN → R) → R) :
    ¬ (∀ a b : R, predict (fun n => ffDRPLagAll p g f n (ffDRPHomometricSource p g a b)) =
        B p (X p g i1) (ffDRPRun p g f drpN4 (ffDRPHomometricSource p g a b))) := by
    intro h
    let a := ffDRPHomometricA g f
    let b := ffDRPHomometricB g f
    have he : (fun n => ffDRPLagAll p g f n (ffDRPHomometricSource p g a b)) =
        (fun n => ffDRPLagAll p g f n (ffDRPHomometricSource p g a (-b))) := by
        funext n
        exact ff_drp_homometric_source_all_lags p g f n a b
    have hq := ff_drp_homometric_quiet_bright p g f hf
    dsimp only at hq
    have h₀ := h a b
    have h₁ := h a (-b)
    rw [he,h₁,hq.1,hq.2] at h₀
    exact hn h₀

private theorem drp_hom_ofQ_nz (x : QStar) (h : x ≠ 𝟘) : ofQ x ≠ 𝟘 := by
    intro he
    exact h (TreeR.ofQ_injective he)

set_option maxRecDepth 8192 in
theorem ff_drp_homometric_binary_contrast_nonzero (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    ffDRPHomometricA g i1 * (omegaRealTwo * ffDRPHomometricB g i1) ≠ 𝟘 := by
    let a := ffDRPHomometricA g i1
    let c := ffRecordSelfAmplitude g i1
    let w := omegaRealTwo
    let q := (𝟙 + -ffRecordAngle g i1)*ffRecordAngle g i1
    have hc : c = ofQ ffDRPCQ := (ff_drp_binary_ternary_coeffs g hg).1
    have hd : w*q = ofQ ffDRPDQ := (ff_drp_binary_ternary_coeffs g hg).2
    have hw : w ≠ 𝟘 := by
        have h : w = ofQ (𝟙+𝟙 : QStar) := (ofQ_add _ _).symm
        rw [h]
        exact drp_hom_ofQ_nz _ (of_decide_eq_false (inst := decEqK _ _) rfl)
    have hcn : c ≠ 𝟘 := by
        rw [hc]
        exact drp_hom_ofQ_nz _ (of_decide_eq_false (inst := decEqK _ _) rfl)
    have hdn : w*q ≠ 𝟘 := by
        rw [hd]
        exact drp_hom_ofQ_nz _ (of_decide_eq_false (inst := decEqK _ _) rfl)
    have ha : a ≠ 𝟘 := TreeR.mul_ne_zero' hw hdn
    have hq : (𝟘 : R) ≤ q := by
        have hh := omegaHaarCompletion_energy_nonneg p (ffRecordTransverse p g i1)
        have hf : TreeN.PathLE g.arity i1 := hg ▸ TreeN.zero_le i1
        rw [ff_record_foreign_transverse_energy p g i1 hf] at hh
        exact hh
    have two_nonneg (z : R) (hz : 𝟘 ≤ z) : 𝟘 ≤ w*z := by
        have hh := TreeR.add_le_add hz hz
        rw [zero_add] at hh
        change (𝟘 : R) ≤ (𝟙+𝟙)*z
        rw [right_distrib,one_mul]
        exact hh
    have ha₀ : (𝟘 : R) ≤ a := two_nonneg _ (two_nonneg _ hq)
    have hs : (𝟙 : R)+a ≠ 𝟘 := by
        intro h
        have hh := TreeR.add_le_add_left (𝟙 : R) ha₀
        rw [add_zero,h] at hh
        exact TreeR.not_lt_of_le hh TreeR.zero_lt_one
    have hb : ffDRPHomometricB g i1 ≠ 𝟘 := by
        intro he
        change -(c*(𝟙+a)) = 𝟘 at he
        have hh := congrArg (fun y : R => -y) he
        rw [neg_neg,neg_zero] at hh
        exact TreeR.mul_ne_zero' hcn hs hh
    exact TreeR.mul_ne_zero' ha (TreeR.mul_ne_zero' hw hb)

theorem ff_drp_homometric_binary_no_lag_predictor (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (predict : (TreeN → R) → R) :
    ¬ (∀ a b : R, predict (fun n => ffDRPLagAll p g i1 n (ffDRPHomometricSource p g a b)) =
        B p (X p g i1) (ffDRPRun p g i1 drpN4 (ffDRPHomometricSource p g a b))) :=
    ff_drp_homometric_no_lag_predictor p g i1 (hg ▸ TreeN.zero_le i1)
        (ff_drp_homometric_binary_contrast_nonzero p g hg) predict

#print axioms LocalStar.Rootless.ff_drp_homometric_load
#print axioms LocalStar.Rootless.ff_drp_homometric_mouth
#print axioms LocalStar.Rootless.ff_drp_homometric_read
#print axioms LocalStar.Rootless.ff_drp_homometric_cancel
#print axioms LocalStar.Rootless.ff_drp_homometric_read_difference
#print axioms LocalStar.Rootless.ff_drp_homometric_quiet_bright
#print axioms LocalStar.Rootless.ff_drp_homometric_no_lag_predictor
#print axioms LocalStar.Rootless.ff_drp_homometric_binary_contrast_nonzero
#print axioms LocalStar.Rootless.ff_drp_homometric_binary_no_lag_predictor
end LocalStar.Rootless

