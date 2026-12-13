import Phase3_0185.GenesisDRPPhasePreparation
import Phase3_0183.GenesisDRPStationaryPort
import Phase3_0178.GenesisRecordAperture
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN2" => TreeN.two
local notation "drpN3" => (TreeN.succ TreeN.two)
local notation "drpN4" => (TreeN.succ (TreeN.succ TreeN.two))
local notation "drpN5" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
local notation "drpN6" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
local notation "drpN7" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))
local notation "drpN8" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))
local notation "drpN9" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))
local notation "drpN10" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "drpN12" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))
local notation "drpN16" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))
local notation "drpN20" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))
local notation "drpN21" => (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) + TreeN.one)
local notation "drpN42" => (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) + TreeN.one))
local notation "drpN63" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + TreeN.one) + TreeN.one) + TreeN.one)
local notation "drpN72" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))
local notation "drpN144" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))
local notation "drpN256" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))
local notation "drpN400" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + TreeN.one)))))
local notation "drpN441" => (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + TreeN.one) + TreeN.one) + TreeN.one))) + TreeN.one)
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

def ffDRPTrainPair : List R → List R → R
    | a :: xs, b :: ys => a*b + ffDRPTrainPair xs ys
    | _, _ => 𝟘

private theorem drp_five_basis_pair_before (p : N) (g : FFLateralSite) (k j : TreeN)
    (hk : TreeN.PathLT k j) (xs : List R) :
    B p (Y p g k) (ffDRPTrain p g j xs) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
        have hj : k ≠ j := fun he => (TreeN.lt_irrefl k) (he ▸ hk)
        have h₀ : B p (Y p g k) (Y p g j) = 𝟘 :=
            (ff_buffer_arm_gram p g.node g.arity g.inlet).2 k j hj
        rw [ffDRPTrain,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            h₀,ih (s j) (TreeN.lt_trans hk (TreeN.lt_succ_self j)),mul_zero,zero_add]

theorem ff_drp_train_pair (p : N) (g : FFLateralSite) (j : TreeN) (xs ys : List R) :
    B p (ffDRPTrain p g j xs) (ffDRPTrain p g j ys) = ffDRPTrainPair xs ys := by
    induction xs generalizing j ys with
    | nil => exact omegaHaarCompletion_pair_zero_left p _
    | cons a xs ih =>
        cases ys with
        | nil => exact omegaHaarCompletion_pair_zero_right p _
        | cons b ys =>
            have h₀ : B p (Y p g j) (Y p g j) = 𝟙 :=
                (ff_buffer_arm_gram p g.node g.arity g.inlet).1 j
            have h₁ := drp_five_basis_pair_before p g j (s j) (TreeN.lt_succ_self j) ys
            have h₂ : B p (ffDRPTrain p g (s j) xs) (Y p g j) = 𝟘 := by
                rw [omegaHaarCompletion_pair_comm]
                exact drp_five_basis_pair_before p g j (s j) (TreeN.lt_succ_self j) xs
            rw [ffDRPTrain,ffDRPTrain,ffDRPTrainPair]
            simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
                h₀,h₁,h₂,ih (s j) ys,mul_one,mul_zero,zero_add,add_zero]
            rw [mul_comm b a]

theorem ff_drp_five_neutral_prefix (g : FFLateralSite) (f : TreeN) (b : R) :
    ffDRPNext g f (-(b*ffRecordSelfAmplitude g f)) (ffDRPNext g f b 𝟘) = 𝟘 := by
    unfold ffDRPNext
    rw [zero_mul,add_zero,neg_mul]
    rw [mul_assoc,mul_comm (ffRecordSelfAmplitude g f) (-omegaRealTwo),← mul_assoc,neg_add_cancel]

theorem ff_drp_five_opposite_phase (g : FFLateralSite) (f : TreeN) (u v : R) :
    ffDRPNext g f (-v) (ffDRPNext g f (-u) 𝟘) =
        -(ffDRPNext g f v (ffDRPNext g f u 𝟘)) := by
    simp only [ffDRPNext,zero_mul,add_zero,neg_mul,neg_add]

theorem ff_drp_train_pure_load (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) :
    ffDRPRun p g f (LocalStar.countL xs) (ffDRPTrain p g o xs) =
        let r := ffDRPTerminal g f 𝟘 𝟘 xs []
        ffDRPState p g f r.1 r.2.1 [] r.2.2 := by
    have hh := ff_drp_run_train p g f hf 𝟘 𝟘 xs []
    simp only [ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] at hh
    exact hh

theorem ff_drp_five_history (g : FFLateralSite) (f : TreeN) (b u v k : R) :
    let a := -(b*ffRecordSelfAmplitude g f)
    let t := ffDRPNext g f b 𝟘
    let m := ffDRPNext g f u 𝟘
    ffDRPTerminal g f 𝟘 𝟘 [b,a,u,v,k] [] =
        (k,ffDRPNext g f v m,
          [ffDRPEmit g f v m,ffDRPEmit g f u 𝟘,ffDRPEmit g f a t,ffDRPEmit g f b 𝟘,𝟘]) := by
    dsimp only [ffDRPTerminal]
    have hn : ffDRPNext g f 𝟘 𝟘 = 𝟘 := by simp only [ffDRPNext,zero_mul,add_zero]
    have he : ffDRPEmit g f 𝟘 𝟘 = 𝟘 := by simp only [ffDRPEmit,zero_mul,add_zero]
    rw [hn,he,ff_drp_five_neutral_prefix]

theorem ff_drp_five_read (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b u v k : R) :
    B p (X p g i1)
        (ffDRPRun p g f drpN6 (ffDRPTrain p g o [b,-(b*ffRecordSelfAmplitude g f),u,v,k])) =
        ffDRPEmit g f k (ffDRPNext g f v (ffDRPNext g f u 𝟘)) := by
    let xs := [b,-(b*ffRecordSelfAmplitude g f),u,v,k]
    change B p (X p g i1)
        (ffRecordMixedStep p g f (ffDRPRun p g f (LocalStar.countL xs) (ffDRPTrain p g o xs))) = _
    rw [ff_drp_train_pure_load p g f hf]
    unfold xs
    rw [ff_drp_five_history]
    dsimp only
    let t := ffDRPNext g f v (ffDRPNext g f u 𝟘)
    let bs := [ffDRPEmit g f v (ffDRPNext g f u 𝟘),ffDRPEmit g f u 𝟘,
        ffDRPEmit g f (-(b*ffRecordSelfAmplitude g f)) (ffDRPNext g f b 𝟘),ffDRPEmit g f b 𝟘,𝟘]
    have he : ffDRPState p g f k t [] bs = ffDRPState p g f k t [𝟘] bs := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    change B p (X p g i1) (ffRecordMixedStep p g f (ffDRPState p g f k t [] bs)) = _
    rw [he,ff_drp_fixed_readout p g f hf]

theorem ff_drp_five_quiet_contrast (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b u v k : R)
    (hq : ffDRPEmit g f k (ffDRPNext g f v (ffDRPNext g f u 𝟘)) = 𝟘) :
    B p (X p g i1)
        (ffDRPRun p g f drpN6 (ffDRPTrain p g o [b,-(b*ffRecordSelfAmplitude g f),u,v,k])) = 𝟘 ∧
    B p (X p g i1)
        (ffDRPRun p g f drpN6 (ffDRPTrain p g o [b,-(b*ffRecordSelfAmplitude g f),-u,-v,k])) =
        omegaRealTwo*(k*ffRecordSelfAmplitude g f) := by
    rw [ff_drp_five_read p g f hf,ff_drp_five_read p g f hf,hq,ff_drp_five_opposite_phase]
    let t := ffDRPNext g f v (ffDRPNext g f u 𝟘)
    let c := ffRecordSelfAmplitude g f
    let d := omegaRealTwo * ((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f)
    change k*c+t*d=𝟘 at hq
    have hh := congrArg (fun x : R => x + -(t*d)) hq
    simp only [add_assoc,add_neg_cancel,add_zero,zero_add] at hh
    constructor
    · rfl
    · change k*c + (-t)*d = _
      rw [neg_mul,← hh]
      change k*c + k*c = (𝟙+𝟙)*(k*c)
      rw [right_distrib,one_mul]

private theorem drp_five_bank_fixed (p : N) (g : FFLateralSite) (n j : TreeN)
    (hj : TreeN.PathLE n (s j)) (bs : List R) :
    P p (ffTailArm g.node g.arity g.out n) (ffDRPBank p g j bs) = ffDRPBank p g j bs := by
    induction bs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons b bs ih =>
        rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            ff_record_tail_contains_age p g n (s j) hj,
            ih (s j) (TreeN.le_trans hj (TreeN.le_of_lt (TreeN.lt_succ_self _)))]

theorem ff_drp_state_mouth_aperture (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) (bs : List R) :
    ffRecordAperture p g i1 (ffDRPState p g f a t [] bs) = S p a (X p g o) := by
    let u := A p (S p a (X p g o)) (S p t (ffRecordTransverse p g f))
    let v := ffDRPBank p g o bs
    let c := ffBufferRead g.node g.arity g.out
    let d := ffTailArm g.node g.arity g.out i1
    have hu : P p c u = S p a (X p g o) := by
        unfold u c
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale]
        have h₀ : P p (ffBufferRead g.node g.arity g.out) (X p g o) = X p g o :=
            ff_buffer_read_same p g.node g.arity g.out o
        rw [h₀,ff_record_foreign_transverse_dark p g f hf,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero]
    have hud : P p d u = Z p := by
        have hn := omegaHaarCompletion_reminimize_nested_down p d c
            (ff_record_aperture_cuts_nested g i1) u
        rw [← hn,hu,omegaHaarCompletion_reminimize_scale]
        have h := ff_record_tail_before_age_dark p g i1 o (TreeN.lt_succ_self _)
        change P p d (X p g o) = Z p at h
        rw [h,omegaHaarCompletion_scale_zeroVector]
    have hvd : P p d v = v := drp_five_bank_fixed p g i1 o (TreeN.le_refl _) bs
    have hv : P p c v = v := by
        have h := omegaHaarCompletion_reminimize_nested_up p d c (ff_record_aperture_cuts_nested g i1) v
        rw [hvd] at h
        exact h
    have hs : ffDRPState p g f a t [] bs = A p u v := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_zero_add,u,v]
    rw [hs]
    change omegaHaarCompletion_difference p (P p c (A p u v)) (P p d (A p u v)) = _
    rw [omegaHaarCompletion_reminimize_add p c u v,omegaHaarCompletion_reminimize_add p d u v,hu,hud,hv,hvd,
        omegaHaarCompletion_zero_add]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem ff_drp_five_aperture (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b u v k : R) :
    ffRecordAperture p g i1
        (ffDRPRun p g f drpN5 (ffDRPTrain p g o [b,-(b*ffRecordSelfAmplitude g f),u,v,k])) =
        S p k (X p g o) := by
    let xs := [b,-(b*ffRecordSelfAmplitude g f),u,v,k]
    change ffRecordAperture p g i1 (ffDRPRun p g f (LocalStar.countL xs) (ffDRPTrain p g o xs)) = _
    rw [ff_drp_train_pure_load p g f hf]
    unfold xs
    rw [ff_drp_five_history]
    exact ff_drp_state_mouth_aperture p g f hf _ _ _

private def drpFiveQ (n : TreeN) : QStar := natCast n
def ffDRPFiveNat (n : TreeN) : R := ofQ (drpFiveQ n)

private theorem drpFiveQ_add (m n : TreeN) :
    drpFiveQ (m+n) = drpFiveQ m + drpFiveQ n := by
    unfold drpFiveQ
    rw [natCast_add]

private theorem drpFiveQ_mul (m n : TreeN) :
    drpFiveQ (m*n) = drpFiveQ m * drpFiveQ n := by
    unfold drpFiveQ
    rw [natCast_mul]

private theorem drpFive_mem_factor (g : FFLateralSite) (h : g.arity = o) :
    ffRecordSelfAmplitude g i1 = ofQ (-(drpFiveQ drpN3 * eps (K := QStar) i2)) := by
    exact (ff_drp_binary_ternary_coeffs g h).1.trans
        (congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl))

set_option maxRecDepth 8192 in
private theorem drpFive_transfer_factor :
    ffDRPDQ = drpFiveQ drpN7 * eps (K := QStar) (s (s (s i2))) := by
    let i3 := s i2
    let i5 := s (s i3)
    let e := eps (K := QStar) i3
    have hh : 𝟙 + -e = drpFiveQ drpN7 * e := of_decide_eq_true (inst := decEqK _ _) rfl
    change (𝟙+𝟙)*((𝟙 + -e)*e) = drpFiveQ drpN7 * eps i5
    rw [hh]
    have hm : (𝟙+𝟙)*((drpFiveQ drpN7 * e)*e) = drpFiveQ drpN7*((𝟙+𝟙)*(e*e)) := by
        simp only [mul_assoc,mul_comm]
    have h6 : e*e = eps (K := QStar) (s i5) := (eps_add i3 i3).symm
    rw [hm,h6,right_distrib,one_mul,eps_succ_add]

private theorem drpFive_mem_product (g : FFLateralSite) (h : g.arity = o) (n : TreeN) :
    ffDRPFiveNat (drpN4*n) * ffRecordSelfAmplitude g i1 = -ffDRPFiveNat (drpN3*n) := by
    unfold ffDRPFiveNat
    rw [drpFive_mem_factor g h,← ofQ_neg,← ofQ_mul,mul_neg,
        drpFiveQ_mul drpN4 n,drpFiveQ_mul drpN3 n]
    apply congrArg ofQ
    apply congrArg (fun x : QStar => -x)
    have hc : drpFiveQ drpN4 * eps (K := QStar) i2 = 𝟙 := natCast_twoPow_mul_eps i2
    calc
        drpFiveQ drpN4 * drpFiveQ n * (drpFiveQ drpN3 * eps i2) =
            (drpFiveQ drpN3 * drpFiveQ n) * (drpFiveQ drpN4 * eps i2) := by
                simp only [mul_assoc,mul_comm,mul_left_comm]
        _ = drpFiveQ drpN3 * drpFiveQ n := by rw [hc,mul_one]

private theorem drpFive_nat_add (m n : TreeN) :
    ffDRPFiveNat (m+n) = ffDRPFiveNat m + ffDRPFiveNat n := by
    unfold ffDRPFiveNat
    rw [← ofQ_add,drpFiveQ_add]

private theorem drpFive_nat_mul (m n : TreeN) :
    ffDRPFiveNat (m*n) = ffDRPFiveNat m * ffDRPFiveNat n := by
    unfold ffDRPFiveNat
    rw [← ofQ_mul,drpFiveQ_mul]

private theorem drpFive_two : omegaRealTwo = ffDRPFiveNat drpN2 := by
    change ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar) = _
    rw [← ofQ_add]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
set_option maxRecDepth 8192 in
theorem ff_drp_five_binary_orthogonal (p : N) (g : FFLateralSite) :
    B p (ffDRPTrain p g o [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,-ffDRPFiveNat drpN20,ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21])
        (ffDRPTrain p g o [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,ffDRPFiveNat drpN20,-ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21]) = 𝟘 := by
    rw [ff_drp_train_pair]
    simp only [ffDRPTrainPair,add_zero,mul_neg,neg_mul,neg_neg]
    rw [← drpFive_nat_mul drpN16 drpN16,← drpFive_nat_mul drpN12 drpN12,← drpFive_nat_mul drpN20 drpN20,← drpFive_nat_mul drpN21 drpN21]
    change ffDRPFiveNat drpN256 + (ffDRPFiveNat drpN144 + (-ffDRPFiveNat drpN400 +
        (-ffDRPFiveNat drpN441+ffDRPFiveNat drpN441))) = 𝟘
    rw [neg_add_cancel,add_zero,← add_assoc,← drpFive_nat_add,show ffDRPFiveNat drpN400 = ffDRPFiveNat (drpN256+drpN144) from rfl,add_neg_cancel]

private theorem drpFive_binary_memory (g : FFLateralSite) (h : g.arity = o) :
    ffDRPNext g i1 (ffDRPFiveNat drpN21) (ffDRPNext g i1 (-ffDRPFiveNat drpN20) 𝟘) =
        -ffDRPFiveNat drpN72 := by
    unfold ffDRPNext
    rw [zero_mul,add_zero,drpFive_two,neg_mul_neg,mul_neg,← drpFive_nat_mul drpN21 drpN2,
        ← drpFive_nat_mul drpN20 drpN2]
    change -ffDRPFiveNat drpN42 + ffDRPFiveNat (drpN4*drpN10) * ffRecordSelfAmplitude g i1 = _
    rw [drpFive_mem_product g h,← neg_add,← drpFive_nat_add]; rfl

private theorem drpFive_binary_quiet (g : FFLateralSite) (h : g.arity = o) :
    ffDRPEmit g i1 (-ffDRPFiveNat drpN21)
        (ffDRPNext g i1 (ffDRPFiveNat drpN21) (ffDRPNext g i1 (-ffDRPFiveNat drpN20) 𝟘)) = 𝟘 := by
    rw [drpFive_binary_memory g h]
    unfold ffDRPEmit ffDRPFiveNat
    have hc := (ff_drp_binary_ternary_coeffs g h).2
    change omegaRealTwo * ((𝟙 + -ffRecordAngle g i1) * ffRecordAngle g i1) = ofQ ffDRPDQ at hc
    rw [hc,drpFive_mem_factor g h,drpFive_transfer_factor,ofQ_neg,neg_mul_neg,neg_mul,← ofQ_mul,← ofQ_mul]
    have h21 : drpFiveQ drpN21*(drpFiveQ drpN3*eps (K := QStar) i2) = drpFiveQ drpN63*eps (K := QStar) i2 := by
        rw [← mul_assoc,← drpFiveQ_mul]; rfl
    have h72 : drpFiveQ drpN72*(drpFiveQ drpN7*eps (K := QStar) (s (s (s i2)))) = drpFiveQ drpN63*eps (K := QStar) i2 := by
        have hn : drpFiveQ drpN72 = drpFiveQ drpN9 * natCast (K := QStar) (twoPow (s i2)) := drpFiveQ_mul drpN9 drpN8
        rw [hn,show eps (K := QStar) (s (s (s i2))) = eps ((s i2)+i2) from rfl]
        have hr : drpFiveQ drpN9 * natCast (K := QStar) (twoPow (s i2)) *
                (drpFiveQ drpN7 * eps (K := QStar) ((s i2)+i2)) =
                (drpFiveQ drpN9 * drpFiveQ drpN7) *
                    (natCast (K := QStar) (twoPow (s i2))*eps (K := QStar) ((s i2)+i2)) := by
            simp only [mul_assoc,mul_comm,mul_left_comm]
        rw [hr,← drpFiveQ_mul,show (s i2)+i2 = i2+(s i2) from TreeN.add_comm _ _,natCast_twoPow_mul_eps_add]; rfl
    rw [h21,h72,add_neg_cancel]

theorem ff_drp_five_binary_read (p : N) (g : FFLateralSite) (h : g.arity = o) :
    B p (X p g i1)
        (ffDRPRun p g i1 drpN6 (ffDRPTrain p g o [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,-ffDRPFiveNat drpN20,ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21])) = 𝟘 ∧
    B p (X p g i1)
        (ffDRPRun p g i1 drpN6 (ffDRPTrain p g o [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,ffDRPFiveNat drpN20,-ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21])) =
        ofQ (drpFiveQ drpN63 * eps (K := QStar) i1) := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    have hh := ff_drp_five_quiet_contrast p g i1 hf (ffDRPFiveNat drpN16)
        (-ffDRPFiveNat drpN20) (ffDRPFiveNat drpN21) (-ffDRPFiveNat drpN21) (drpFive_binary_quiet g h)
    have h12 : ffDRPFiveNat drpN16 * ffRecordSelfAmplitude g i1 = -ffDRPFiveNat drpN12 := drpFive_mem_product g h drpN4
    rw [h12,neg_neg,neg_neg] at hh
    have hv : omegaRealTwo * (-ffDRPFiveNat drpN21 * ffRecordSelfAmplitude g i1) =
            ofQ (drpFiveQ drpN63 * eps (K := QStar) i1) := by
        unfold ffDRPFiveNat
        rw [drpFive_mem_factor g h,ofQ_neg,neg_mul_neg,← ofQ_mul,← mul_assoc,← drpFiveQ_mul drpN21 drpN3]
        change (𝟙+𝟙)*ofQ (drpFiveQ drpN63*eps (K := QStar) i2) = _
        rw [right_distrib,one_mul,← ofQ_add,← left_distrib,eps_succ_add]
    rw [hv] at hh
    exact hh

theorem ff_drp_five_binary_apertures (p : N) (g : FFLateralSite) (h : g.arity = o) :
    ffRecordAperture p g i1
        (ffDRPRun p g i1 drpN5 (ffDRPTrain p g o [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,-ffDRPFiveNat drpN20,ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21])) =
        S p (-ffDRPFiveNat drpN21) (X p g o) ∧
    ffRecordAperture p g i1
        (ffDRPRun p g i1 drpN5 (ffDRPTrain p g o [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,ffDRPFiveNat drpN20,-ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21])) =
        S p (-ffDRPFiveNat drpN21) (X p g o) := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    have h12 : ffDRPFiveNat drpN16 * ffRecordSelfAmplitude g i1 = -ffDRPFiveNat drpN12 := drpFive_mem_product g h drpN4
    have h₀ := ff_drp_five_aperture p g i1 hf (ffDRPFiveNat drpN16) (-ffDRPFiveNat drpN20) (ffDRPFiveNat drpN21) (-ffDRPFiveNat drpN21)
    have h₁ := ff_drp_five_aperture p g i1 hf (ffDRPFiveNat drpN16) (ffDRPFiveNat drpN20) (-ffDRPFiveNat drpN21) (-ffDRPFiveNat drpN21)
    rw [h12,neg_neg] at h₀ h₁
    exact ⟨h₀,h₁⟩

theorem ff_drp_five_packet_keeps_signed_amplitude (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) (x : H p) :
    B p (X p g (s n)) (cnnaMemory_iter p (ffRecordMixedStep p g f) n x) = B p (X p g i1) x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (X p g (s (s n)))
            (ffRecordMixedStep p g f (cnnaMemory_iter p (ffRecordMixedStep p g f) n x)) = _
        rw [← ff_record_mixed_passes_tail p g f hf n]
        unfold ffRecordMixedStep
        rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]
        exact ih

theorem ff_drp_train_dark_at_outcut (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    P p (ffBufferRead g.node g.arity g.out) (ffDRPTrain p g j xs) = Z p := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons a xs ih =>
        rw [ffDRPTrain,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale]
        have h : P p (ffBufferRead g.node g.arity g.out) (Y p g j) = Z p :=
            ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate j
        rw [h,ih,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem ff_drp_five_binary_followup (p : N) (g : FFLateralSite) (h : g.arity = o) (n : TreeN) :
    let a := ffDRPRun p g i1 drpN6 (ffDRPTrain p g o
        [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,-ffDRPFiveNat drpN20,ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21])
    let b := ffDRPRun p g i1 drpN6 (ffDRPTrain p g o
        [ffDRPFiveNat drpN16,ffDRPFiveNat drpN12,ffDRPFiveNat drpN20,-ffDRPFiveNat drpN21,-ffDRPFiveNat drpN21])
    B p (X p g (s n)) (cnnaMemory_iter p (ffRecordMixedStep p g i1) n a) = 𝟘 ∧
    B p (X p g (s n)) (cnnaMemory_iter p (ffRecordMixedStep p g i1) n b) =
        ofQ (drpFiveQ drpN63 * eps (K := QStar) i1) := by
    dsimp only
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    rw [ff_drp_five_packet_keeps_signed_amplitude p g i1 hf,ff_drp_five_packet_keeps_signed_amplitude p g i1 hf]
    exact ff_drp_five_binary_read p g h

#print axioms LocalStar.Rootless.ff_drp_train_pair
#print axioms LocalStar.Rootless.ff_drp_five_neutral_prefix
#print axioms LocalStar.Rootless.ff_drp_five_opposite_phase
#print axioms LocalStar.Rootless.ff_drp_train_pure_load
#print axioms LocalStar.Rootless.ff_drp_five_history
#print axioms LocalStar.Rootless.ff_drp_five_read
#print axioms LocalStar.Rootless.ff_drp_five_quiet_contrast
#print axioms LocalStar.Rootless.ff_drp_state_mouth_aperture
#print axioms LocalStar.Rootless.ff_drp_five_aperture
#print axioms LocalStar.Rootless.ff_drp_five_binary_orthogonal
#print axioms LocalStar.Rootless.ff_drp_five_binary_read
#print axioms LocalStar.Rootless.ff_drp_five_binary_apertures
#print axioms LocalStar.Rootless.ff_drp_five_packet_keeps_signed_amplitude
#print axioms LocalStar.Rootless.ff_drp_train_dark_at_outcut
#print axioms LocalStar.Rootless.ff_drp_five_binary_followup
end LocalStar.Rootless
