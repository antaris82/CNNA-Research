import Phase3_0186.GenesisDRPFixedLag
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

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
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "F" => ffBufferRead
local notation "J" => ffTailArm
local notation "W" => ffRecordAperture
local notation "C" => ffDRPState
local notation "G" => ffDRPBank
local notation "U" => ffRecordMixedStep
local notation "I" => cnnaMemory_iter

private theorem drp_window_add (p : N) (g : FFLateralSite) (k : TreeN) (x y : H p) :
    W p g k (A p x y) = A p (W p g k x) (W p g k y) := by
    unfold ffRecordAperture
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
    rw [neg_add,add_assoc,add_assoc,add_left_comm (B p z (P p (F g.node g.arity g.out) y))]

private theorem drp_window_scale (p : N) (g : FFLateralSite) (k : TreeN) (t : R) (x : H p) :
    W p g k (S p t x) = S p t (W p g k x) := by
    unfold ffRecordAperture
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    rw [left_distrib,mul_neg]

private theorem drp_window_step_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    U p g f (A p x y) = A p (U p g f x) (U p g f y) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (A p x y) =
      A p (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x)
        (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) y) from
      r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add]

private theorem drp_window_step_scale (p : N) (g : FFLateralSite) (f : TreeN) (t : R) (x : H p) :
    U p g f (S p t x) = S p t (U p g f x) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (S p t x) =
      S p t (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x) from
      r247_iter_scale p _ _ TreeN.one x t,ff_lateral_limit_scale]

theorem ff_drp_window_deep_bank_dark (p : N) (g : FFLateralSite) (k j : TreeN)
    (hj : TreeN.PathLE k (s j)) (bs : List R) : W p g k (G p g j bs) = Z p := by
    induction bs generalizing j with
    | nil =>
        unfold ffDRPBank ffRecordAperture
        rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    | cons b bs ih =>
        rw [ffDRPBank,drp_window_add,drp_window_scale,ff_record_aperture_after_exit p g k (s j) hj,
            ih (s j) (TreeN.le_trans hj (TreeN.le_of_lt (TreeN.lt_succ_self _))),
            omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

private theorem drp_window_reserve_split (p : N) (g : FFLateralSite) (f : TreeN)
    (t : R) (bs : List R) : C p g f 𝟘 t [] bs = A p (S p t (ffRecordTransverse p g f)) (G p g o bs) := by
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_window_coast_split (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) (t : R) (bs : List R) :
    I p (U p g f) n (C p g f 𝟘 t [] bs) =
        A p (S p t (I p (U p g f) n (ffRecordTransverse p g f))) (G p g n bs) := by
    induction n with
    | nil => exact drp_window_reserve_split p g f t bs
    | cons u n ih =>
        cases u
        change U p g f (I p (U p g f) n (C p g f 𝟘 t [] bs)) = _
        rw [ih,drp_window_step_add,drp_window_step_scale,ff_drp_bank_advance p g f hf]
        rfl

def ffDRPWindowTemplate (p : N) (g : FFLateralSite) (f k : TreeN) : H p :=
    W p g (s k) (I p (U p g f) k (ffRecordTransverse p g f))

theorem ff_drp_window_mature (p : N) (g : FFLateralSite) (f k : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (bs : List R) :
    W p g (s k) (I p (U p g f) k (C p g f 𝟘 t [] bs)) =
      S p t (ffDRPWindowTemplate p g f k) := by
    rw [ff_drp_window_coast_split p g f hf,drp_window_add,drp_window_scale,
        ff_drp_window_deep_bank_dark p g (s k) k (TreeN.le_refl _) bs,omegaHaarCompletion_add_zero]
    rfl

private theorem drp_window_iter_commute (p : N) (g : FFLateralSite) (f n : TreeN) (x : H p) :
    I p (U p g f) n (U p g f x) = U p g f (I p (U p g f) n x) := by
    induction n with
    | nil => rfl
    | cons u n ih =>
        cases u
        change U p g f (I p (U p g f) n (U p g f x)) = U p g f (U p g f (I p (U p g f) n x))
        rw [ih]

def ffDRPWindowDecay (g : FFLateralSite) (f : TreeN) : TreeN → R
    | [] => 𝟙
    | _ :: ns => ffRecordSelfAmplitude g f * ffDRPWindowDecay g f ns

theorem ff_drp_window_mature_after (p : N) (g : FFLateralSite) (f k n : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (bs : List R) :
    W p g (s k) (I p (U p g f) n (I p (U p g f) k (C p g f 𝟘 t [] bs))) =
      S p (t * ffDRPWindowDecay g f n) (ffDRPWindowTemplate p g f k) := by
    induction n generalizing t bs with
    | nil =>
        change W p g (s k) (I p (U p g f) k (C p g f 𝟘 t [] bs)) =
          S p (t * 𝟙) (ffDRPWindowTemplate p g f k)
        rw [mul_one,ff_drp_window_mature p g f k hf]
    | cons u n ih =>
        cases u
        change W p g (s k) (U p g f (I p (U p g f) n (I p (U p g f) k (C p g f 𝟘 t [] bs)))) =
          S p (t * (ffRecordSelfAmplitude g f * ffDRPWindowDecay g f n)) (ffDRPWindowTemplate p g f k)
        rw [← drp_window_iter_commute p g f n,← drp_window_iter_commute p g f k,
            ff_drp_lag_autonomous_coast p g f hf,ih,mul_assoc]

theorem ff_drp_window_mature_energy (p : N) (g : FFLateralSite) (f k n : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (bs : List R) :
    let y := W p g (s k) (I p (U p g f) n (I p (U p g f) k (C p g f 𝟘 t [] bs)))
    B p y y = ((t * ffDRPWindowDecay g f n) * (t * ffDRPWindowDecay g f n)) *
      B p (ffDRPWindowTemplate p g f k) (ffDRPWindowTemplate p g f k) := by
    dsimp only
    rw [ff_drp_window_mature_after p g f k n hf,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right]
    rw [mul_assoc (t * ffDRPWindowDecay g f n) (t * ffDRPWindowDecay g f n)]

theorem ff_drp_window_forgets_prior_bank (p : N) (g : FFLateralSite) (f k n : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (bs ds : List R) (read : H p → R) :
    read (W p g (s k) (I p (U p g f) n (I p (U p g f) k (C p g f 𝟘 t [] bs)))) =
    read (W p g (s k) (I p (U p g f) n (I p (U p g f) k (C p g f 𝟘 t [] ds)))) := by
    rw [ff_drp_window_mature_after p g f k n hf,ff_drp_window_mature_after p g f k n hf]

local notation "c[" g ", " f "]" => ffRecordSelfAmplitude g f
local notation "d[" g ", " f "]" => (omegaRealTwo * ((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f))

def ffDRPWindowGain (g : FFLateralSite) (f : TreeN) : R :=
    c[g,f]*c[g,f] + omegaRealTwo*d[g,f]

def ffDRPWindowPulse (g : FFLateralSite) (f : TreeN) : R :=
    (omegaRealTwo*c[g,f])*d[g,f]

private theorem drp_window_neutral (g : FFLateralSite) (f : TreeN) (a t : R) :
    ffDRPNext g f (-(a*c[g,f])) (ffDRPNext g f a t) = (t*c[g,f])*c[g,f] := by
    unfold ffDRPNext
    rw [neg_mul,right_distrib,mul_assoc a c[g,f] (-omegaRealTwo),
        mul_comm c[g,f] (-omegaRealTwo),← mul_assoc a (-omegaRealTwo),← add_assoc,neg_add_cancel,zero_add]

private theorem drp_window_mark (g : FFLateralSite) (f : TreeN) (a t : R) :
    ffDRPEmit g f (-(a*c[g,f])) (ffDRPNext g f a t) =
       -(a*ffDRPWindowGain g f) + (t*c[g,f])*d[g,f] := by
    unfold ffDRPEmit ffDRPNext ffDRPWindowGain
    rw [mul_neg,neg_mul,right_distrib,neg_mul,← add_assoc,← neg_add,
        mul_assoc a c[g,f],mul_assoc a omegaRealTwo,← left_distrib]

def ffDRPWindowSource (p : N) (g : FFLateralSite) (f : TreeN) (bright : Bool) : H p :=
    let a := if bright then -ffDRPWindowPulse g f else ffDRPWindowPulse g f
    ffDRPTrain p g o [-ffDRPWindowGain g f,a,-(a*c[g,f])]

def ffDRPWindowCommonReserve (g : FFLateralSite) (f : TreeN) : R :=
    let t := ffDRPNext g f (-ffDRPWindowGain g f) 𝟘
    (t*c[g,f])*c[g,f]

private theorem drp_window_loaded (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b a : R) :
    let t := ffDRPNext g f b 𝟘
    let e := ffDRPEmit g f (-(a*c[g,f])) (ffDRPNext g f a t)
    let bs := [ffDRPEmit g f a t,ffDRPEmit g f b 𝟘,ffDRPEmit g f 𝟘 𝟘]
    ffDRPRun p g f drpN4 (ffDRPTrain p g o [b,a,-(a*c[g,f])]) =
        C p g f 𝟘 ((t*c[g,f])*c[g,f]) [] (e :: bs) := by
    let xs := [b,a,-(a*c[g,f])]
    change U p g f (ffDRPRun p g f (LocalStar.countL xs) (ffDRPTrain p g o xs)) = _
    rw [ff_drp_train_pure_load p g f hf]
    have hn : ffDRPNext g f 𝟘 𝟘 = 𝟘 := by
        unfold ffDRPNext
        rw [zero_mul,zero_mul,zero_add]
    dsimp only [xs,ffDRPTerminal]
    rw [hn]
    have hp (m v : R) (bs : List R) : C p g f m v [] bs = C p g f m v [𝟘] bs := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    rw [hp,ff_drp_autonomous_round p g f hf,drp_window_neutral]

private theorem drp_window_cancel_base (g : FFLateralSite) (f : TreeN) :
    (ffDRPNext g f (-ffDRPWindowGain g f) 𝟘*c[g,f])*d[g,f] =
      ffDRPWindowPulse g f * ffDRPWindowGain g f := by
    unfold ffDRPNext ffDRPWindowPulse
    rw [zero_mul,add_zero,neg_mul,mul_neg,neg_neg,
        mul_comm (ffDRPWindowGain g f) omegaRealTwo,
        mul_assoc omegaRealTwo (ffDRPWindowGain g f),mul_comm (ffDRPWindowGain g f) c[g,f],
        ← mul_assoc omegaRealTwo, mul_assoc (omegaRealTwo*c[g,f]),mul_comm (ffDRPWindowGain g f) d[g,f],
        ← mul_assoc]

theorem ff_drp_window_generated_histories (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    ∃ bs ds : List R,
      ffDRPRun p g f drpN4 (ffDRPWindowSource p g f false) =
        C p g f 𝟘 (ffDRPWindowCommonReserve g f) [] (𝟘 :: bs) ∧
      ffDRPRun p g f drpN4 (ffDRPWindowSource p g f true) =
        C p g f 𝟘 (ffDRPWindowCommonReserve g f) []
          ((omegaRealTwo*(ffDRPWindowPulse g f*ffDRPWindowGain g f)) :: ds) := by
    let b := -ffDRPWindowGain g f
    let a := ffDRPWindowPulse g f
    let t := ffDRPNext g f b 𝟘
    refine ⟨[ffDRPEmit g f a t,ffDRPEmit g f b 𝟘,ffDRPEmit g f 𝟘 𝟘],
        [ffDRPEmit g f (-a) t,ffDRPEmit g f b 𝟘,ffDRPEmit g f 𝟘 𝟘], ?_,?_⟩
    · change ffDRPRun p g f drpN4 (ffDRPTrain p g o [b,a,-(a*c[g,f])]) =
        C p g f 𝟘 ((t*c[g,f])*c[g,f]) [] _
      rw [drp_window_loaded p g f hf,drp_window_mark]
      unfold a t b
      rw [drp_window_cancel_base,neg_add_cancel]
    · change ffDRPRun p g f drpN4 (ffDRPTrain p g o [b,-a,-((-a)*c[g,f])]) =
        C p g f 𝟘 ((t*c[g,f])*c[g,f]) [] _
      rw [drp_window_loaded p g f hf,drp_window_mark]
      unfold a t b
      rw [drp_window_cancel_base,neg_mul,neg_neg]
      change C p g f 𝟘 _ [] ((_+_) :: _) = C p g f 𝟘 _ [] (((𝟙+𝟙)*_) :: _)
      rw [right_distrib,one_mul]

theorem ff_drp_window_generated_forgetting (p : N) (g : FFLateralSite) (f k n : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    W p g (s k) (I p (U p g f) n (I p (U p g f) k (ffDRPRun p g f drpN4 (ffDRPWindowSource p g f false)))) =
    W p g (s k) (I p (U p g f) n (I p (U p g f) k (ffDRPRun p g f drpN4 (ffDRPWindowSource p g f true)))) := by
    obtain ⟨_,_,hq,hb⟩ := ff_drp_window_generated_histories p g f hf
    rw [hq,hb,ff_drp_window_mature_after p g f k n hf,ff_drp_window_mature_after p g f k n hf]

private theorem drp_window_bank_head (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t a : R) (bs : List R) :
    B p (X p g i1) (C p g f 𝟘 t [] (a :: bs)) = a := by
    have hz : B p (X p g i1) (ffRecordTransverse p g f) = 𝟘 := by
        have hx := ff_buffer_read_same p g.node g.arity g.out i1
        change P p (F g.node g.arity g.out) (X p g i1) = X p g i1 at hx
        rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,ff_record_foreign_transverse_dark p g f hf,
            omegaHaarCompletion_pair_zero_right]
    have he : G p g o [𝟙] = X p g i1 := by
        change A p (S p 𝟙 (X p g i1)) (Z p) = X p g i1
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
    rw [drp_window_reserve_split,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,hz,mul_zero,zero_add,← he,ff_drp_bank_pair]
    change 𝟙*a+𝟘 = a
    rw [one_mul,add_zero]

theorem ff_drp_window_generated_moving_record (p : N) (g : FFLateralSite) (f n : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    B p (X p g (s n)) (I p (U p g f) n (ffDRPRun p g f drpN4 (ffDRPWindowSource p g f false))) = 𝟘 ∧
    B p (X p g (s n)) (I p (U p g f) n (ffDRPRun p g f drpN4 (ffDRPWindowSource p g f true))) =
       omegaRealTwo*(ffDRPWindowPulse g f*ffDRPWindowGain g f) := by
    obtain ⟨_,_,hq,hb⟩ := ff_drp_window_generated_histories p g f hf
    rw [ff_drp_five_packet_keeps_signed_amplitude p g f hf,
        ff_drp_five_packet_keeps_signed_amplitude p g f hf,hq,hb,
        drp_window_bank_head p g f hf,drp_window_bank_head p g f hf]
    exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
theorem ff_drp_window_binary_mark_nonzero (g : FFLateralSite) (hg : g.arity = o) :
    omegaRealTwo * (ffDRPWindowPulse g i1 * ffDRPWindowGain g i1) ≠ 𝟘 := by
    obtain ⟨hc,hd⟩ := ff_drp_binary_ternary_coeffs g hg
    let w := omegaRealTwo
    let c := c[g,i1]
    let d := d[g,i1]
    have hw : w = ofQ (𝟙+𝟙 : QStar) := (ofQ_add _ _).symm
    have hwp : 𝟘 < w := by
        rw [hw]
        exact TreeR.ofQ_lt_ofQ (of_decide_eq_true rfl)
    have hcp : 𝟘 < -c := by
        change 𝟘 < -c[g,TreeN.one]
        rw [hc,← ofQ_neg]
        exact TreeR.ofQ_lt_ofQ (of_decide_eq_true rfl)
    have hdp : 𝟘 < d := by
        change 𝟘 < d[g,TreeN.one]
        rw [hd]
        exact TreeR.ofQ_lt_ofQ (of_decide_eq_true rfl)
    have hcn : c ≠ 𝟘 := by
        intro he
        rw [he,neg_zero] at hcp
        exact TreeR.lt_irrefl _ hcp
    have hcs : 𝟘 < c*c := by
        have h := TreeR.mul_pos hcp hcp
        rw [neg_mul,mul_neg,neg_neg] at h
        exact h
    have hsum : ffDRPWindowGain g i1 ≠ 𝟘 := by
        intro he
        have hh := TreeR.add_le_add_left (c*c) (TreeR.le_of_lt (TreeR.mul_pos hwp hdp))
        change c*c+𝟘 ≤ ffDRPWindowGain g i1 at hh
        rw [add_zero,he] at hh
        exact TreeR.not_lt_of_le hh hcs
    have hn (x : R) (hx : 𝟘 < x) : x ≠ 𝟘 := fun he => TreeR.lt_irrefl _ (he ▸ hx)
    exact TreeR.mul_ne_zero' (hn w hwp) (TreeR.mul_ne_zero'
      (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (hn w hwp) hcn) (hn d hdp)) hsum)

theorem ff_drp_window_source_same_energy (p : N) (g : FFLateralSite) (f : TreeN) :
    B p (ffDRPWindowSource p g f false) (ffDRPWindowSource p g f false) =
    B p (ffDRPWindowSource p g f true) (ffDRPWindowSource p g f true) := by
    let b := -ffDRPWindowGain g f
    let a := ffDRPWindowPulse g f
    let xs := [b,a,-(a*c[g,f])]
    let ys := [b,-a,-((-a)*c[g,f])]
    change B p (ffDRPTrain p g o xs) (ffDRPTrain p g o xs) =
        B p (ffDRPTrain p g o ys) (ffDRPTrain p g o ys)
    rw [ff_drp_train_pair,ff_drp_train_pair]
    unfold xs ys
    simp only [ffDRPTrainPair,neg_mul,mul_neg,neg_neg]

theorem ff_drp_window_binary_no_late_predictor (p : N) (g : FFLateralSite)
    (hg : g.arity = o) (k n : TreeN) (read : H p → R) :
    let f := i1
    let x := fun b => ffDRPRun p g f drpN4 (ffDRPWindowSource p g f b)
    ¬ (∀ b, read (W p g (s k) (I p (U p g f) n (I p (U p g f) k (x b)))) =
        B p (X p g (s k)) (I p (U p g f) k (x b))) := by
    dsimp only
    intro he
    have hf : TreeN.PathLE g.arity i1 := hg ▸ TreeN.zero_le i1
    have h := (he false).symm.trans ((congrArg read (ff_drp_window_generated_forgetting p g i1 k n hf)).trans (he true))
    obtain ⟨hq,hb⟩ := ff_drp_window_generated_moving_record p g i1 k hf
    rw [hq,hb] at h
    exact ff_drp_window_binary_mark_nonzero g hg h.symm

#print axioms LocalStar.Rootless.ff_drp_window_deep_bank_dark
#print axioms LocalStar.Rootless.ff_drp_window_coast_split
#print axioms LocalStar.Rootless.ff_drp_window_mature
#print axioms LocalStar.Rootless.ff_drp_window_mature_after
#print axioms LocalStar.Rootless.ff_drp_window_mature_energy
#print axioms LocalStar.Rootless.ff_drp_window_forgets_prior_bank
#print axioms LocalStar.Rootless.ff_drp_window_generated_histories
#print axioms LocalStar.Rootless.ff_drp_window_generated_forgetting
#print axioms LocalStar.Rootless.ff_drp_window_generated_moving_record
#print axioms LocalStar.Rootless.ff_drp_window_binary_mark_nonzero
#print axioms LocalStar.Rootless.ff_drp_window_source_same_energy
#print axioms LocalStar.Rootless.ff_drp_window_binary_no_late_predictor
end LocalStar.Rootless
