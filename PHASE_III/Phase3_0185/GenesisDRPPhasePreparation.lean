import Phase3_0185.GenesisDRPReservoirPhase

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut

def ffDRPPortTransfer (g : FFLateralSite) (f : TreeN) : R :=
    omegaRealTwo * ((𝟙 + -ffRecordAngle g f) * ffRecordAngle g f)

private theorem drp_prep_map_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    ffRecordMixedStep p g f (A p x y) = A p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) (A p x y) =
        A p (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) x)
            (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) y) from
        r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add]

private theorem drp_prep_map_scale (p : N) (g : FFLateralSite) (f : TreeN) (a : R) (x : H p) :
    ffRecordMixedStep p g f (S p a x) = S p a (ffRecordMixedStep p g f x) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) (S p a x) =
        S p a (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) x) from
        r247_iter_scale p _ _ TreeN.one x a,ff_lateral_limit_scale]

private theorem drp_prep_total_energy (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) :
    E p (ffRecordMixedStep p g f x) = E p x := by
    unfold ffRecordMixedStep
    rw [← omegaHaarCompletion_pair_self,ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair,
        omegaHaarCompletion_pair_self]

theorem ff_drp_phase_prep_coeff_sum (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    ffRecordSelfAmplitude g f * ffRecordSelfAmplitude g f +
        omegaRealTwo * ffDRPPortTransfer g f = 𝟙 := by
    let x := ffDRPFuelCell p g f o 𝟙 𝟘
    have Hx : x = X p g o := by
        unfold x ffDRPFuelCell
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have hh := drp_prep_total_energy p g f x
    change E p (ffRecordMixedStep p g f (ffDRPFuelCell p g f o 𝟙 𝟘)) = E p x at hh
    rw [ff_drp_fuel_after_port p g f hf] at hh
    rw [omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g)
        (ffDRPFuelCell p g f i1 (ffDRPEmit g f 𝟙 𝟘) (ffDRPNext g f 𝟙 𝟘)),
        ff_drp_fuel_visible_energy p g f i1 hf] at hh
    change ffDRPEmit g f 𝟙 𝟘 * ffDRPEmit g f 𝟙 𝟘 +
        ffDRPFuelReserve p g (ffDRPFuelCell p g f i1 (ffDRPEmit g f 𝟙 𝟘) (ffDRPNext g f 𝟙 𝟘)) =
        E p x at hh
    rw [ff_drp_fuel_reserve_exact p g f i1 hf,Hx,← omegaHaarCompletion_pair_self,
        show B p (X p g o) (X p g o) = 𝟙 from (ff_buffer_arm_gram p g.node g.arity g.out).1 o] at hh
    unfold ffDRPNext ffDRPEmit at hh
    simp only [one_mul,zero_mul,add_zero,neg_mul_neg,mul_assoc] at hh
    exact hh

def ffDRPPrepPulseOne (g : FFLateralSite) (f : TreeN) (k : R) : R := ffRecordSelfAmplitude g f * k

def ffDRPPrepPulseTwo (g : FFLateralSite) (f : TreeN) (k : R) : R := (omegaRealTwo * ffDRPPortTransfer g f) * k

private theorem drp_prep_empty_port (g : FFLateralSite) (f : TreeN) :
    ffDRPNext g f 𝟘 𝟘 = 𝟘 ∧ ffDRPEmit g f 𝟘 𝟘 = 𝟘 := by
    simp only [ffDRPNext,ffDRPEmit,zero_mul,add_zero,and_self]

theorem ff_drp_prep_pulse_cancellation (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k : R) :
    let a := ffDRPPrepPulseOne g f k
    let b := ffDRPPrepPulseTwo g f k
    ffDRPEmit g f b (ffDRPNext g f a 𝟘) = 𝟘 ∧
        ffDRPNext g f b (ffDRPNext g f a 𝟘) = (-omegaRealTwo)*k := by
    dsimp only
    let c := ffRecordSelfAmplitude g f
    let d := ffDRPPortTransfer g f
    let w := omegaRealTwo
    have hcd : c*c+w*d = 𝟙 := ff_drp_phase_prep_coeff_sum p g f hf
    have ht : ffDRPNext g f (c*k) 𝟘 = -(w*c*k) := by
        unfold ffDRPNext
        change c*k * -w + 𝟘*c = _
        rw [zero_mul,add_zero,mul_neg,mul_comm (c*k) w,← mul_assoc]
    constructor
    · change ffDRPEmit g f (w*d*k) (ffDRPNext g f (c*k) 𝟘) = 𝟘
      rw [ht]
      change (w*d*k)*c + (-(w*c*k))*d = 𝟘
      rw [neg_mul]
      have he : w*d*k*c = w*c*k*d := by
          simp only [mul_assoc,mul_comm,mul_left_comm]
      rw [he,add_neg_cancel]
    · change ffDRPNext g f (w*d*k) (ffDRPNext g f (c*k) 𝟘) = (-w)*k
      rw [ht]
      change (w*d*k)*(-w) + (-(w*c*k))*c = (-w)*k
      rw [mul_neg,neg_mul,← neg_add,neg_mul]
      have he : (w*d*k)*w + (w*c*k)*c = w*k*(c*c+w*d) := by
          rw [left_distrib]
          simp only [mul_assoc,mul_comm,mul_left_comm,add_comm]
      rw [he,hcd,mul_one]

def ffDRPPrepRadiation (g : FFLateralSite) (f : TreeN) (k : R) : R :=
    ffDRPPrepPulseOne g f k * ffRecordSelfAmplitude g f

def ffDRPPrepInput (p : N) (g : FFLateralSite) (f : TreeN) (k a : R) : H p :=
    ffDRPTrain p g o [ffDRPPrepPulseOne g f k,ffDRPPrepPulseTwo g f k,a]

private theorem drp_prep_state_empty_eq_train (p : N) (g : FFLateralSite) (f : TreeN) (xs : List R) :
    ffDRPState p g f 𝟘 𝟘 xs [] = ffDRPTrain p g o xs := by
    simp only [ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_add_zero]

theorem ff_drp_phase_preparation_autonomous (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k a : R) :
    ffDRPRun p g f i3 (ffDRPPrepInput p g f k a) =
        ffDRPState p g f a ((-omegaRealTwo)*k) [] [𝟘,ffDRPPrepRadiation g f k,𝟘] := by
    have h₀ := drp_prep_empty_port g f
    have hc := ff_drp_prep_pulse_cancellation p g f hf k
    dsimp only at hc
    unfold ffDRPPrepInput; change ffDRPRun p g f (UnitChild.only :: UnitChild.only :: UnitChild.only :: []) _ = _
    rw [← drp_prep_state_empty_eq_train p g f,
        ffDRPRun,ff_drp_autonomous_round p g f hf,h₀.1,h₀.2,
        ffDRPRun,ff_drp_autonomous_round p g f hf,
        ffDRPRun,ff_drp_autonomous_round p g f hf,hc.1,hc.2]
    have hh : ffDRPEmit g f (ffDRPPrepPulseOne g f k) 𝟘 = ffDRPPrepRadiation g f k := by
        unfold ffDRPPrepRadiation ffDRPEmit
        rw [zero_mul,add_zero]
    rw [hh]
    rfl

theorem ff_drp_phase_prep_split (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k a : R) :
    ffDRPRun p g f i3 (ffDRPPrepInput p g f k a) =
      A p (ffDRPFuelCell p g f o a ((-omegaRealTwo)*k))
          (S p (ffDRPPrepRadiation g f k) (X p g i2)) := by
    rw [ff_drp_phase_preparation_autonomous p g f hf]
    simp only [ffDRPState,ffDRPFuelCell,ffDRPBank,ffDRPTrain,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]


private theorem drp_prep_reserve_ignores_outgoing (p : N) (g : FFLateralSite) (x : H p) (b : R) (j : TreeN) :
    ffDRPFuelReserve p g (A p x (S p b (X p g j))) = ffDRPFuelReserve p g x := by
    unfold ffDRPFuelReserve
    apply congrArg (E p)
    have hh : P p (ffDRPFuelVisible g) (S p b (X p g j)) = S p b (X p g j) := by
        rw [omegaHaarCompletion_reminimize_scale]
        exact congrArg (S p b) (ff_buffer_read_same p g.node g.arity g.out j)
    unfold omegaHaarCompletion_residual
    rw [omegaHaarCompletion_reminimize_add,hh]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right]
    rw [add_comm (B p z x),add_comm (B p z (P p (ffDRPFuelVisible g) x)),add_sub_add_left]

private theorem drp_prep_initial_aperture (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t b : R) :
    ffRecordAperture p g i2 (A p (ffDRPFuelCell p g f o a t) (S p b (X p g i2))) = S p a (X p g o) := by
    let x := ffDRPFuelCell p g f o a t
    let y := S p b (X p g i2)
    let c := ffTailArm g.node g.arity g.out i2
    have hu : P p (ffDRPFuelVisible g) y = y := by
        unfold y
        rw [omegaHaarCompletion_reminimize_scale]
        exact congrArg (S p b) (ff_buffer_read_same p g.node g.arity g.out i2)
    have hv : P p c y = y := by
        unfold y
        rw [omegaHaarCompletion_reminimize_scale]
        exact congrArg (S p b) (ff_record_tail_contains_age p g i2 i2 (TreeN.le_refl _))
    have hx : P p c x = Z p := by
        have hn := omegaHaarCompletion_reminimize_nested_down p c (ffDRPFuelVisible g)
            (ff_record_aperture_cuts_nested g i2) x
        rw [← hn,ff_drp_fuel_visible p g f o hf,omegaHaarCompletion_reminimize_scale]
        have h₀ : P p c (X p g o) = Z p := ff_record_tail_before_age_dark p g i2 o (by decide)
        rw [h₀,omegaHaarCompletion_scale_zeroVector]
    change D p (P p (ffDRPFuelVisible g) (A p x y)) (P p c (A p x y)) = _
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        ff_drp_fuel_visible p g f o hf,hu,hx,hv,omegaHaarCompletion_zero_add]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem ff_drp_phase_prep_same_aperture (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k a : R) :
    ffRecordAperture p g i2 (ffDRPRun p g f i3 (ffDRPPrepInput p g f k a)) = S p a (X p g o) := by
    rw [ff_drp_phase_prep_split p g f hf,drp_prep_initial_aperture p g f hf]

theorem ff_drp_phase_prep_reserve_exact (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k a : R) :
    ffDRPFuelReserve p g (ffDRPRun p g f i3 (ffDRPPrepInput p g f k a)) =
        ffDRPFuelReserve p g (ffDRPFuelCell p g f o a ((-omegaRealTwo)*k)) := by
    rw [ff_drp_phase_prep_split p g f hf,drp_prep_reserve_ignores_outgoing]

theorem ff_drp_phase_prep_next_depletion (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k a : R) :
    let x := ffDRPRun p g f i3 (ffDRPPrepInput p g f k a)
    let t := (-omegaRealTwo)*k
    ffDRPFuelReserve p g x + -ffDRPFuelReserve p g (ffRecordMixedStep p g f x) =
        ffDRPEmit g f a t * ffDRPEmit g f a t + -(a*a) := by
    dsimp only
    rw [ff_drp_phase_prep_split p g f hf,drp_prep_map_add,drp_prep_map_scale,
        ff_record_mixed_passes_tail p g f hf i1,drp_prep_reserve_ignores_outgoing,
        drp_prep_reserve_ignores_outgoing,ff_drp_fuel_release_exact_balance p g f hf,
        ff_drp_fuel_output_matches_visible p g f hf,ff_drp_fuel_after_port p g f hf,
        ff_drp_fuel_visible_energy p g f i1 hf]

private def drpPrepCount12 : TreeN := ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)
private def drpPrepCount24 : TreeN := ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)

private def drpPrepCountQ (n : TreeN) : QStar :=
    (natCast : TreeN → QStar) n

def ffDRPPrepPhaseSeed : R := ofQ (-drpPrepCountQ drpPrepCount12)

set_option maxRecDepth 8192 in
private theorem drp_prep_seed_amp : (-omegaRealTwo)*ffDRPPrepPhaseSeed = ffDRPFuelPhase := by
    have htwo : -omegaRealTwo = ofQ (-(𝟙+𝟙 : QStar)) := by
        change -(ofQ (𝟙 : QStar)+ofQ (𝟙 : QStar)) = _
        rw [← ofQ_add,← ofQ_neg]
    rw [htwo]
    unfold ffDRPPrepPhaseSeed ffDRPFuelPhase
    change ofQ (-(𝟙+𝟙 : QStar)) * ofQ (-drpPrepCountQ drpPrepCount12) = ofQ (drpPrepCountQ drpPrepCount24)
    rw [← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem ff_drp_binary_ternary_fuel_generated (p : N) (g : FFLateralSite) (h : g.arity = o) (b : Bool) :
    let k := if b then -ffDRPPrepPhaseSeed else ffDRPPrepPhaseSeed
    let t := if b then -ffDRPFuelPhase else ffDRPFuelPhase
    let x := ffDRPRun p g i1 i3 (ffDRPPrepInput p g i1 k ffDRPFuelDrive)
    x = A p (ffDRPFuelCell p g i1 o ffDRPFuelDrive t) (S p (ffDRPPrepRadiation g i1 k) (X p g i2)) := by
    dsimp only
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    rw [ff_drp_phase_prep_split p g i1 hf]
    cases b
    · change A p (ffDRPFuelCell p g i1 o ffDRPFuelDrive ((-omegaRealTwo)*ffDRPPrepPhaseSeed)) _ = _
      rw [drp_prep_seed_amp]
      rfl
    · change A p (ffDRPFuelCell p g i1 o ffDRPFuelDrive ((-omegaRealTwo)*(-ffDRPPrepPhaseSeed))) _ = _
      rw [mul_neg,drp_prep_seed_amp]
      rfl

theorem ff_drp_generated_fuel_releases (p : N) (g : FFLateralSite) (h : g.arity = o) :
    let x := ffDRPRun p g i1 i3 (ffDRPPrepInput p g i1 (-ffDRPPrepPhaseSeed) ffDRPFuelDrive)
    𝟘 < ffDRPFuelReserve p g x + -ffDRPFuelReserve p g (ffRecordMixedStep p g i1 x) := by
    dsimp only
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    rw [ff_drp_phase_prep_next_depletion p g i1 hf,mul_neg,drp_prep_seed_amp]
    have hh := ff_drp_binary_ternary_actual_reserve_depletes p g h
    dsimp only at hh
    rw [ff_drp_fuel_release_exact_balance p g i1 hf,
        ff_drp_fuel_output_matches_visible p g i1 hf,ff_drp_fuel_after_port p g i1 hf,
        ff_drp_fuel_visible_energy p g i1 i1 hf] at hh
    exact hh

theorem ff_drp_generated_fuel_quiet_fills (p : N) (g : FFLateralSite) (h : g.arity = o) :
    let x := ffDRPRun p g i1 i3 (ffDRPPrepInput p g i1 ffDRPPrepPhaseSeed ffDRPFuelDrive)
    ffDRPFuelReserve p g x + -ffDRPFuelReserve p g (ffRecordMixedStep p g i1 x) =
        -(ffDRPFuelDrive * ffDRPFuelDrive) := by
    dsimp only
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    rw [ff_drp_phase_prep_next_depletion p g i1 hf,drp_prep_seed_amp,
        (ff_drp_binary_ternary_fuel_emits_by_phase g h).1,mul_zero,zero_add]

theorem ff_drp_phase_prep_old_radiation_retained (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (k a : R) :
    P p (ffTailArm g.node g.arity g.out i2) (ffDRPRun p g f i3 (ffDRPPrepInput p g f k a)) =
        S p (ffDRPPrepRadiation g f k) (X p g i2) := by
    let x := ffDRPFuelCell p g f o a ((-omegaRealTwo)*k)
    let cut := ffTailArm g.node g.arity g.out i2
    have hh := omegaHaarCompletion_reminimize_nested_down p cut (ffDRPFuelVisible g)
        (ff_record_aperture_cuts_nested g i2) x
    have hx : P p cut x = Z p := by
        rw [← hh,ff_drp_fuel_visible p g f o hf,omegaHaarCompletion_reminimize_scale]
        have h₀ : P p cut (X p g o) = Z p := ff_record_tail_before_age_dark p g i2 o (by decide)
        rw [h₀,omegaHaarCompletion_scale_zeroVector]
    rw [ff_drp_phase_prep_split p g f hf,omegaHaarCompletion_reminimize_add,hx,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_reminimize_scale,ff_record_tail_contains_age p g i2 i2 (TreeN.le_refl _)]

theorem ff_drp_generated_fuel_same_initial_reserve (p : N) (g : FFLateralSite) (h : g.arity = o) :
    ffDRPFuelReserve p g (ffDRPRun p g i1 i3 (ffDRPPrepInput p g i1 ffDRPPrepPhaseSeed ffDRPFuelDrive)) =
        ffDRPFuelReserve p g (ffDRPRun p g i1 i3 (ffDRPPrepInput p g i1 (-ffDRPPrepPhaseSeed) ffDRPFuelDrive)) := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    rw [ff_drp_phase_prep_reserve_exact p g i1 hf,ff_drp_phase_prep_reserve_exact p g i1 hf,
        mul_neg,drp_prep_seed_amp]
    exact (ff_drp_fuel_phase_equal_preparation p g i1 o hf ffDRPFuelDrive ffDRPFuelPhase).2.1

def ffDRPEmissionHistory (g : FFLateralSite) (f : TreeN) : R → List R → List R
    | _, [] => []
    | t, a :: xs => ffDRPEmit g f a t :: ffDRPEmissionHistory g f (ffDRPNext g f a t) xs

theorem ff_drp_full_emission_history_injective (g : FFLateralSite) (f : TreeN)
    (hc : ffRecordSelfAmplitude g f ≠ 𝟘) (t : R) (xs ys : List R)
    (hh : ffDRPEmissionHistory g f t xs = ffDRPEmissionHistory g f t ys) : xs = ys := by
    induction xs generalizing ys t with
    | nil =>
        cases ys with
        | nil => rfl
        | cons b ys => cases hh
    | cons a xs ih =>
        cases ys with
        | nil => cases hh
        | cons b ys =>
            obtain ⟨he,hr⟩ := List.cons.inj hh
            unfold ffDRPEmit at he
            let d := ffDRPPortTransfer g f
            have he' := congrArg (fun z : R => z + -(t*d)) he
            change (a * ffRecordSelfAmplitude g f + t*d) + -(t*d) =
                (b * ffRecordSelfAmplitude g f + t*d) + -(t*d) at he'
            simp only [add_assoc,add_neg_cancel,add_zero] at he'
            rw [mul_comm a,mul_comm b] at he'
            have hab := TreeR.mul_left_cancel_of_ne hc he'
            subst b
            exact congrArg (List.cons a) (ih (ffDRPNext g f a t) ys hr)

#print axioms LocalStar.Rootless.ff_drp_phase_prep_coeff_sum
#print axioms LocalStar.Rootless.ff_drp_prep_pulse_cancellation
#print axioms LocalStar.Rootless.ff_drp_phase_preparation_autonomous
#print axioms LocalStar.Rootless.ff_drp_phase_prep_split
#print axioms LocalStar.Rootless.ff_drp_phase_prep_same_aperture
#print axioms LocalStar.Rootless.ff_drp_phase_prep_reserve_exact
#print axioms LocalStar.Rootless.ff_drp_phase_prep_next_depletion
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_fuel_generated
#print axioms LocalStar.Rootless.ff_drp_generated_fuel_releases
#print axioms LocalStar.Rootless.ff_drp_generated_fuel_quiet_fills

#print axioms LocalStar.Rootless.ff_drp_phase_prep_old_radiation_retained
#print axioms LocalStar.Rootless.ff_drp_generated_fuel_same_initial_reserve
#print axioms LocalStar.Rootless.ff_drp_full_emission_history_injective
end LocalStar.Rootless
