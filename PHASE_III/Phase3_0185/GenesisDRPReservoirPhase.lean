import Phase3_0183.GenesisDRPStationaryPort
import Phase3_0178.GenesisRecordAperture

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "i4" => s i3
local notation "i5" => s i4
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut

def ffDRPFuelCell (p : N) (g : FFLateralSite) (f j : TreeN) (a t : R) : H p :=
    A p (S p a (X p g j)) (S p t (ffRecordTransverse p g f))

def ffDRPFuelVisible (g : FFLateralSite) : OmegaHaarAnchorIndex :=
    ffBufferRead g.node g.arity g.out

def ffDRPFuelOutput (g : FFLateralSite) : OmegaHaarAnchorIndex :=
    ffTailArm g.node g.arity g.out i1

def ffDRPFuelReserve (p : N) (g : FFLateralSite) (x : H p) : R :=
    E p (omegaHaarCompletion_residual p (ffDRPFuelVisible g) x)

private theorem drp_fuel_vector_cancel (p : N) (x y : H p) : D p (A p x y) x = y := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm (B p z x),add_assoc,add_neg_cancel,add_zero]

theorem ff_drp_fuel_visible (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    P p (ffDRPFuelVisible g) (ffDRPFuelCell p g f j a t) = S p a (X p g j) := by
    unfold ffDRPFuelCell ffDRPFuelVisible
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        show P p (ffBufferRead g.node g.arity g.out) (X p g j) = X p g j from
            ff_buffer_read_same p g.node g.arity g.out j,
        ff_record_foreign_transverse_dark p g f hf,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]

theorem ff_drp_fuel_reserve_exact (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    ffDRPFuelReserve p g (ffDRPFuelCell p g f j a t) = t*t*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f) := by
    unfold ffDRPFuelReserve omegaHaarCompletion_residual
    rw [ff_drp_fuel_visible p g f j hf]
    change E p (D p (A p (S p a (X p g j)) (S p t (ffRecordTransverse p g f))) (S p a (X p g j))) = _
    rw [drp_fuel_vector_cancel,omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf]

theorem ff_drp_fuel_visible_energy (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    E p (P p (ffDRPFuelVisible g) (ffDRPFuelCell p g f j a t)) = a*a := by
    rw [ff_drp_fuel_visible p g f j hf,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
        show B p (X p g j) (X p g j) = 𝟙 from (ff_buffer_arm_gram p g.node g.arity g.out).1 j,
        mul_one]

theorem ff_drp_fuel_phase_equal_preparation (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    let x := ffDRPFuelCell p g f j a t
    let y := ffDRPFuelCell p g f j a (-t)
    P p (ffDRPFuelVisible g) x = P p (ffDRPFuelVisible g) y ∧
        ffDRPFuelReserve p g x = ffDRPFuelReserve p g y ∧ E p x = E p y := by
    dsimp only
    have hr : ffDRPFuelReserve p g (ffDRPFuelCell p g f j a t) =
        ffDRPFuelReserve p g (ffDRPFuelCell p g f j a (-t)) := by
        rw [ff_drp_fuel_reserve_exact p g f j hf,ff_drp_fuel_reserve_exact p g f j hf,
            neg_mul_neg]
    have hv : P p (ffDRPFuelVisible g) (ffDRPFuelCell p g f j a t) =
        P p (ffDRPFuelVisible g) (ffDRPFuelCell p g f j a (-t)) := by
        rw [ff_drp_fuel_visible p g f j hf,ff_drp_fuel_visible p g f j hf]
    refine ⟨hv,hr,?_⟩
    rw [omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g) (ffDRPFuelCell p g f j a t),
        omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g) (ffDRPFuelCell p g f j a (-t)),hv]
    exact congrArg (fun r : R => E p (P p (ffDRPFuelVisible g) (ffDRPFuelCell p g f j a (-t)))+r) hr

theorem ff_drp_fuel_output_initial_dark (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    P p (ffDRPFuelOutput g) (ffDRPFuelCell p g f o a t) = Z p := by
    have hn := omegaHaarCompletion_reminimize_nested_down p (ffDRPFuelOutput g) (ffDRPFuelVisible g)
        (ff_record_aperture_cuts_nested g i1) (ffDRPFuelCell p g f o a t)
    rw [← hn,ff_drp_fuel_visible p g f o hf,omegaHaarCompletion_reminimize_scale,
        show P p (ffDRPFuelOutput g) (X p g o) = Z p from
            ff_record_tail_before_age_dark p g i1 o (TreeN.lt_succ_self _),
        omegaHaarCompletion_scale_zeroVector]

theorem ff_drp_fuel_after_port (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    ffRecordMixedStep p g f (ffDRPFuelCell p g f o a t) =
        ffDRPFuelCell p g f i1 (ffDRPEmit g f a t) (ffDRPNext g f a t) :=
    ff_drp_port_step p g f hf a t

theorem ff_drp_fuel_output_matches_visible (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    let y := ffRecordMixedStep p g f (ffDRPFuelCell p g f o a t)
    P p (ffDRPFuelOutput g) y = P p (ffDRPFuelVisible g) y := by
    dsimp only
    have hn := omegaHaarCompletion_reminimize_nested_down p (ffDRPFuelOutput g) (ffDRPFuelVisible g)
        (ff_record_aperture_cuts_nested g i1) (ffRecordMixedStep p g f (ffDRPFuelCell p g f o a t))
    rw [← hn,ff_drp_fuel_after_port p g f hf,ff_drp_fuel_visible p g f i1 hf,omegaHaarCompletion_reminimize_scale,
        show P p (ffDRPFuelOutput g) (X p g i1) = X p g i1 from
            ff_record_tail_contains_age p g i1 i1 (TreeN.le_refl _)]

theorem ff_drp_fuel_release_exact_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    let x := ffDRPFuelCell p g f o a t
    let y := ffRecordMixedStep p g f x
    ffDRPFuelReserve p g x + -ffDRPFuelReserve p g y =
        E p (P p (ffDRPFuelOutput g) y) + -(a*a) := by
    dsimp only
    let x := ffDRPFuelCell p g f o a t
    let y := ffRecordMixedStep p g f x
    have he : E p x = E p y := by
        unfold y ffRecordMixedStep
        rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair,
            omegaHaarCompletion_pair_self]
    rw [omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g) x,
        omegaHaarCompletion_reminimize_pythagoras p (ffDRPFuelVisible g) y] at he
    change E p (P p (ffDRPFuelVisible g) x) + ffDRPFuelReserve p g x =
        E p (P p (ffDRPFuelVisible g) y) + ffDRPFuelReserve p g y at he
    rw [show E p (P p (ffDRPFuelVisible g) x) = a*a from ff_drp_fuel_visible_energy p g f o hf a t] at he
    change ffDRPFuelReserve p g x + -ffDRPFuelReserve p g y =
        E p (P p (ffDRPFuelOutput g) y) + -(a*a)
    rw [ff_drp_fuel_output_matches_visible p g f hf]
    have h₁ := congrArg (fun q : R => q + -(ffDRPFuelReserve p g y)) he
    rw [add_assoc (E p (P p (ffDRPFuelVisible g) y)),add_neg_cancel,add_zero,
        add_assoc (a*a)] at h₁
    rw [← h₁,add_comm (a*a),add_assoc,add_neg_cancel,add_zero]

private def drpFuelCount6 : TreeN := ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)
private def drpFuelCount7 : TreeN := ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)
private def drpFuelCount21 : TreeN := ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)
private def drpFuelCount24 : TreeN := ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)
private def drpFuelCount245 : TreeN := drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7 ++ drpFuelCount7

private def drpFuelCountQ (n : TreeN) : QStar :=
    (natCast : TreeN → QStar) n

def ffDRPFuelDrive : R := ofQ (drpFuelCountQ drpFuelCount7)

def ffDRPFuelPhase : R := ofQ (drpFuelCountQ drpFuelCount24)

def ffDRPFuelDrop : R := ofQ (drpFuelCountQ drpFuelCount245 * eps (K := QStar) i2)

private def drpFuelQuarterQ (n : TreeN) : QStar := drpFuelCountQ n * eps (K := QStar) i2

set_option maxRecDepth 8192 in
private theorem drp_fuel_drive_product (g : FFLateralSite) (h : g.arity = o) :
    ffDRPFuelDrive * ffRecordSelfAmplitude g i1 = ofQ (-drpFuelQuarterQ drpFuelCount21) := by
    have hc : ffRecordSelfAmplitude g i1 = ofQ ffDRPCQ := (ff_drp_binary_ternary_coeffs g h).1
    unfold ffDRPFuelDrive
    rw [hc,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

set_option maxRecDepth 8192 in
private theorem drp_fuel_phase_product (g : FFLateralSite) (h : g.arity = o) :
    ffDRPFuelPhase * (omegaRealTwo * ((𝟙 + -ffRecordAngle g i1) * ffRecordAngle g i1)) =
        ofQ (drpFuelQuarterQ drpFuelCount21) := by
    have hc : omegaRealTwo * ((𝟙 + -ffRecordAngle g i1) * ffRecordAngle g i1) = ofQ ffDRPDQ :=
        (ff_drp_binary_ternary_coeffs g h).2
    unfold ffDRPFuelPhase
    rw [hc,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem ff_drp_binary_ternary_fuel_emits_by_phase (g : FFLateralSite) (h : g.arity = o) :
    ffDRPEmit g i1 ffDRPFuelDrive ffDRPFuelPhase = 𝟘 ∧
        ffDRPEmit g i1 ffDRPFuelDrive (-ffDRPFuelPhase) = ofQ (-(drpFuelCountQ drpFuelCount21 * eps (K := QStar) i1)) := by
    unfold ffDRPEmit
    rw [neg_mul,drp_fuel_drive_product g h,drp_fuel_phase_product g h,ofQ_neg,neg_add_cancel]
    constructor
    · rfl
    · rw [← neg_add,← ofQ_add,← ofQ_neg]
      have hh : drpFuelQuarterQ drpFuelCount21 + drpFuelQuarterQ drpFuelCount21 = drpFuelCountQ drpFuelCount21 * eps (K := QStar) i1 := by
          unfold drpFuelQuarterQ
          rw [← left_distrib,show eps (K := QStar) i2 + eps i2 = eps i1 from eps_succ_add i1]
      rw [hh]

private theorem drp_fuel_tail_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    E p (P p (ffDRPFuelOutput g) (ffRecordMixedStep p g f (ffDRPFuelCell p g f o a t))) =
        ffDRPEmit g f a t * ffDRPEmit g f a t := by
    rw [ff_drp_fuel_output_matches_visible p g f hf,ff_drp_fuel_after_port p g f hf,
        ff_drp_fuel_visible_energy p g f i1 hf]

theorem ff_drp_binary_ternary_actual_reserve_drop (p : N) (g : FFLateralSite) (h : g.arity = o) :
    let x := ffDRPFuelCell p g i1 o ffDRPFuelDrive (-ffDRPFuelPhase)
    ffDRPFuelReserve p g x + -ffDRPFuelReserve p g (ffRecordMixedStep p g i1 x) =
        (ofQ (drpFuelCountQ drpFuelCount21 * eps (K := QStar) i1)) *
        (ofQ (drpFuelCountQ drpFuelCount21 * eps (K := QStar) i1)) + -(ffDRPFuelDrive * ffDRPFuelDrive) := by
    dsimp only
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    rw [ff_drp_fuel_release_exact_balance p g i1 hf,drp_fuel_tail_energy p g i1 hf,
        (ff_drp_binary_ternary_fuel_emits_by_phase g h).2,ofQ_neg,neg_mul_neg]

set_option maxRecDepth 8192 in
theorem ff_drp_binary_ternary_actual_reserve_depletes (p : N) (g : FFLateralSite) (h : g.arity = o) :
    let x := ffDRPFuelCell p g i1 o ffDRPFuelDrive (-ffDRPFuelPhase)
    𝟘 < ffDRPFuelReserve p g x + -ffDRPFuelReserve p g (ffRecordMixedStep p g i1 x) := by
    dsimp only
    rw [ff_drp_binary_ternary_actual_reserve_drop p g h]
    let a := ffDRPFuelDrive
    let b : R := ofQ (drpFuelCountQ drpFuelCount21 * eps (K := QStar) i1)
    let e : R := ofQ (drpFuelCountQ drpFuelCount7 * eps (K := QStar) i1)
    have hq : (𝟘 : QStar) < drpFuelCountQ drpFuelCount7 := by
        unfold drpFuelCountQ
        exact TOField.natCast_pos (TreeN.zero_lt_succ drpFuelCount6)
    have ha : 𝟘 < a := TreeR.ofQ_lt_ofQ hq
    have he : 𝟘 < e := TreeR.ofQ_lt_ofQ (TOField.mul_pos hq (eps_pos i1))
    have hb : b = a + e := by
        change ofQ (drpFuelCountQ drpFuelCount21 * eps (K := QStar) i1) = ofQ (drpFuelCountQ drpFuelCount7) + ofQ (drpFuelCountQ drpFuelCount7 * eps (K := QStar) i1)
        rw [← ofQ_add]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
    have hab : a < b := by
        rw [hb]
        have hh := TreeR.add_lt_add_right a he
        rw [zero_add,add_comm e a] at hh
        exact hh
    have hp : a*a < b*b := by
        have h₁ := TreeR.mul_lt_mul_of_pos_left ha hab
        have h₂ := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans ha hab) hab
        rw [mul_comm b a] at h₂
        exact TreeR.lt_trans h₁ h₂
    have hm := TreeR.add_lt_add_right (-(a*a)) hp
    rwa [add_neg_cancel] at hm

theorem ff_drp_quiet_fuel_fills_reserve (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) (hd : ffDRPEmit g f a t = 𝟘) :
    let x := ffDRPFuelCell p g f o a t
    ffDRPFuelReserve p g (ffRecordMixedStep p g f x) = ffDRPFuelReserve p g x + a*a := by
    dsimp only
    have hh := ff_drp_fuel_release_exact_balance p g f hf a t
    dsimp only at hh
    rw [drp_fuel_tail_energy p g f hf,hd,mul_zero,zero_add] at hh
    let x := ffDRPFuelCell p g f o a t
    let y := ffRecordMixedStep p g f x
    have h₁ := congrArg (fun q : R => q + ffDRPFuelReserve p g y) hh
    change (ffDRPFuelReserve p g x + -ffDRPFuelReserve p g y) + ffDRPFuelReserve p g y =
        -(a*a) + ffDRPFuelReserve p g y at h₁
    rw [add_assoc,neg_add_cancel,add_zero] at h₁
    have h₂ := congrArg (fun q : R => a*a+q) h₁
    rw [← add_assoc,add_neg_cancel,zero_add,add_comm (a*a)] at h₂
    exact h₂.symm

set_option maxRecDepth 8192 in
theorem ff_drp_undriven_transverse_has_no_dark_nonzero (g : FFLateralSite) (h : g.arity = o)
    (t : R) (he : ffDRPEmit g i1 𝟘 t = 𝟘) : t = 𝟘 := by
    have hc : omegaRealTwo * ((𝟙 + -ffRecordAngle g i1) * ffRecordAngle g i1) = ofQ ffDRPDQ :=
        (ff_drp_binary_ternary_coeffs g h).2
    unfold ffDRPEmit at he
    rw [zero_mul,zero_add,hc,mul_comm] at he
    apply TreeR.eq_zero_of_mul_eq_zero_of_ne _ he
    intro hz
    have hq : ffDRPDQ ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
    exact hq (TreeR.ofQ_injective hz)

theorem ff_drp_fuel_inlet_dark (p : N) (g : FFLateralSite) (f : TreeN) (a t : R) :
    P p (ffBufferRead g.node g.arity g.inlet) (ffDRPFuelCell p g f o a t) = Z p := by
    let i := ffBufferRead g.node g.arity g.inlet
    let q := ffRecordForeign g f
    have hs : P p (ffDRPFuelVisible g) (X p g o) = X p g o :=
        ff_buffer_read_same p g.node g.arity g.out o
    have ho : P p i (X p g o) = Z p := by
        rw [← hs]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
            (ff_tail_arms_disjoint g.node g.arity g.arity g.inlet g.out (Ne.symm g.separate) o o)
    have hq : R251EdgeDisjoint i q := by
        apply r188SeparatedCones_disjoint
        intro v hv
        obtain ⟨w, hw⟩ := hv.2
        let c : Child (r248Arity g.arity) := Child.first (TreeN.zero_lt_succ (s g.arity))
        have h₂ : OmegaInCone o (omegaStep o g.node g.out.idx) v := by
            refine ⟨w ++ [c.idx],?_⟩
            rw [← omega_descend_comp]
            exact hw
        exact omega_distinct_child_cones o g.node g.inlet.idx g.out.idx (Ne.symm g.separate) v ⟨hv.1,h₂⟩
    unfold ffDRPFuelCell ffRecordTransverse omegaHaarAngleTransverse
    change P p i (A p (S p a (X p g o))
        (S p t (D p (P p q (X p g o)) (S p (ffRecordAngle g f) (X p g o))))) = Z p
    have hd := omegaHaarCompletion_reminimize_disjoint_zero p i q (X p g o) hq
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,ho,hd,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
        LocalStar.Rootless.p3gp_difference_zero_right,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_zero_add]

theorem ff_drp_fuel_phase_not_small_globally (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) :
    E p (D p (ffDRPFuelCell p g f j a t) (ffDRPFuelCell p g f j a (-t))) =
        (t+t)*(t+t)*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f) := by
    have hr : D p (ffDRPFuelCell p g f j a t) (ffDRPFuelCell p g f j a (-t)) =
        S p (t+t) (ffRecordTransverse p g f) := by
        unfold ffDRPFuelCell
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,add_sub_add_left,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul,neg_neg,right_distrib]
    rw [hr,omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf]

#print axioms LocalStar.Rootless.ff_drp_fuel_visible
#print axioms LocalStar.Rootless.ff_drp_fuel_reserve_exact
#print axioms LocalStar.Rootless.ff_drp_fuel_visible_energy
#print axioms LocalStar.Rootless.ff_drp_fuel_phase_equal_preparation
#print axioms LocalStar.Rootless.ff_drp_fuel_output_initial_dark
#print axioms LocalStar.Rootless.ff_drp_fuel_after_port
#print axioms LocalStar.Rootless.ff_drp_fuel_output_matches_visible
#print axioms LocalStar.Rootless.ff_drp_fuel_release_exact_balance
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_fuel_emits_by_phase
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_actual_reserve_drop
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_actual_reserve_depletes
#print axioms LocalStar.Rootless.ff_drp_quiet_fuel_fills_reserve
#print axioms LocalStar.Rootless.ff_drp_undriven_transverse_has_no_dark_nonzero

#print axioms LocalStar.Rootless.ff_drp_fuel_inlet_dark
#print axioms LocalStar.Rootless.ff_drp_fuel_phase_not_small_globally
end LocalStar.Rootless
