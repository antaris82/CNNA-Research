import Phase3_0185.GenesisDRPReservoirPhase
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN2" => TreeN.two
local notation "drpN3" => (TreeN.succ TreeN.two)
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

def ffDRPOrthoSource (p : N) (g : FFLateralSite) (a : R) : H p :=
    ffDRPTrain p g o [a,𝟙]

private theorem orthoSource_expand (p : N) (g : FFLateralSite) (a : R) :
    ffDRPOrthoSource p g a = A p (S p a (Y p g o)) (Y p g i1) := by
    simp only [ffDRPOrthoSource,ffDRPTrain,omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]

theorem ff_drp_ortho_source_gram (p : N) (g : FFLateralSite) (a b : R) :
    B p (ffDRPOrthoSource p g a) (ffDRPOrthoSource p g b) = a*b+𝟙 := by
    have hg := ff_buffer_arm_gram p g.node g.arity g.inlet
    have h01 : o ≠ i1 := by intro h; cases h
    have h10 : i1 ≠ o := fun h => h01 h.symm
    have h₀ : B p (Y p g o) (Y p g o) = 𝟙 := hg.1 o
    have h₁ : B p (Y p g i1) (Y p g i1) = 𝟙 := hg.1 i1
    have h₂ : B p (Y p g o) (Y p g i1) = 𝟘 := hg.2 o i1 h01
    have h₃ : B p (Y p g i1) (Y p g o) = 𝟘 := hg.2 i1 o h10
    rw [orthoSource_expand,orthoSource_expand]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        h₀,h₁,h₂,h₃,mul_one,mul_zero,zero_add,add_zero]
    rw [mul_comm b a]

theorem ff_drp_ortho_source_pair (p : N) (g : FFLateralSite) :
    B p (ffDRPOrthoSource p g 𝟙) (ffDRPOrthoSource p g (-𝟙)) = 𝟘 ∧
    B p (ffDRPOrthoSource p g 𝟙) (ffDRPOrthoSource p g 𝟙) = omegaRealTwo ∧
    B p (ffDRPOrthoSource p g (-𝟙)) (ffDRPOrthoSource p g (-𝟙)) = omegaRealTwo := by
    simp only [ff_drp_ortho_source_gram,one_mul,neg_mul_neg,neg_add_cancel,omegaRealTwo,and_self]

theorem ff_drp_ortho_source_dark (p : N) (g : FFLateralSite) (a : R) :
    P p (ffDRPFuelVisible g) (ffDRPOrthoSource p g a) = Z p := by
    rw [orthoSource_expand,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale]
    have h₀ : P p (ffDRPFuelVisible g) (Y p g o) = Z p :=
        ff_buffer_read_cross p g.node g.arity g.out g.inlet
            g.separate o
    have h₁ : P p (ffDRPFuelVisible g) (Y p g i1) = Z p :=
        ff_buffer_read_cross p g.node g.arity g.out g.inlet
            g.separate i1
    rw [h₀,h₁,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem ff_drp_ortho_source_load (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a : R) :
    ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a) =
        ffDRPState p g f 𝟙 (ffDRPNext g f a 𝟘) [] [ffDRPEmit g f a 𝟘,𝟘] := by
    have h : ffDRPOrthoSource p g a = ffDRPState p g f 𝟘 𝟘 [a,𝟙] [] := by
        simp only [ffDRPOrthoSource,ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    rw [h]; change ffDRPRun p g f (UnitChild.only :: UnitChild.only :: []) _ = _; rw [ffDRPRun,ff_drp_autonomous_round p g f hf]
    have hz : ffDRPNext g f 𝟘 𝟘 = 𝟘 ∧ ffDRPEmit g f 𝟘 𝟘 = 𝟘 := by
        simp only [ffDRPNext,ffDRPEmit,zero_mul,add_zero,and_self]
    rw [hz.1,hz.2,ffDRPRun,ff_drp_autonomous_round p g f hf]
    rfl

theorem ff_drp_ortho_source_aperture (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a : R) :
    ffRecordAperture p g i1 (ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a)) = X p g o := by
    rw [ff_drp_ortho_source_load p g f hf]
    let t := ffDRPNext g f a 𝟘
    let x := ffDRPFuelCell p g f o 𝟙 t
    let y := S p (ffDRPEmit g f a 𝟘) (X p g i1)
    let cut := ffTailArm g.node g.arity g.out i1
    have he : ffDRPState p g f 𝟙 t [] [ffDRPEmit g f a 𝟘,𝟘] = A p x y := by
        simp only [x,y,ffDRPState,ffDRPFuelCell,ffDRPTrain,ffDRPBank,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
    rw [he]
    have hy : P p (ffDRPFuelVisible g) y = y := by
        unfold y
        rw [omegaHaarCompletion_reminimize_scale]
        exact congrArg (S p (ffDRPEmit g f a 𝟘)) (ff_buffer_read_same p g.node g.arity g.out i1)
    have ht : P p cut y = y := by
        unfold y
        rw [omegaHaarCompletion_reminimize_scale,
            ff_record_tail_contains_age p g i1 i1 (TreeN.le_refl _)]
    have hx : P p cut x = Z p := by
        have hn := omegaHaarCompletion_reminimize_nested_down p cut (ffDRPFuelVisible g)
            (ff_record_aperture_cuts_nested g i1) x
        rw [← hn,ff_drp_fuel_visible p g f o hf,omegaHaarCompletion_scale_one,
            ff_record_tail_before_age_dark p g i1 o (by decide)]
    change omegaHaarCompletion_difference p (P p (ffDRPFuelVisible g) (A p x y)) (P p cut (A p x y)) = _
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        ff_drp_fuel_visible p g f o hf,hy,hx,ht,omegaHaarCompletion_zero_add,omegaHaarCompletion_scale_one]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem ff_drp_ortho_source_same_old_energy (g : FFLateralSite) (f : TreeN) :
    ffDRPEmit g f 𝟙 𝟘 * ffDRPEmit g f 𝟙 𝟘 =
        ffDRPEmit g f (-𝟙) 𝟘 * ffDRPEmit g f (-𝟙) 𝟘 := by
    simp only [ffDRPEmit,zero_mul,add_zero,one_mul,neg_mul,mul_neg,neg_neg]

theorem ff_drp_ortho_source_read (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a : R) :
    B p (X p g i1) (ffDRPRun p g f drpN3 (ffDRPOrthoSource p g a)) =
        ffDRPEmit g f 𝟙 (ffDRPNext g f a 𝟘) := by
    change B p (X p g i1) (ffRecordMixedStep p g f (ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a))) = _
    rw [ff_drp_ortho_source_load p g f hf]
    have he : ffDRPState p g f 𝟙 (ffDRPNext g f a 𝟘) [] [ffDRPEmit g f a 𝟘,𝟘] =
        ffDRPState p g f 𝟙 (ffDRPNext g f a 𝟘) [𝟘] [ffDRPEmit g f a 𝟘,𝟘] := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    rw [he,ff_drp_fixed_readout p g f hf]

theorem ff_drp_ortho_source_binary_read (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    B p (X p g i1) (ffDRPRun p g i1 drpN3 (ffDRPOrthoSource p g 𝟙)) =
        ofQ (ffDRPCQ + -((𝟙+𝟙)*ffDRPDQ)) ∧
    B p (X p g i1) (ffDRPRun p g i1 drpN3 (ffDRPOrthoSource p g (-𝟙))) =
        ofQ (ffDRPCQ + (𝟙+𝟙)*ffDRPDQ) := by
    have hf : TreeN.PathLE g.arity i1 := hg ▸ TreeN.zero_le i1
    rw [ff_drp_ortho_source_read p g i1 hf,ff_drp_ortho_source_read p g i1 hf]
    have hc := ff_drp_binary_ternary_coeffs g hg
    change ffRecordSelfAmplitude g i1 = ofQ ffDRPCQ ∧
        omegaRealTwo * ((𝟙 + -ffRecordAngle g i1) * ffRecordAngle g i1) = ofQ ffDRPDQ at hc
    unfold ffDRPEmit ffDRPNext
    rw [hc.1,hc.2]
    simp only [zero_mul,add_zero,one_mul,neg_mul,neg_neg]
    have htwo : omegaRealTwo = ofQ (𝟙+𝟙 : QStar) := (ofQ_add _ _).symm
    rw [htwo,← ofQ_mul,← ofQ_neg,← ofQ_add,← ofQ_add]
    exact ⟨rfl,rfl⟩

private theorem orthoSource_reserve_add_out (p : N) (g : FFLateralSite) (x : H p) (b : R) (j : TreeN) :
    ffDRPFuelReserve p g (A p x (S p b (X p g j))) = ffDRPFuelReserve p g x := by
    unfold ffDRPFuelReserve
    apply congrArg (omegaHaarCompletion_energy p)
    have h : P p (ffDRPFuelVisible g) (S p b (X p g j)) = S p b (X p g j) := by
        rw [omegaHaarCompletion_reminimize_scale]
        exact congrArg (S p b) (ff_buffer_read_same p g.node g.arity g.out j)
    unfold omegaHaarCompletion_residual
    rw [omegaHaarCompletion_reminimize_add,h]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right]
    rw [add_comm (B p z x),add_comm (B p z (P p (ffDRPFuelVisible g) x)),add_sub_add_left]

theorem ff_drp_ortho_source_reserve (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a : R) :
    ffDRPFuelReserve p g (ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a)) =
        ffDRPFuelReserve p g (ffDRPFuelCell p g f o 𝟙 (ffDRPNext g f a 𝟘)) := by
    rw [ff_drp_ortho_source_load p g f hf]
    have h : ffDRPState p g f 𝟙 (ffDRPNext g f a 𝟘) [] [ffDRPEmit g f a 𝟘,𝟘] =
        A p (ffDRPFuelCell p g f o 𝟙 (ffDRPNext g f a 𝟘)) (S p (ffDRPEmit g f a 𝟘) (X p g i1)) := by
        simp only [ffDRPState,ffDRPFuelCell,ffDRPTrain,ffDRPBank,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
    rw [h,orthoSource_reserve_add_out]

theorem ff_drp_ortho_source_equal_reserve (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a : R) :
    ffDRPFuelReserve p g (ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a)) =
        ffDRPFuelReserve p g (ffDRPRun p g f drpN2 (ffDRPOrthoSource p g (-a))) := by
    rw [ff_drp_ortho_source_reserve p g f hf,ff_drp_ortho_source_reserve p g f hf]
    have h : ffDRPNext g f (-a) 𝟘 = -ffDRPNext g f a 𝟘 := by
        simp only [ffDRPNext,zero_mul,add_zero,neg_mul]
    rw [h]
    exact (ff_drp_fuel_phase_equal_preparation p g f o hf 𝟙 (ffDRPNext g f a 𝟘)).2.1

theorem ff_drp_ortho_source_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a : R) :
    let x := ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a)
    let e := B p (X p g i1) (ffRecordMixedStep p g f x)
    ffDRPFuelReserve p g x + -ffDRPFuelReserve p g (ffRecordMixedStep p g f x) = e*e + -𝟙 := by
    dsimp only
    rw [show ffRecordMixedStep p g f (ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a)) =
        ffDRPRun p g f drpN3 (ffDRPOrthoSource p g a) from rfl,ff_drp_ortho_source_read p g f hf]
    rw [show ffDRPRun p g f drpN3 (ffDRPOrthoSource p g a) =
        ffRecordMixedStep p g f (ffDRPRun p g f drpN2 (ffDRPOrthoSource p g a)) from rfl,
        ff_drp_ortho_source_load p g f hf]
    let t := ffDRPNext g f a 𝟘
    let x := ffDRPFuelCell p g f o 𝟙 t
    let b := ffDRPEmit g f a 𝟘
    have he : ffDRPState p g f 𝟙 t [] [b,𝟘] = A p x (S p b (X p g i1)) := by
        simp only [x,ffDRPState,ffDRPFuelCell,ffDRPTrain,ffDRPBank,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
    change ffDRPFuelReserve p g (ffDRPState p g f 𝟙 t [] [b,𝟘]) +
        -ffDRPFuelReserve p g (ffRecordMixedStep p g f (ffDRPState p g f 𝟙 t [] [b,𝟘])) = _
    rw [he,orthoSource_reserve_add_out]
    have hm : ffRecordMixedStep p g f (A p x (S p b (X p g i1))) =
        A p (ffRecordMixedStep p g f x) (S p b (X p g i2)) := by
        unfold ffRecordMixedStep
        rw [show omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out)
            (ffRecordForeign g f) (A p x (S p b (X p g i1))) = A p
              (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) x)
              (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out)
                (ffRecordForeign g f) (S p b (X p g i1))) from r247_iter_add_vec p _ _ TreeN.one x _,
            ff_lateral_limit_add]
        have hs : ffRecordMixedStep p g f (S p b (X p g i1)) = S p b (X p g i2) := by
            unfold ffRecordMixedStep
            rw [show omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out)
                (ffRecordForeign g f) (S p b (X p g i1)) = S p b
                  (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f)
                    (X p g i1)) from r247_iter_scale p _ _ TreeN.one _ b,
                ff_lateral_limit_scale]
            exact congrArg (S p b) (ff_record_mixed_passes_tail p g f hf o)
        exact congrArg (A p (ffRecordMixedStep p g f x)) hs
    rw [hm,orthoSource_reserve_add_out]
    have hb := ff_drp_fuel_release_exact_balance p g f hf 𝟙 t
    dsimp only at hb
    rw [ff_drp_fuel_output_matches_visible p g f hf,ff_drp_fuel_after_port p g f hf,
        ff_drp_fuel_visible_energy p g f i1 hf,one_mul] at hb
    rw [show x = ffDRPFuelCell p g f o 𝟙 t from rfl,ff_drp_fuel_after_port p g f hf]
    exact hb

#print axioms LocalStar.Rootless.ff_drp_ortho_source_gram
#print axioms LocalStar.Rootless.ff_drp_ortho_source_pair
#print axioms LocalStar.Rootless.ff_drp_ortho_source_dark
#print axioms LocalStar.Rootless.ff_drp_ortho_source_load
#print axioms LocalStar.Rootless.ff_drp_ortho_source_aperture
#print axioms LocalStar.Rootless.ff_drp_ortho_source_same_old_energy
#print axioms LocalStar.Rootless.ff_drp_ortho_source_read
#print axioms LocalStar.Rootless.ff_drp_ortho_source_binary_read
#print axioms LocalStar.Rootless.ff_drp_ortho_source_reserve
#print axioms LocalStar.Rootless.ff_drp_ortho_source_equal_reserve
#print axioms LocalStar.Rootless.ff_drp_ortho_source_balance
end LocalStar.Rootless
