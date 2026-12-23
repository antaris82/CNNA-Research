import Phase3_0186.GenesisDRPReserveTrace

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

namespace CNNA.PortDischarge

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "q" => ffDRPLoadWeight
local notation "c" => ffRecordSelfAmplitude

def charge (g : FFLateralSite) (f : TreeN) (xs : List F) : F :=
    ffDRPFoldMemory g f xs 𝟘

def past (g : FFLateralSite) (f : TreeN) (xs : List F) : List F :=
    ffDRPFoldBank g f xs 𝟘 []

def prepared (p : N) (g : FFLateralSite) (f : TreeN) (xs : List F) (a : F) : V p :=
    ffDRPRun p g f (s (countL xs)) (ffDRPTrain p g o (xs ++ [a]))

def advanced (p : N) (g : FFLateralSite) (f : TreeN) (xs : List F) (a : F) : V p :=
    ffRecordMixedStep p g f (prepared p g f xs a)

def stock (p : N) (g : FFLateralSite) (f : TreeN) (xs : List F) (a : F) : F :=
    ffDRPFuelReserve p g (advanced p g f xs a)

def output (p : N) (g : FFLateralSite) (f : TreeN) (xs : List F) (a : F) : F :=
    let y := B p (ffLateralOut p g (s o)) (advanced p g f xs a)
    y*y

def extra (p : N) (g : FFLateralSite) (f : TreeN) (xs : List F) (a : F) : F :=
    output p g f xs a + -(a*a) + -output p g f xs 𝟘

def matched (g : FFLateralSite) (f : TreeN) (xs : List F) : F :=
    (charge g f xs * c g f) * ofQ (eps (K := QStar) TreeN.one)

private def inlet (p : N) (g : FFLateralSite) (f : TreeN) (t : F) (bs : List F)
        (a : F) : List F → V p
    | [] => ffDRPState p g f a t [] bs
    | x :: xs => ffDRPState p g f x t (xs ++ [a]) bs

private theorem deliver (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (t : F) (bs : List F) (a : F) :
        ffDRPRun p g f (countL xs) (inlet p g f t bs a xs) =
            ffDRPState p g f a (ffDRPFoldMemory g f xs t) [] (ffDRPFoldBank g f xs t bs) := by
    induction xs generalizing t bs with
    | nil => rfl
    | cons x xs ih =>
        rw [ff_drp_count_cons,show ∀ z, ffDRPRun p g f (s (countL xs)) z =
                ffDRPRun p g f (countL xs) (ffRecordMixedStep p g f z) from fun _ => rfl,
            inlet,ffDRPFoldMemory,ffDRPFoldBank,← ih]
        cases xs with
        | nil =>
            rw [List.nil_append,ff_drp_autonomous_round p g f hf]
            rfl
        | cons y ys =>
            rw [List.cons_append,ff_drp_autonomous_round p g f hf]
            rfl

theorem arrival (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        prepared p g f xs a = ffDRPState p g f a (charge g f xs) [] (past g f xs) := by
    unfold prepared charge past
    rw [← deliver p g f hf]
    change ffDRPRun p g f (countL xs)
        (ffRecordMixedStep p g f (ffDRPTrain p g o (xs ++ [a]))) = _
    apply congrArg (ffDRPRun p g f (countL xs))
    cases xs with
    | nil =>
        rw [List.nil_append,ff_drp_train_at_mouth,inlet]
        simp only [ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    | cons x xs =>
        rw [List.cons_append,ff_drp_train_at_mouth,inlet]
        simp only [ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem same_residual (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        R p (ffDRPFuelVisible g) (prepared p g f xs a) =
            S p (charge g f xs) (ffRecordTransverse p g f) := by
    rw [arrival p g f hf]
    let t := charge g f xs
    let x := ffDRPFuelCell p g f o a t
    let y := ffDRPBank p g o (past g f xs)
    have hy : P p (ffDRPFuelVisible g) y = y := (ff_drp_bank_fixed p g o _).1
    have hu : ffDRPState p g f a t [] (past g f xs) = A p x y := by
        unfold ffDRPState
        rw [show ffDRPTrain p g o [] = Z p from rfl,omegaHaarCompletion_zero_add]
        rfl
    rw [hu]
    unfold omegaHaarCompletion_residual
    rw [omegaHaarCompletion_reminimize_add,hy,
        show P p (ffDRPFuelVisible g) x = S p a (ffLateralOut p g o) from
            ff_drp_fuel_visible p g f o hf a t]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,add_sub_add_right]
    unfold x ffDRPFuelCell
    rw [omegaHaarCompletion_pair_add_right,add_comm (B p z (S p a _)),add_assoc,
        add_neg_cancel,add_zero]

theorem charged_energy (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        ffDRPFuelReserve p g (prepared p g f xs a) =
            charge g f xs * charge g f xs * q g f := by
    unfold ffDRPFuelReserve
    rw [same_residual p g f hf,omegaHaarCompletion_energy_scale,
        ff_record_foreign_transverse_energy p g f hf]
    rfl

theorem pump_balance (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        E p (ffDRPBank p g o (past g f xs)) + ffDRPFuelReserve p g (prepared p g f xs a) =
            E p (ffDRPTrain p g o xs) := by
    rw [ff_drp_load_bank_energy,charged_energy p g f hf,ff_drp_train_input_energy_exact]
    have h := ff_drp_reserve_trace_balance p g f hf xs 𝟘 []
    dsimp only at h
    rw [ffDRPTrainInputEnergy,zero_mul,zero_mul,add_zero,add_zero] at h
    exact h

private theorem pad (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        prepared p g f xs a = ffDRPState p g f a (charge g f xs) [𝟘] (past g f xs) := by
    rw [arrival p g f hf]
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem full_step (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        let t := charge g f xs
        advanced p g f xs a =
            ffDRPState p g f 𝟘 (ffDRPNext g f a t) [] (ffDRPEmit g f a t :: past g f xs) := by
    dsimp only [advanced]
    rw [pad p g f hf,ff_drp_autonomous_round p g f hf]

theorem output_exact (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        let y := ffDRPEmit g f a (charge g f xs)
        output p g f xs a = y*y := by
    dsimp only [output,advanced]
    rw [pad p g f hf,ff_drp_fixed_readout p g f hf]

theorem stock_exact (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        let u := ffDRPNext g f a (charge g f xs)
        stock p g f xs a = u*u*q g f := by
    dsimp only [stock]
    rw [full_step p g f hf,ff_drp_empty_inlet_reserve p g f hf,
        omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf]
    rfl

theorem balance (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        output p g f xs a + stock p g f xs a =
            a*a + ffDRPFuelReserve p g (prepared p g f xs a) := by
    rw [output_exact p g f hf,stock_exact p g f hf,charged_energy p g f hf]
    exact ff_drp_reserve_port_balance p g f hf a (charge g f xs)

theorem causal_difference (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        extra p g f xs a + stock p g f xs a = stock p g f xs 𝟘 := by
    have h := balance p g f hf xs a
    have h₀ := balance p g f hf xs 𝟘
    rw [charged_energy p g f hf] at h
    rw [charged_energy p g f hf,zero_mul,zero_add] at h₀
    apply add_left_cancel (a := output p g f xs 𝟘)
    unfold extra
    rw [← add_assoc,← add_assoc,add_comm (output p g f xs 𝟘),add_assoc _ (output p g f xs 𝟘),
        add_neg_cancel,add_zero,add_assoc,add_comm (-(a*a)),← add_assoc,h,h₀,add_comm (a*a),
        add_assoc,add_neg_cancel,add_zero]

theorem upper (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
        extra p g f xs a ≤ stock p g f xs 𝟘 := by
    have h : 𝟘 ≤ stock p g f xs a := omegaHaarCompletion_energy_nonneg p _
    have hh := TreeR.add_le_add_left (extra p g f xs a) h
    rw [add_zero,causal_difference p g f hf] at hh
    exact hh

private theorem scale_half (x : F) :
        x * ofQ (eps (K := QStar) TreeN.one) * omegaRealTwo = x := by
    have ht : ofQ (eps (K := QStar) TreeN.one) * omegaRealTwo = 𝟙 := by
        unfold omegaRealTwo
        rw [left_distrib,mul_one,← ofQ_add,show TreeN.one = s o from rfl,eps_succ_add o,eps_zero,ofQ_one]
    rw [mul_assoc,ht,mul_one]

theorem maximum (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) :
        let a := matched g f xs
        stock p g f xs a = 𝟘 ∧ extra p g f xs a = stock p g f xs 𝟘 := by
    intro a
    have h : stock p g f xs a = 𝟘 := by
        rw [stock_exact p g f hf]
        unfold ffDRPNext a matched
        rw [mul_neg,scale_half,neg_add_cancel,zero_mul,zero_mul]
    have h' := causal_difference p g f hf xs a
    rw [h,add_zero] at h'
    exact ⟨h,h'⟩

theorem reversed (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) :
        let d := stock p g f xs 𝟘
        stock p g f xs (-(matched g f xs)) = (d+d)+(d+d) := by
    dsimp only
    rw [stock_exact p g f hf,stock_exact p g f hf]
    unfold ffDRPNext matched
    rw [neg_mul_neg,scale_half,zero_mul,zero_add,right_distrib,left_distrib,
        right_distrib,right_distrib]

private theorem append_memory (g : FFLateralSite) (f : TreeN) (xs : List F) (t a : F) :
        ffDRPFoldMemory g f (xs ++ [a]) t = ffDRPNext g f a (ffDRPFoldMemory g f xs t) := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih =>
        rw [List.cons_append,ffDRPFoldMemory,ih,ffDRPFoldMemory]

theorem waiting (g : FFLateralSite) (f : TreeN) (xs : List F) (n : TreeN) :
        charge g f (xs ++ ffDRPRepeat 𝟘 n) = charge g f xs * ffDRPLoadPower (c g f) n := by
    induction n with
    | nil =>
        change charge g f (xs ++ []) = charge g f xs * 𝟙
        rw [List.append_nil,mul_one]
    | cons j n ih =>
        cases j
        change charge g f (xs ++ ffDRPRepeat 𝟘 (s n)) =
            charge g f xs * (ffDRPLoadPower (c g f) n * c g f)
        rw [ff_drp_repeat_append,← List.append_assoc]
        unfold charge at ih ⊢
        rw [append_memory,ffDRPNext,zero_mul,zero_add,ih,mul_assoc]

theorem delay_law (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (n : TreeN) :
        let ys := xs ++ ffDRPRepeat 𝟘 n
        let u := ffDRPLoadPower (c g f) n
        extra p g f ys (matched g f ys) = (u*u)*extra p g f xs (matched g f xs) := by
    dsimp only
    rw [(maximum p g f hf _).2,(maximum p g f hf _).2,stock_exact p g f hf,
        stock_exact p g f hf,waiting]
    unfold ffDRPNext
    simp only [zero_mul,zero_add,mul_assoc,mul_comm,mul_left_comm]

theorem filled_slot (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) :
        let a := matched g f xs
        let y := ffDRPEmit g f a (charge g f xs)
        advanced p g f xs a = ffDRPBank p g o (y :: past g f xs) := by
    intro a y
    have hz : ffDRPNext g f a (charge g f xs) = 𝟘 := by
        unfold ffDRPNext a matched
        rw [mul_neg,scale_half,neg_add_cancel]
    rw [full_step p g f hf,hz]
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    rfl

theorem retained (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (n : TreeN) :
        let a := matched g f xs
        let y := ffDRPEmit g f a (charge g f xs)
        ffDRPRun p g f n (advanced p g f xs a) = ffDRPBank p g n (y :: past g f xs) := by
    intro a y
    have h (j : TreeN) (bs : List F) :
            ffDRPRun p g f n (ffDRPBank p g j bs) = ffDRPBank p g (j+n) bs := by
        induction n generalizing j with
        | nil =>
            change ffDRPBank p g j bs = ffDRPBank p g (j+o) bs
            rw [TreeN.add_zero]
        | cons d n ih =>
            cases d
            change ffDRPRun p g f n (ffRecordMixedStep p g f (ffDRPBank p g j bs)) =
                ffDRPBank p g (j+s n) bs
            rw [ff_drp_bank_advance p g f hf,ih,TreeN.add_succ]
            rfl
    rw [filled_slot p g f hf]
    exact h o (y :: past g f xs)

theorem one_pulse (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (a : F) :
        let v := c g f
        let w := 𝟙 + -(v*v)
        matched g f [𝟙] = -v ∧
        ffDRPFuelReserve p g (prepared p g f [𝟙] a) = w ∧
        output p g f [𝟙] 𝟘 = w*w ∧
        output p g f [𝟙] (-v) = 𝟙 ∧
        extra p g f [𝟙] (-v) = (v*v)*w := by
    intro v w
    have ht : charge g f [𝟙] = -omegaRealTwo := by
        change ffDRPNext g f 𝟙 𝟘 = _
        rw [ffDRPNext,one_mul,zero_mul,add_zero]
    have hm : matched g f [𝟙] = -v := by
        unfold matched
        rw [ht,neg_mul,neg_mul,mul_comm omegaRealTwo, mul_assoc]
        have h : omegaRealTwo * ofQ (eps (K := QStar) TreeN.one) = 𝟙 := by
            have hh := scale_half 𝟙
            rw [one_mul,mul_comm] at hh
            exact hh
        rw [h,mul_one]
    have hq : omegaRealTwo * omegaRealTwo * q g f = w := by
        unfold w v
        have h := ff_drp_phase_prep_coeff_sum p g f hf
        rw [mul_assoc,← h,add_comm (c g f * c g f),add_assoc,add_neg_cancel,add_zero]
        rfl
    have hr (z : F) : ffDRPFuelReserve p g (prepared p g f [𝟙] z) = w := by
        rw [charged_energy p g f hf,ht,neg_mul_neg,hq]
    have hleak : output p g f [𝟙] 𝟘 = w*w := by
        rw [output_exact p g f hf,ht,ffDRPEmit,zero_mul,zero_add,neg_mul,neg_mul_neg]
        rw [← hq,mul_assoc omegaRealTwo omegaRealTwo]
        rfl
    have hmax := maximum p g f hf [𝟙]
    dsimp only at hmax
    rw [hm] at hmax
    have he := balance p g f hf [𝟙] (-v)
    rw [hmax.1,add_zero,neg_mul_neg,hr] at he
    have h₁ : v*v+w = 𝟙 := by
        unfold w
        rw [add_left_comm,add_neg_cancel,add_zero]
    rw [h₁] at he
    refine ⟨hm,hr a,hleak,he,?_⟩
    rw [hmax.2,stock_exact p g f hf,ffDRPNext,zero_mul,zero_add,ht,neg_mul,neg_mul_neg,← hq]
    simp only [mul_assoc,mul_comm,mul_left_comm]
    rfl

def threeQuarters : F := ofQ (𝟙 + -(eps (K := QStar) (s TreeN.one)))

def sevenSixteenths : F := ofQ (eps (K := QStar) TreeN.one + -(eps (s (s (s TreeN.one)))))

private theorem dyadic_gap {m n : TreeN} (h : TreeN.PathLT m n) :
        (𝟘 : F) < ofQ (eps (K := QStar) m + -(eps n)) := by
    have hu := TOField.add_lt_add_right (-(eps (K := QStar) n)) (eps_lt_of_lt h)
    rw [add_neg_cancel] at hu
    exact TreeR.ofQ_lt_ofQ hu

private theorem sq_gap (x : QStar) :
        𝟙 + -((𝟙 + -x)*(𝟙 + -x)) = (x+x) + -(x*x) := by
    rw [left_distrib,mul_one,right_distrib,one_mul,neg_mul_neg,neg_add,neg_add,
        neg_neg,neg_add,neg_neg,← add_assoc,← add_assoc,← add_assoc,add_neg_cancel,zero_add]

theorem binary (p : N) (g : FFLateralSite) (h : g.arity = o) (a : F) :
        let v := threeQuarters
        let w := sevenSixteenths
        matched g TreeN.one [𝟙] = v ∧
        ffDRPFuelReserve p g (prepared p g TreeN.one [𝟙] a) = w ∧
        output p g TreeN.one [𝟙] 𝟘 = w*w ∧
        output p g TreeN.one [𝟙] v = 𝟙 ∧
        extra p g TreeN.one [𝟙] v = (v*v)*w ∧
        𝟘 < output p g TreeN.one [𝟙] 𝟘 ∧
        𝟘 < extra p g TreeN.one [𝟙] v := by
    intro v w
    have hf : TreeN.PathLE g.arity TreeN.one := h ▸ TreeN.zero_le _
    have hv : -c g TreeN.one = v := by
        unfold v threeQuarters
        rw [(ff_drp_binary_ternary_coeffs g h).1,← ofQ_neg]
        change ofQ (-((𝟙+𝟙) * eps (K := QStar) (s (s TreeN.one)) + -𝟙)) = _
        rw [right_distrib,one_mul,eps_succ_add,neg_add,neg_neg,add_comm]
    have hw : 𝟙 + -(c g TreeN.one * c g TreeN.one) = w := by
        rw [← neg_mul_neg (c g TreeN.one) (c g TreeN.one),hv]
        unfold w v threeQuarters sevenSixteenths
        change ofQ (𝟙 : QStar) + _ = _
        rw [← ofQ_mul,← ofQ_neg,← ofQ_add,sq_gap,eps_succ_add,← eps_add]
        rfl
    have hp : 𝟘 < v := by
        have hh := dyadic_gap (TreeN.zero_lt_succ TreeN.one)
        rw [eps_zero] at hh
        exact hh
    have hq : 𝟘 < w :=
        dyadic_gap (m := TreeN.one) (n := s (s (s TreeN.one))) (by decide)
    have he := one_pulse p g TreeN.one hf a
    dsimp only at he
    rw [hv,hw,show c g TreeN.one * c g TreeN.one = v*v by rw [← hv,neg_mul_neg]] at he
    obtain ⟨hm,hr,hl,ho,hd⟩ := he
    refine ⟨hm,hr,hl,ho,hd,?_,?_⟩
    · rw [hl]
      exact TreeR.mul_pos hq hq
    · rw [hd]
      exact TreeR.mul_pos (TreeR.mul_pos hp hp) hq

end CNNA.PortDischarge
