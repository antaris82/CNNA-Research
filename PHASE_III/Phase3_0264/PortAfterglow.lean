import Phase3_0264.PortDischarge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless CNNA.PortDischarge

namespace CNNA.PortAfterglow

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "q" => ffDRPLoadWeight
local notation "c" => ffRecordSelfAmplitude

def retention (g : FFLateralSite) (f n : TreeN) : F :=
    let u := ffDRPLoadPower (c g f) n
    u*u

def visible (p : N) (g : FFLateralSite) (f : TreeN) (xs : List F) (a : F) (n : TreeN) : F :=
    E p (P p (ffDRPFuelVisible g) (ffDRPRun p g f n (advanced p g f xs a)))

def excess (p : N) (g : FFLateralSite) (f : TreeN) (xs : List F) (a : F) (n : TreeN) : F :=
    visible p g f xs a n + -(a*a + visible p g f xs 𝟘 n)

private theorem coast (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (n : TreeN) (t : F) (bs : List F) :
        ffDRPFuelReserve p g (ffDRPRun p g f n (ffDRPState p g f 𝟘 t [] bs)) =
            retention g f n * (t*t*q g f) := by
    induction n generalizing t bs with
    | nil =>
        change ffDRPFuelReserve p g (ffDRPState p g f 𝟘 t [] bs) = (𝟙*𝟙)*(t*t*q g f)
        rw [ff_drp_empty_inlet_reserve p g f hf,omegaHaarCompletion_energy_scale,
            ff_record_foreign_transverse_energy p g f hf,one_mul,one_mul]
        rfl
    | cons d n ih =>
        cases d
        have h : ffDRPState p g f 𝟘 t [] bs = ffDRPState p g f 𝟘 t [𝟘] bs := by
            simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
        rw [ffDRPRun,h,ff_drp_autonomous_round p g f hf,ih,ffDRPNext,zero_mul,zero_add]
        change retention g f n * ((t*c g f)*(t*c g f)*q g f) =
            ((ffDRPLoadPower (c g f) n * c g f)*(ffDRPLoadPower (c g f) n * c g f))*(t*t*q g f)
        unfold retention
        simp only [mul_assoc,mul_comm,mul_left_comm]

theorem remaining (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) (n : TreeN) :
        ffDRPFuelReserve p g (ffDRPRun p g f n (advanced p g f xs a)) =
            retention g f n * stock p g f xs a := by
    rw [full_step p g f hf,coast p g f hf,stock_exact p g f hf]

private theorem isometry (p : N) (g : FFLateralSite) (f n : TreeN) (x : V p) :
        E p (ffDRPRun p g f n x) = E p x := by
    induction n generalizing x with
    | nil => rfl
    | cons i n ih =>
        rw [ffDRPRun,ih]
        exact ff_record_mixed_global_energy p g f x TreeN.one

private theorem append_energy (xs : List F) (a : F) :
        ffDRPTrainInputEnergy (xs ++ [a]) = a*a + ffDRPTrainInputEnergy xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.cons_append,ffDRPTrainInputEnergy,ih,ffDRPTrainInputEnergy,add_left_comm]

theorem budget (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) (n : TreeN) :
        visible p g f xs a n + retention g f n * stock p g f xs a =
            a*a + E p (ffDRPTrain p g o xs) := by
    rw [← remaining p g f hf]
    unfold visible ffDRPFuelReserve
    rw [← omegaHaarCompletion_reminimize_pythagoras,isometry]
    unfold advanced prepared ffRecordMixedStep
    rw [ff_lateral_limit_energy,omegaHaarCompletion_responseStep_energy,isometry,
        ff_drp_train_input_energy_exact,ff_drp_train_input_energy_exact,append_energy]

theorem cumulative (p : N) (g : FFLateralSite) (f : TreeN)
        (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) (n : TreeN) :
        excess p g f xs a n = retention g f n * extra p g f xs a := by
    let d := a*a + visible p g f xs 𝟘 n
    let r := retention g f n * stock p g f xs a
    have h := budget p g f hf xs 𝟘 n
    rw [zero_mul,zero_add] at h
    apply add_right_cancel («c» := d+r)
    calc
        _ = visible p g f xs a n + r := by
            change (visible p g f xs a n + -d)+(d+r) = _
            rw [add_assoc,← add_assoc (-d),neg_add_cancel,zero_add]
        _ = a*a + E p (ffDRPTrain p g o xs) := budget p g f hf xs a n
        _ = _ := by
            unfold d r
            rw [add_comm (a*a+visible p g f xs 𝟘 n),← add_assoc,← left_distrib,
                causal_difference p g f hf,add_comm (retention g f n * stock p g f xs 𝟘),
                add_assoc,h]

local notation "e" => (fun k : TreeN => eps (K := QStar) k)

private theorem half_step :
        let b := e TreeN.one + e (s (s (s TreeN.one)))
        b*b ≤ e TreeN.one := by
    intro b
    have h₁ : e (s (s (s TreeN.one))) ≤ e (s (s TreeN.one)) :=
        eps_succ_le _
    have h₂ : e (s (s (s TreeN.one)) + s (s (s TreeN.one))) ≤ e (s (s TreeN.one)) :=
        eps_le_eps (by decide)
    have h := TOField.add_le_add h₁ h₂
    rw [eps_succ_add] at h
    have ha := TOField.add_le_add_left (e (s TreeN.one)) h
    rw [eps_succ_add] at ha
    unfold b
    rw [left_distrib,right_distrib,right_distrib,mul_comm (e (s (s (s TreeN.one)))) (e TreeN.one),
        add_assoc,← add_assoc (e TreeN.one * e (s (s (s TreeN.one)))),← eps_add,← eps_add,← eps_add]
    change e (s TreeN.one) +
        ((e (s (s (s (s TreeN.one)))) + e (s (s (s (s TreeN.one))))) +
         e (s (s (s TreeN.one)) + s (s (s TreeN.one)))) ≤ _
    rw [eps_succ_add]
    exact ha

private theorem binary_step (p : N) (g : FFLateralSite) (h : g.arity = o) :
        let t := c g TreeN.one * c g TreeN.one
        t ≤ 𝟙 ∧ t*t ≤ ofQ (e TreeN.one) := by
    intro t
    have hf : TreeN.PathLE g.arity TreeN.one := h ▸ TreeN.zero_le _
    have hw : 𝟙 + -t = sevenSixteenths :=
        (one_pulse p g TreeN.one hf 𝟘).2.1.symm.trans (binary p g h 𝟘).2.1
    have ht : t = ofQ (e TreeN.one + e (s (s (s TreeN.one)))) := by
        have hu := congrArg (fun x : F => 𝟙 + -x) hw
        rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add] at hu
        rw [hu]
        unfold sevenSixteenths
        change ofQ (𝟙 : QStar) + _ = _
        rw [← ofQ_neg,← ofQ_add]
        apply congrArg ofQ
        rw [neg_add,neg_neg,← add_assoc]
        have he : e TreeN.one + e TreeN.one = 𝟙 := (eps_succ_add o).trans eps_zero
        rw [← he,add_assoc (e TreeN.one) (e TreeN.one),add_neg_cancel,add_zero]
    constructor
    · have hq : (𝟘 : F) ≤ sevenSixteenths := by
          unfold sevenSixteenths
          have hh := TOField.add_le_add_right (-(e (s (s (s TreeN.one)))))
              (eps_le_eps (K := QStar) (m := TreeN.one) (n := s (s (s TreeN.one))) (by decide))
          rw [add_neg_cancel] at hh
          exact TreeR.ofQ_le_ofQ hh
      rw [← hw] at hq
      have hh := TreeR.add_le_add_right t hq
      rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
    · rw [ht,← ofQ_mul]
      exact TreeR.ofQ_le_ofQ half_step

theorem retention_step (g : FFLateralSite) (f n : TreeN) :
        retention g f (s n) = retention g f n * (c g f * c g f) := by
    let x := ffDRPLoadPower (c g f) n
    change (x*c g f)*(x*c g f) = (x*x)*(c g f*c g f)
    simp only [mul_assoc,mul_comm,mul_left_comm]

theorem retention_nonneg (g : FFLateralSite) (f n : TreeN) :
        𝟘 ≤ retention g f n := omegaReal_square_nonneg _

theorem binary_decay (p : N) (g : FFLateralSite) (h : g.arity = o)
        (k n : TreeN) (hn : TreeN.PathLE (k+k) n) :
        retention g TreeN.one n ≤ ofQ (e k) := by
    have hb := binary_step p g h
    have hs (i : TreeN) : retention g TreeN.one (s i) ≤ retention g TreeN.one i := by
        have hh := TreeR.mul_le_mul_of_nonneg_left (retention_nonneg g TreeN.one i) hb.1
        rw [retention_step]
        rwa [mul_one] at hh
    have hk : retention g TreeN.one (k+k) ≤ ofQ (e k) := by
        clear hn
        induction k with
        | nil =>
            change (𝟙 : F)*𝟙 ≤ ofQ (eps (K := QStar) o)
            rw [eps_zero,ofQ_one,one_mul]
            exact TreeR.le_refl _
        | cons d k ih =>
            cases d
            change retention g TreeN.one (s k + s k) ≤ ofQ (e (s k))
            rw [TreeN.succ_add,TreeN.add_succ,retention_step,retention_step,mul_assoc]
            apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left
                (retention_nonneg g TreeN.one (k+k)) hb.2)
            have he := TreeR.mul_le_mul_of_nonneg_left
                (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) TreeN.one)) ih
            rw [mul_comm (retention g TreeN.one (k+k))]
            rw [← ofQ_mul,← eps_add] at he
            exact he
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hn
    rw [hj]
    clear hj hn
    induction j with
    | nil =>
        change retention g TreeN.one (k+k+o) ≤ _
        rwa [TreeN.add_zero]
    | cons d j ih =>
        cases d
        change retention g TreeN.one (k+k+s j) ≤ _
        rw [TreeN.add_succ]
        exact TreeR.le_trans (hs _) ih

theorem release_decay (p : N) (g : FFLateralSite) (h : g.arity = o)
        (xs : List F) (a : F) (k n : TreeN) (hn : TreeN.PathLE (k+k) n) :
        excess p g TreeN.one xs a n ≤ ofQ (e k) * stock p g TreeN.one xs 𝟘 := by
    have hf : TreeN.PathLE g.arity TreeN.one := h ▸ TreeN.zero_le _
    rw [cumulative p g TreeN.one hf]
    apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left
        (retention_nonneg g TreeN.one n) (upper p g TreeN.one hf xs a))
    have hu : 𝟘 ≤ stock p g TreeN.one xs 𝟘 := omegaHaarCompletion_energy_nonneg p _
    rw [mul_comm,mul_comm (ofQ (e k))]
    exact TreeR.mul_le_mul_of_nonneg_left hu (binary_decay p g h k n hn)

theorem cumulative_limit (p : N) (g : FFLateralSite) (h : g.arity = o)
        (xs : List F) (a : F) (k : TreeN) :
        ∃ m : TreeN, ∀ n : TreeN, TreeN.PathLE m n →
            let z := excess p g TreeN.one xs a n
            z ≤ ofQ (e k) ∧ -z ≤ ofQ (e k) := by
    have hf : TreeN.PathLE g.arity TreeN.one := h ▸ TreeN.zero_le _
    let x := extra p g TreeN.one xs a
    obtain ⟨j,hj,hj'⟩ := TreeR.archimedean_abs x
    have hu : -x ≤ natR j := by
        have hp := TreeR.add_le_add_right ((-x) + natR j) (TreeR.le_of_lt hj')
        rw [← add_assoc x,add_neg_cancel,zero_add,add_left_comm,neg_add_cancel,add_zero] at hp
        exact hp
    refine ⟨(k+j)+(k+j),fun n hn => ?_⟩
    have hs (y : F) (hy : y ≤ natR j) : retention g TreeN.one n * y ≤ ofQ (e k) := by
        have hz : y ≤ ofQ (natCast (K := QStar) (twoPow j)) :=
            TreeR.le_trans hy (TreeR.ofQ_le_ofQ (natCast_le (TreeN.le_of_lt (lt_twoPow j))))
        apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (retention_nonneg g TreeN.one n) hz)
        have hc := TreeR.mul_le_mul_of_nonneg_left
            (TreeR.ofQ_le_ofQ (natCast_nonneg (K := QStar) (twoPow j))) (binary_decay p g h (k+j) n hn)
        rw [← ofQ_mul,natCast_twoPow_mul_eps_add] at hc
        rw [mul_comm]
        exact hc
    dsimp only
    rw [cumulative p g TreeN.one hf,← mul_neg]
    exact ⟨hs x (TreeR.le_of_lt hj),hs (-x) hu⟩

end CNNA.PortAfterglow
