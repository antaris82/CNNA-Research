import Phase3_0269.DarkThreshold
import Phase3_0269.DarkGram
import Phase3_0269.TerminalScale
import Phase3_0269.FixedDark

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.DarkCost CNNA.DarkPath CNNA.QuietTerminal
namespace CNNA.DarkBudgetComplete

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "R" => nativeOutletSurvival
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion

def price (b : TreeN) (v x : C) (i : F) : F :=
    DarkGram.dot x (DarkGram.scale i (DarkGram.dual b v x)) + -D x

theorem price_cost (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v)
        (i : F) (hi : (R b+R b)*i=𝟙) (x : C) :
        price b v x i = i*cost b x := by
    rw [price,DarkGram.dot_scale,DarkGram.inverse_cost b v hv,left_distrib,← mul_assoc,
        mul_comm i (R b+R b),hi,one_mul,add_assoc,add_neg_cancel,add_zero]
        
theorem charge_double (b : TreeN) (I : F) : R b*(I+I)=(R b+R b)*I := by
    rw [left_distrib,right_distrib]

theorem price_charge (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v)
        (i : F) (hi : (R b+R b)*i=𝟙) (x : C) :
        (R b+R b)*price b v x i = cost b x := by
    rw [price_cost b v hv i hi,← mul_assoc,hi,one_mul]

theorem price_attainment (p : N) (c : SixArm.Site) (b : TreeN) (x v : C)
        (hv : MomentSpec (R b) (rotor b) v) (i : F) (hi : (R b+R b)*i=𝟙) :
        ∃ y : V p, let w := SixArm.read p c y
            w.x=x ∧ w.stored=(fun _ => czero) ∧ silent b w ∧
            (∀ n, bias b (bank b w n) (w.inlet n)=𝟘) ∧
            ConvergesTo (inputPrefix w.inlet) (price b v x i) ∧
            (∀ n, inputPrefix w.inlet n + cl104Pow (R b) n * price b v x i = price b v x i) ∧
            omegaHaarCompletion_pair p y y = DarkGram.dot x (DarkGram.scale i (DarkGram.dual b v x)) := by
    obtain ⟨y,I,hx,ht,hd,hz,hI,hc,he,hE⟩ := DarkFeedback.omega_attained p c b x
    have hh : I = price b v x i := by
        rw [price_cost b v hv i hi,← hc,charge_double,← mul_assoc,mul_comm i (R b+R b),hi,one_mul]
    rw [hh] at hI he hE
    refine ⟨y,hx,ht,hd,hz,hI,he,?_⟩
    rw [hE,price,add_left_comm,add_neg_cancel,add_zero]

theorem price_minimum (p : N) (c : SixArm.Site) (b : TreeN) (y : V p)
        (v : C) (hv : MomentSpec (R b) (rotor b) v)
        (i : F) (hi : (R b+R b)*i=𝟙) (hip : 𝟘 < i)
        (hd : silent b (SixArm.read p c y)) (I : F)
        (hI : ConvergesTo (inputPrefix (SixArm.read p c y).inlet) I) :
        price b v (SixArm.read p c y).x i ≤ I ∧
        (price b v (SixArm.read p c y).x i = I ↔
            ∀ n, bias b (bank b (SixArm.read p c y) n) ((SixArm.read p c y).inlet n)=𝟘) := by
    let w := SixArm.read p c y
    obtain ⟨J,hJ,hL,hE⟩ := DarkTerminal.omega_minimum p c b y hd
    have h := TreeR.limit_unique hJ hI
    rw [h] at hL hE
    change cost b w.x ≤ R b*(I+I) at hL
    have hL' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hip) hL
    rw [charge_double,← mul_assoc,mul_comm i (R b+R b),hi,one_mul,← price_cost b v hv i hi] at hL'
    refine ⟨hL',?_⟩
    constructor
    · intro he
      apply hE.mp
      rw [charge_double,← he,price_charge b v hv i hi]
    · intro he
      have hh := hE.mpr he
      rw [price_cost b v hv i hi, hh,charge_double,← mul_assoc,mul_comm i (R b+R b),hi,one_mul]

theorem prefix_limit (b : TreeN) (a : Stream) (I : F)
        (he : ∀ n, inputPrefix a n+cl104Pow (R b) n*I=I) :
        ConvergesTo (inputPrefix a) I := by
    have h := TreeR.converges_add (omegaRealConverges_constant I)
        (TreeR.converges_neg (TreeR.converges_mul (fixed_tail_limit b) (omegaRealConverges_constant I)))
    rw [zero_mul,neg_zero,add_zero] at h
    have hh (n : TreeN) : inputPrefix a n = I + -(cl104Pow (R b) n*I) := by
        calc
          inputPrefix a n = (inputPrefix a n+cl104Pow (R b) n*I) + -(cl104Pow (R b) n*I) := by
            rw [add_assoc,add_neg_cancel,add_zero]
          _ = _ := by rw [he n]
    rw [funext hh]
    exact h

theorem long_prefix_limit (a : TreeN → Stream) (I : TreeN → F)
        (hI : ConvergesTo I 𝟙) (window : TreeN → TreeN) (hw : LongWindow window)
        (he : ∀ b n, inputPrefix (a b) n+cl104Pow (R b) n*I b=I b) :
        ConvergesTo (fun b => inputPrefix (a b) (window b)) 𝟙 := by
    have h := TreeR.converges_add hI
        (TreeR.converges_neg (TreeR.converges_mul (diagonal_tail_limit window hw) hI))
    rw [zero_mul,neg_zero,add_zero] at h
    have hh (b : TreeN) : inputPrefix (a b) (window b) = I b + -(cl104Pow (R b) (window b)*I b) := by
        calc
          inputPrefix (a b) (window b) = (inputPrefix (a b) (window b)+cl104Pow (R b) (window b)*I b) + -(cl104Pow (R b) (window b)*I b) := by
            rw [add_assoc,add_neg_cancel,add_zero]
          _ = _ := by rw [he b (window b)]
    rw [funext hh]
    exact h


theorem survival_limit : ConvergesTo (fun b => R b) 𝟙 := by
    have hh := fixed_window_mass_limit (s o)
    have he : (fun b => sumRL (omegaChildPrefix (s o)) (outletMass (R b))) =
            (fun b => 𝟙 + -R b) := by
        funext b
        rw [outlet_mass_prefix,cl104_pow_succ,cl104_pow_zero,mul_one]
    rw [he] at hh
    have h := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg hh)
    rw [neg_zero,add_zero] at h
    have hr (b : TreeN) : 𝟙 + -(𝟙 + -R b) = R b := by
        rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [funext hr] at h
    exact h

theorem dual_form (b : TreeN) (v z : C) :
        DarkGram.dot z (DarkGram.dual b v z) = factor b*(D z + -gap z v) := by
    rw [DarkGram.dual,DarkGram.dot_scale,DarkGram.raw_form]
    apply congrArg (fun t => factor b*t)
    unfold QuietTerminal.gap csq r173RotationMul
    dsimp only
    let x := PE.var o
    let y := PE.var (s o)
    let p := PE.var (s (s o))
    let q := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [z.1,z.2,v.1,v.2]) (show polyCheck
        ((x*x+y*y)+((y*x+x*y)*(-p)+(x*x+ -(y*y))*(-q)))
        ((x*x+y*y)+ -((y*x+x*y)*p+(x*x+ -(y*y))*q)) = true from by decide +kernel)

theorem unscale_zero (q e : TreeN → F)
        (hq : ConvergesTo q (𝟙+𝟙))
        (he : ConvergesTo (fun b => q b*e b) 𝟘) : ConvergesTo e 𝟘 := by
    intro k
    obtain ⟨B,hB⟩ := hq o
    obtain ⟨A,hA⟩ := he k
    refine ⟨TreeN.maxN A B,?_⟩
    intro b hb
    have hq' := (hB b (TreeN.le_of_maxN_le_right hb)).2
    rw [eps_zero,ofQ_one] at hq'
    have hq1 : 𝟙 ≤ q b := by
        apply TreeR.le_of_not_lt
        intro h
        exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt hq' (TreeR.add_lt_add_right 𝟙 h))
    have hqp : 𝟘 < q b := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hq1
    have hk := ofQ_le_ofQ (eps_nonneg (K:=QStar) k)
    rw [ofQ_zero] at hk
    have hm := TreeR.mul_le_mul_of_nonneg_left hk hq1
    rw [mul_one,mul_comm (ofQ (eps k))] at hm
    obtain ⟨hup,hlo⟩ := hA b (TreeN.le_of_maxN_le_left hb)
    rw [zero_add] at hup
    constructor
    · rw [zero_add]
      apply TreeR.le_of_not_lt
      intro ht
      exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt (TreeR.le_trans hup hm)
          (TreeR.mul_lt_mul_of_pos_left hqp ht))
    · apply TreeR.le_of_not_lt
      intro ht
      have hh := TreeR.mul_lt_mul_of_pos_left hqp ht
      rw [left_distrib,mul_zero] at hh
      exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt (TreeR.le_trans hlo
          (TreeR.add_le_add_left (q b*e b) hm)) hh)

theorem optimal_arity_limit (p : N) (c : SixArm.Site) (x v : TreeN → C)
        (hx : ∀ b, r173RotationUnit (x b))
        (hv : ∀ b, MomentSpec (R b) (rotor b) (v b)) (I : TreeN → F)
        (hI : ∀ b, (R b+R b)*I b=cost b (x b)) : ConvergesTo I 𝟙 := by
    have hg := TerminalScale.terminal_vanishes p c x hx (fun b => gap (x b) (v b))
        (fun b => TerminalScale.terminal_difference p c b (x b) (hx b) (v b) (hv b))
    have hq := TreeR.converges_add survival_limit survival_limit
    have hf := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_add hq survival_limit)
    have hh := TreeR.converges_add
        (TreeR.converges_mul hf (TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
            (TreeR.converges_neg hg)))
        (TreeR.converges_neg (TreeR.converges_add hq hq))
    rw [neg_zero,add_zero,mul_one] at hh
    have hzero : (𝟙 + ((𝟙+𝟙)+𝟙) : F) + -((𝟙+𝟙)+(𝟙+𝟙)) = 𝟘 := by
        let u := PE.one
        exact polyCheck_sound (lookup ([] : List F)) (show polyCheck
            ((u+((u+u)+u))+ -((u+u)+(u+u))) PE.zero = true from by decide +kernel)
    rw [hzero] at hh
    have hform (b : TreeN) :
            (R b+R b)*(I b + -𝟙) =
            factor b*(𝟙+ -gap (x b) (v b)) + -((R b+R b)+(R b+R b)) := by
        have h := DarkGram.inverse_cost b (v b) (hv b) (x b)
        rw [dual_form,hx b,mul_one] at h
        have hc : cost b (x b) =
                factor b*(𝟙+ -gap (x b) (v b)) + -(R b+R b) := by
            rw [h,add_assoc,add_neg_cancel,add_zero]
        rw [left_distrib,mul_neg,mul_one,hI b,hc,add_assoc,← neg_add]
    have hdiff : ConvergesTo (fun b => I b + -𝟙) 𝟘 := by
        apply unscale_zero (fun b => R b+R b) _ hq
        rw [funext hform]
        exact hh
    have h := TreeR.converges_add hdiff (omegaRealConverges_constant (𝟙 : F))
    rw [zero_add] at h
    have hsame (b : TreeN) : I b + -𝟙 + 𝟙 = I b := by
        rw [add_assoc,neg_add_cancel,add_zero]
    rw [funext hsame] at h
    exact h

end CNNA.DarkBudgetComplete
