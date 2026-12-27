import Phase3_0269.SixArmBudget
import Phase3_0269.RealProtectedDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.RealProtectedDecision
namespace CNNA.TerminalScale

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "R" => nativeOutletSurvival

def diff (p : N) (c : SixArm.Site) (b : TreeN) (x : C) (n : TreeN) : F :=
    SixArm.score p c b (rotor b) plus (SixArm.prepare p c x) n +
        -SixArm.score p c b (rotor b) minus (SixArm.prepare p c x) n

theorem finite_difference (p : N) (c : SixArm.Site) (b : TreeN)
        (x : C) (hx : r173RotationUnit x) (n : TreeN) :
        diff p c b x n = (M (csq x) (FixedLimit.fixed b n)).2 := by
    obtain ⟨hl,hr⟩ := SixArm.snapshot p c b (rotor b) (rotor_unit b) x hx n
    rw [diff,hl,hr]
    exact FixedLimit.register_difference b n x

theorem terminal_difference (p : N) (c : SixArm.Site) (b : TreeN)
        (x : C) (hx : r173RotationUnit x) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        ConvergesTo (diff p c b x) (M (csq x) v).2 := by
    rw [funext (finite_difference p c b x hx)]
    exact (cconverges_const_mul (csq x) _ _ (fixed_moment_limit b _ v (rotor_unit b) hv)).2

theorem terminal_exists (p : N) (c : SixArm.Site) (b : TreeN)
        (x : C) (hx : r173RotationUnit x) :
        ∃ g, ConvergesTo (diff p c b x) g := by
    obtain ⟨v,hv,_⟩ := fixed_outlet_exists_unique b x (rotor b) (rotor_unit b)
    exact ⟨_,terminal_difference p c b x hx v hv⟩

theorem component_bound (x v : C) (hx : r173RotationUnit x) :
        (M (csq x) v).2 * (M (csq x) v).2 ≤ D v := by
    have hu : D (csq x) = 𝟙 := r173Rotation_mul_unit _ _ hx hx
    let y := M (csq x) v
    have h := TreeR.add_le_add_right (y.2*y.2) (c109_mul_self_nonneg y.1)
    rw [zero_add] at h
    change y.2*y.2 ≤ D y at h
    unfold y at h
    rw [r173Rotation_norm_mul,hu,one_mul] at h
    exact h

theorem moment_bound (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        D v ≤ 𝟙 + -R b := by
    rw [MomentGap.rotor_moment b v hv]
    have hr := TreeR.le_of_lt (native_outlet_survival_interval b).1
    have hb := TreeR.add_le_add_left (𝟙 : F) (c109_add_nonneg (c109_add_nonneg hr hr) hr)
    have hh := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg v) hb
    rw [add_zero,mul_one] at hh
    exact hh

theorem terminal_emission_bound (p : N) (c : SixArm.Site) (b : TreeN)
        (x : C) (hx : r173RotationUnit x) (g : F) (hg : ConvergesTo (diff p c b x) g) :
        g*g ≤ 𝟙+ -R b := by
    obtain ⟨v,hv,_⟩ := fixed_outlet_exists_unique b x (rotor b) (rotor_unit b)
    rw [TreeR.limit_unique hg (terminal_difference p c b x hx v hv)]
    exact TreeR.le_trans (component_bound x v hx) (moment_bound b v hv)

theorem four_nonneg : 𝟘 ≤ MomentGap.four := by
    have h := TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))
    exact c109_add_nonneg (c109_add_nonneg h h) (c109_add_nonneg h h)

theorem terminal_arity_bound (p : N) (c : SixArm.Site) (b : TreeN)
        (x : C) (hx : r173RotationUnit x) (g : F) (hg : ConvergesTo (diff p c b x) g) :
        g ≤ MomentGap.four*ofQ (c109T b) ∧ -g ≤ MomentGap.four*ofQ (c109T b) := by
    have he := ofQ_le_ofQ (c109_rational_bounds b).2.2.2.1
    rw [← FixedLimit.emission_eq,ofQ_mul,ofQ_mul] at he
    have h4 : MomentGap.four = (𝟙+𝟙 : F)*(𝟙+𝟙) := by
        rw [right_distrib,one_mul]
        rfl
    have h16 : ofQ c109Sixteen = MomentGap.four*MomentGap.four := by
        rw [h4,c109Sixteen,ofQ_mul,ofQ_mul,ofQ_add,ofQ_one]
    rw [h16,mul_mul_mul_comm MomentGap.four MomentGap.four] at he
    have ht := ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos b))
    rw [ofQ_zero] at ht
    exact r67C_abs_le_of_sq_le g _ (c109_mul_nonneg four_nonneg ht)
        (TreeR.le_trans (terminal_emission_bound p c b x hx g hg) he)

theorem terminal_vanishes (p : N) (c : SixArm.Site) (x : TreeN → C)
        (hx : ∀ b, r173RotationUnit (x b)) (g : TreeN → F)
        (hg : ∀ b, ConvergesTo (diff p c b (x b)) (g b)) : ConvergesTo g 𝟘 := by
    intro k
    refine ⟨twoPow (s (s k)),?_⟩
    intro b hb
    have hp : natCast (K := QStar) (twoPow (s (s k))) ≤ r249P b := by
        change natCast (K := QStar) (twoPow (s (s k))) ≤ natCast (s (s b))
        exact TOField.natCast_le (TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))))
    have he : ofQ (c109T b) ≤ (ofQ (eps (s (s k))) : F) :=
        ofQ_le_ofQ (TOField.inv_le_inv (natCast_twoPow_pos _) hp)
    have ht := TreeR.mul_le_mul_of_nonneg_left four_nonneg he
    have h4 : MomentGap.four * ofQ (eps (s (s k))) = (ofQ (eps k) : F) := by
        rw [MomentGap.four,right_distrib,right_distrib,one_mul,← ofQ_add,eps_succ_add,← ofQ_add,eps_succ_add]
    rw [h4] at ht
    obtain ⟨hl,hr⟩ := terminal_arity_bound p c b (x b) (hx b) (g b) (hg b)
    have hh := TreeR.add_le_add_left (g b) (TreeR.le_trans hr ht)
    rw [add_neg_cancel] at hh
    rw [zero_add]
    exact ⟨TreeR.le_trans hl ht,hh⟩

theorem moment_sq_vanishes (v : TreeN → C)
        (hv : ∀ b, MomentSpec (R b) (rotor b) (v b)) :
        ConvergesTo (fun b => D (v b)) 𝟘 := by
    have hu := TreeR.converges_mul (omegaRealConverges_constant (ofQ c109Sixteen))
        (TreeR.converges_mul native_inverse_arity_converges native_inverse_arity_converges)
    rw [zero_mul,mul_zero] at hu
    intro k
    obtain ⟨B,hB⟩ := hu k
    refine ⟨B,?_⟩
    intro b hb
    have he := ofQ_le_ofQ (c109_rational_bounds b).2.2.2.1
    rw [← FixedLimit.emission_eq,ofQ_mul,ofQ_mul] at he
    have hp := ofQ_le_ofQ (eps_nonneg (K:=QStar) k)
    rw [ofQ_zero] at hp
    exact ⟨TreeR.le_trans (moment_bound b (v b) (hv b)) (TreeR.le_trans he (hB b hb).1),
        c109_add_nonneg (norm_nonneg (v b)) hp⟩

theorem four_times (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        let e := scaleArity b * (𝟙+ -R b)
        let z := e * D v
        MomentGap.four * (scaleArity b * D v) = e + ((z+z)+z) := by
    intro e z
    have h : e = scaleArity b * (D v * (𝟙 + ((R b+R b)+R b))) :=
        congrArg (fun t => scaleArity b * t) (MomentGap.rotor_moment b v hv)
    unfold z
    have h' : MomentGap.four * (scaleArity b * D v) =
            scaleArity b * (D v * (𝟙 + ((R b+R b)+R b))) +
            ((e * D v + e * D v) + e * D v) := by
        unfold e MomentGap.four
        let A := PE.var o
        let V := PE.var (s o)
        let T := PE.var (s (s o))
        let J := PE.one
        let Z := A*(J+ -T)*V
        exact polyCheck_sound (lookup [scaleArity b,D v,R b]) (show polyCheck
            (((J+J)+(J+J))*(A*V))
            (A*(V*(J+((T+T)+T)))+((Z+Z)+Z)) = true from by decide +kernel)
    rw [← h] at h'
    exact h'

theorem quarter_four : (c109Half*c109Half)*MomentGap.four = 𝟙 := by
    have h : c109Half*(𝟙+𝟙)=𝟙 := by rw [left_distrib,mul_one,c109_half_double]
    have h4 : MomentGap.four = (𝟙+𝟙 : F)*(𝟙+𝟙) := by
        rw [right_distrib,one_mul]
        rfl
    rw [h4,mul_mul_mul_comm c109Half c109Half,h,one_mul]

theorem scaled_terminal_ceiling (v : TreeN → C)
        (hv : ∀ b, MomentSpec (R b) (rotor b) (v b)) :
        ConvergesTo (fun b => scaleArity b * D (v b)) MomentGap.four := by
    have ha := native_scaled_emission_limit
    have hz := TreeR.converges_mul ha (moment_sq_vanishes v hv)
    have ht := TreeR.converges_mul (omegaRealConverges_constant (c109Half*c109Half))
        (TreeR.converges_add ha (TreeR.converges_add (TreeR.converges_add hz hz) hz))
    have h16 : ofQ sixteenQ = MomentGap.four*MomentGap.four := by
        have h4 : MomentGap.four = (𝟙+𝟙 : F)*(𝟙+𝟙) := by
            rw [right_distrib,one_mul]
            rfl
        rw [h4,sixteenQ,fourQ,twoQ,ofQ_mul,ofQ_mul,ofQ_add,ofQ_one]
    rw [mul_zero,add_zero,add_zero,add_zero,h16,← mul_assoc,quarter_four,one_mul] at ht
    let e := fun b => scaleArity b * (𝟙+ -R b)
    have he : (fun b => scaleArity b * D (v b)) =
            (fun b => (c109Half*c109Half)*(e b +
            ((e b*D (v b)+e b*D (v b))+e b*D (v b)))) := by
        funext b
        unfold e
        rw [← four_times b (v b) (hv b),← mul_assoc,quarter_four,one_mul]
    rw [he]
    exact ht

theorem lock_reserve {l r k t : F}
        (ha : l+ -r ≤ t) (hb : -(l+ -r) ≤ t) (h : Locked l r k) : k < t := by
    rcases h with hl | hr
    · have hh := TreeR.add_lt_add_right (-r) hl
      rw [add_comm r k,add_assoc,add_neg_cancel,add_zero] at hh
      exact TreeR.lt_of_lt_of_le hh ha
    · have hh := TreeR.add_lt_add_right (-l) hr
      rw [add_comm l k,add_assoc,add_neg_cancel,add_zero] at hh
      rw [neg_add,neg_neg,add_comm] at hb
      exact TreeR.lt_of_lt_of_le hh hb

theorem finite_lock_bound (p : N) (c : SixArm.Site) (b : TreeN)
        (x : C) (hx : r173RotationUnit x) (n : TreeN) (k : F)
        (hl : Locked (SixArm.score p c b (rotor b) plus (SixArm.prepare p c x) n)
            (SixArm.score p c b (rotor b) minus (SixArm.prepare p c x) n) k) :
        k < FixedLimit.eight*ofQ (c109T b) := by
    have ht := ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos b))
    rw [ofQ_zero] at ht
    have h2 := c109_add_nonneg (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
        (TreeR.le_of_lt TreeR.zero_lt_one)
    have h8 : 𝟘 ≤ FixedLimit.eight := c109_mul_nonneg h2 (c109_mul_nonneg h2 h2)
    have hs : diff p c b x n * diff p c b x n ≤
            (FixedLimit.eight*ofQ (c109T b))*(FixedLimit.eight*ofQ (c109T b)) := by
        rw [finite_difference p c b x hx n]
        exact TreeR.le_trans (component_bound x _ hx) (FixedLimit.norm_le_eight_over_arity_sq b n)
    have hh := r67C_abs_le_of_sq_le _ _ (c109_mul_nonneg h8 ht) hs
    exact lock_reserve hh.1 hh.2 hl

end CNNA.TerminalScale
