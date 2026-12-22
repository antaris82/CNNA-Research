import BalanceCone
import BandLock
import ClockReadoutBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.BalanceCone CNNA.PaperFNativeSampling CNNA.ModeClock
namespace CNNA.CollisionMargin

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "G" => r173RotationUnit

theorem factor_balance (E P Q R : F) (h : form E P = form Q R) :
        (E+ -Q)*(E+Q) = (P+ -R)*(P+R) := by
    have a : (E+ -Q)*(E+Q)+ -( (P+ -R)*(P+R)) = form E P+ -form Q R := by
      let A := PE.var o
      let B := PE.var (s o)
      let D := PE.var (s (s o))
      let Z := PE.var (s (s (s o)))
      exact polyCheck_sound (lookup [E,P,Q,R]) (show polyCheck
        ((A+ -D)*(A+D)+ -((B+ -Z)*(B+Z))) ((A+B)*(A+ -B)+ -((D+Z)*(D+ -Z))) = true from by decide +kernel)
    rw [h,add_neg_cancel] at a
    exact eq_of_add_neg_eq_zero a

theorem native_speed_cap (b : TreeN) (q : C) (e : F) (h : CNNA.BandLock.onBand b q e) :
        shift b q ≤ cl104A b*e ∧ -shift b q ≤ cl104A b*e := by
    have hq : q.1*q.1+q.2*q.2=𝟙 := h.1
    have hm : gap b*gap b+cl104A b*cl104A b = 𝟙 := by
      rw [gap,r67C_id7,cl104_beta_sq]
    have he : e*e = shift b q*shift b q+gap b*gap b := h.2.2
    have hdiff : (cl104A b*e)*(cl104A b*e)+ -(shift b q*shift b q) =
        (cl104A b*cl104A b)*(gap b*gap b*(q.1*q.1)) := by
      rw [mul_mul_mul_comm (cl104A b) e (cl104A b), he,shift]
      have hex : (cl104A b*cl104A b)*((cl104A b*q.2)*(cl104A b*q.2)+gap b*gap b)+ -((cl104A b*q.2)*(cl104A b*q.2)) =
        (cl104A b*cl104A b)*(gap b*gap b*(q.1*q.1)) +
        (cl104A b*cl104A b)*((gap b*gap b+cl104A b*cl104A b+ -𝟙)*(q.2*q.2)+
            (gap b*gap b)*(𝟙+ -(q.1*q.1+q.2*q.2))) := by
        let A := PE.var o
        let M := PE.var (s o)
        let X := PE.var (s (s o))
        let Y := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [cl104A b,gap b,q.1,q.2]) (show polyCheck
          (A*A*((A*Y)*(A*Y)+M*M)+ -((A*Y)*(A*Y)))
          (A*A*(M*M*(X*X))+A*A*((M*M+A*A+ -PE.one)*(Y*Y)+M*M*(PE.one+ -(X*X+Y*Y)))) = true from by decide +kernel)
      rw [hex,hm,hq,add_neg_cancel,zero_mul,mul_zero,add_zero,mul_zero,add_zero]
    apply r67C_abs_le_of_sq_le _ _ (c109_mul_nonneg (TreeR.le_of_lt (native_outlet_amplitude_pos b)) (TreeR.le_of_lt h.2.1))
    apply c109_le_of_sub_nonneg
    rw [hdiff]
    exact c109_mul_nonneg (c109_mul_self_nonneg _) (c109_mul_nonneg (c109_mul_self_nonneg _) (c109_mul_self_nonneg _))

theorem native_amplitude_lt_one (b : TreeN) : cl104A b < 𝟙 := by
    have hs : cl104A b*cl104A b < 𝟙 := (native_outlet_survival_interval b).2
    have h : (𝟙+ -(cl104A b))*(𝟙+cl104A b) = 𝟙+ -(cl104A b*cl104A b) := by
      let A := PE.var o
      exact polyCheck_sound (lookup [cl104A b]) (show polyCheck
        ((PE.one+ -A)*(PE.one+A)) (PE.one+ -(A*A)) = true from by decide +kernel)
    have hp : 𝟘 < (𝟙 : F)+cl104A b := by
      have h0 := TreeR.add_lt_add_right (cl104A b) TreeR.zero_lt_one
      rw [zero_add] at h0
      exact TreeR.lt_trans (native_outlet_amplitude_pos b) h0
    have ht : 𝟘 < (𝟙+ -(cl104A b))*(𝟙+cl104A b) := by
      rw [h,TreeR.lt_def,neg_zero,add_zero]
      exact hs
    have hz := c109_pos_of_mul_pos hp ht
    rw [TreeR.lt_def,neg_zero,add_zero] at hz
    exact hz

theorem cap_pair (k A B p q : F)
        (ha : p ≤ k*A ∧ -p ≤ k*A) (hb : q ≤ k*B ∧ -q ≤ k*B) :
        p+q ≤ k*(A+B) ∧ -(p+q) ≤ k*(A+B) := by
    rw [left_distrib,neg_add]
    exact ⟨TreeR.add_le_add ha.1 hb.1,TreeR.add_le_add ha.2 hb.2⟩

theorem native_cap_mono (k : F) (b : TreeN) (q : C) (e : F)
        (h : CNNA.BandLock.onBand b q e) (hk : cl104A b ≤ k) :
        shift b q ≤ k*e ∧ -shift b q ≤ k*e := by
    have hc := native_speed_cap b q e h
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt h.2.1) hk
    rw [mul_comm e (cl104A b),mul_comm e k] at hh
    exact ⟨TreeR.le_trans hc.1 hh,TreeR.le_trans hc.2 hh⟩

theorem reverse_le {x y : F} (h : x ≤ y) : -y ≤ -x := by
    apply c109_le_of_sub_nonneg
    rw [neg_neg,add_comm]
    exact c109_sub_nonneg_of_le h

theorem split_cap (d h S P k u v : F) (hs : 𝟘 < S)
        (hu : 𝟘 ≤ u) (hv : 𝟘 ≤ v) (hh : h=u+ -v)
        (hf : d*S=h*P) (hp : P ≤ k*S) (hn : -P ≤ k*S) :
        d ≤ k*(u+v) ∧ -d ≤ k*(u+v) := by
    have h1 := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hu hp)
        (TreeR.mul_le_mul_of_nonneg_left hv hn)
    have h2 := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hu hn)
        (TreeR.mul_le_mul_of_nonneg_left hv hp)
    rw [mul_neg,← neg_mul,← right_distrib,← hh,← hf,← right_distrib,
        mul_comm (u+v) (k*S),mul_comm k S,mul_assoc,mul_comm d S] at h1
    have he : u*(-P)+v*P = -(h*P) := by
      rw [hh,right_distrib,neg_mul,neg_add,neg_neg,mul_neg]
    rw [he,← hf,← neg_mul,← right_distrib,mul_comm (u+v) (k*S),mul_comm k S,mul_assoc,
        mul_comm (-d) S] at h2
    exact ⟨CNNA.ClockReadoutBound.cancel_scale hs h1,CNNA.ClockReadoutBound.cancel_scale hs h2⟩

structure Sample where
    weight : F
    d : F
    pos : F
    neg : F

def summand (f : Sample → F) : List Sample → F
    | [] => 𝟘
    | x::xs => x.weight*f x+summand f xs

def budget (k : F) (x : Sample) : Prop :=
    𝟘 ≤ x.weight ∧ 𝟘 ≤ x.pos ∧ 𝟘 ≤ x.neg ∧
    x.d ≤ k*(x.pos+x.neg) ∧ -x.d ≤ k*(x.pos+x.neg)

theorem sum_bounds (k : F) (xs : List Sample)
        (h : ∀ x, x ∈ xs → budget k x) :
        summand Sample.d xs ≤ k*(summand Sample.pos xs+summand Sample.neg xs) ∧
        -summand Sample.d xs ≤ k*(summand Sample.pos xs+summand Sample.neg xs) := by
    induction xs with
    | nil =>
      rw [summand,summand,summand,add_zero,mul_zero,neg_zero]
      exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons x xs ih =>
      have hh := h x List.mem_cons_self
      have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have h1 := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hh.1 hh.2.2.2.1) ht.1
      have h2 := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hh.1 hh.2.2.2.2) ht.2
      have eq : x.weight*(k*(x.pos+x.neg))+k*(summand Sample.pos xs+summand Sample.neg xs) =
          k*((x.weight*x.pos+summand Sample.pos xs)+(x.weight*x.neg+summand Sample.neg xs)) := by
        rw [← mul_assoc,mul_comm x.weight k,mul_assoc,← left_distrib,left_distrib x.weight,add_add_add_comm]
      rw [eq] at h1 h2
      rw [mul_neg] at h2
      unfold summand
      rw [neg_add]
      exact ⟨h1,h2⟩

theorem sum_pos {x y : F} (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y := by
    have h := TreeR.add_lt_add_right y hx
    rw [zero_add] at h
    exact TreeR.lt_trans hy h

def atMode (b : TreeN) (q : C) (e : F) : CNNA.CollisionPhase.Mode :=
    ⟨traceHalf b q,shift b q,e⟩

theorem observed_mode_budget (b c : TreeN) (q r u v : C) (e f g h k w P N : F)
        (hq : CNNA.BandLock.onBand b q e) (hr : CNNA.BandLock.onBand c r f)
        (hu : CNNA.BandLock.onBand b u g) (hv : CNNA.BandLock.onBand c v h)
        (hb : cl104A b ≤ k) (hc : cl104A c ≤ k)
        (hm : CNNA.CollisionPhase.Match (atMode b q e) (atMode c r f) (atMode b u g) (atMode c v h))
        (hw : 𝟘 ≤ w) (hP : 𝟘 ≤ P) (hN : 𝟘 ≤ N)
        (hd : (shift b q+shift c r)+ -(shift b u+shift c v) = P+ -N) :
        budget k ⟨w,(e+f)+ -(g+h),P,N⟩ := by
    have he := total_product hm
        (CNNA.CollisionPhase.native_mode b q e hq.1 hq.2.2)
        (CNNA.CollisionPhase.native_mode c r f hr.1 hr.2.2)
        (CNNA.CollisionPhase.native_mode b u g hu.1 hu.2.2)
        (CNNA.CollisionPhase.native_mode c v h hv.1 hv.2.2)
    change form (e+f) (shift b q+shift c r) = form (g+h) (shift b u+shift c v) at he
    have hh := factor_balance _ _ _ _ he
    have hs : 𝟘 < (e+f)+(g+h) := CNNA.CollisionMargin.sum_pos
        (CNNA.CollisionMargin.sum_pos hq.2.1 hr.2.1) (CNNA.CollisionMargin.sum_pos hu.2.1 hv.2.1)
    have h1 := cap_pair k e f _ _ (native_cap_mono k b q e hq hb) (native_cap_mono k c r f hr hc)
    have h2 := cap_pair k g h _ _ (native_cap_mono k b u g hu hb) (native_cap_mono k c v h hv hc)
    have h3 := cap_pair k (e+f) (g+h) _ _ h1 h2
    exact ⟨hw,hP,hN,split_cap _ _ _ _ k P N hs hP hN hd hh h3.1 h3.2⟩

def margin (k u v : F) : F := (u+ -v)+ -(k*(u+v))

theorem margin_formula (k u v : F) :
        margin k u v = (𝟙+ -k)*(u+v)+ -(v+v) := by
    let K := PE.var o
    let U := PE.var (s o)
    let V := PE.var (s (s o))
    exact polyCheck_sound (lookup [k,u,v]) (show polyCheck
      ((U+ -V)+ -(K*(U+V))) ((PE.one+ -K)*(U+V)+ -(V+V)) = true from by decide +kernel)

theorem margin_positive_direction (k u v d : F)
        (h : d ≤ k*(u+v) ∧ -d ≤ k*(u+v)) :
        margin k u v ≤ (u+ -v)+ -d ∧ margin k u v ≤ (u+ -v)+d := by
    refine ⟨TreeR.add_le_add_left _ (reverse_le h.1),?_⟩
    have hh := reverse_le h.2
    rw [neg_neg] at hh
    exact TreeR.add_le_add_left _ hh

theorem margin_negative_direction (k u v d : F)
        (h : d ≤ k*(u+v) ∧ -d ≤ k*(u+v)) :
        margin k v u ≤ -(u+ -v)+ -d ∧ margin k v u ≤ -(u+ -v)+d := by
    rw [add_comm u v] at h
    rw [neg_add,neg_neg,add_comm (-u) v]
    exact margin_positive_direction k v u d h

theorem required_two_sided (k u v d B r K t : F)
        (h : d ≤ k*(u+v) ∧ -d ≤ k*(u+v))
        (hb : causal B r) (hc : causal K t)
        (hd : K+ -B=d) (hh : t+ -r=u+ -v) :
        (margin k u v ≤ B+B ∧ margin k u v ≤ K+K) ∧
        (margin k v u ≤ B+B ∧ margin k v u ≤ K+K) := by
    have ha := lower_bounds hb hc hd hh
    have hp := margin_positive_direction k u v d h
    have hn := margin_negative_direction k u v d h
    exact ⟨⟨TreeR.le_trans hp.1 ha.1.1,TreeR.le_trans hp.2 ha.1.2⟩,
        TreeR.le_trans hn.1 ha.2.1,TreeR.le_trans hn.2 ha.2.2⟩

theorem packet_required (k B r A t : F) (xs : List Sample)
        (hh : ∀ x, x ∈ xs → budget k x)
        (hb : causal B r) (hc : causal A t)
        (hd : A+ -B = summand Sample.d xs)
        (hj : t+ -r = summand Sample.pos xs+ -summand Sample.neg xs) :
        (margin k (summand Sample.pos xs) (summand Sample.neg xs) ≤ B+B ∧
         margin k (summand Sample.pos xs) (summand Sample.neg xs) ≤ A+A) ∧
        (margin k (summand Sample.neg xs) (summand Sample.pos xs) ≤ B+B ∧
         margin k (summand Sample.neg xs) (summand Sample.pos xs) ≤ A+A) :=
    required_two_sided _ _ _ _ _ _ _ _ (sum_bounds k xs hh) hb hc hd hj

open CNNA.ClockReadoutBound

theorem finite_margin {d h dobs hobs ed eh r : F}
        (hd : Enclosed d dobs ed) (hh : Enclosed h hobs eh)
        (hm : r+(eh+ed) ≤ hobs+ -dobs) (hp : r+(eh+ed) ≤ hobs+dobs) :
        r ≤ h+ -d ∧ r ≤ h+d := by
    have h1 := (enclose_add hh (enclose_neg hd)).2
    have h2 := (enclose_add hh hd).2
    constructor
    · have a := TreeR.add_le_add_right (-(eh+ed)) (TreeR.le_trans hm h1)
      rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at a
    · have a := TreeR.add_le_add_right (-(eh+ed)) (TreeR.le_trans hp h2)
      rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at a

end CNNA.CollisionMargin
