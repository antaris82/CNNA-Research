import Phase3_0269.DarkBudgetComplete

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.DarkCost CNNA.DarkPath CNNA.QuietTerminal
namespace CNNA.DarkFiniteFinish

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => cl104A
local notation "T" => cl104Beta
local notation "R" => nativeOutletSurvival
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def fromAxes (p q : F) : C := ((p+q)*c109Half,(p+ -q)*c109Half)

theorem from_read (p q : F) : pos (fromAxes p q)=p ∧ negAxis (fromAxes p q)=q := by
    change (p+q)*c109Half+(p+ -q)*c109Half=p ∧
        (p+q)*c109Half+ -((p+ -q)*c109Half)=q
    rw [← right_distrib,← neg_mul,← right_distrib,neg_add,neg_neg,
        add_add_add_comm p q p,add_neg_cancel,add_zero,add_add_add_comm p q (-p),
        add_neg_cancel,zero_add,right_distrib,right_distrib,← left_distrib,← left_distrib,
        c109_half_double,mul_one,mul_one]
    exact ⟨rfl,rfl⟩

theorem read_from (z : C) : fromAxes (pos z) (negAxis z)=z := by
    have hh (t : F) : (t+t)*c109Half=t := by
        rw [right_distrib,← left_distrib,c109_half_double,mul_one]
    apply Prod.ext
    · change ((z.1+z.2)+(z.1+ -z.2))*c109Half=z.1
      rw [add_add_add_comm,add_neg_cancel,add_zero,hh]
    · change ((z.1+z.2)+ -(z.1+ -z.2))*c109Half=z.2
      rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,hh]

theorem axes_inj (x y : C) (hp : pos x=pos y) (hq : negAxis x=negAxis y) : x=y := by
    rw [← read_from x,hp,hq,read_from]

theorem inverses (b : TreeN) : ∃ i j : F, A b*i=𝟙 ∧ T b*j=𝟙 := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr (native_outlet_amplitude_pos b))
    obtain ⟨j,_,hj⟩ := positive_inverse (-T b) (beta_orientation b)
    refine ⟨i,-j,hi,?_⟩
    rw [mul_neg,← neg_mul,mul_comm (-(T b)),hj]

def first (b : TreeN) (i j : F) (z : C) : C :=
    fromAxes (j*(A b*pos z+ -(j*negAxis z))) (-(i*(T b*negAxis z)))

def second (j : F) (z : C) : C := fromAxes (j*(j*negAxis z)) 𝟘

theorem first_dark (b : TreeN) (i j : F) (hi : A b*i=𝟙) (hj : T b*j=𝟙) (z : C) :
        let v := collision b (rotor b) (z,first b i j z)
        negAxis v.2=𝟘 ∧ negAxis v.1=𝟘 ∧ pos v.1=(i*j)*negAxis z := by
    intro v
    obtain ⟨hp,hq⟩ := from_read (j*(A b*pos z+ -(j*negAxis z))) (-(i*(T b*negAxis z)))
    change pos (first b i j z)=_ at hp
    change negAxis (first b i j z)=_ at hq
    have hdark : T b*negAxis z+A b*negAxis (first b i j z)=𝟘 := by
        rw [hq,mul_neg,← mul_assoc,hi,one_mul,add_neg_cancel]
    have hz : A b*pos z+ -(T b*pos (first b i j z)) = j*negAxis z := by
        rw [hp,← mul_assoc,hj,one_mul,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    have hy : A b*negAxis z+ -(T b*negAxis (first b i j z))=i*negAxis z := by
        have h := (dark_back (A b) (T b) (negAxis z) (negAxis (first b i j z)) (unit b) hdark).1
        have hh := congrArg (fun t => i*t) h
        rw [← mul_assoc,mul_comm i (A b),hi,one_mul] at hh
        exact hh
    obtain ⟨hpos,hneg,hout⟩ := axes b z (first b i j z)
    refine ⟨hout.trans hdark,?_,?_⟩
    · rw [hneg,hz,hy,← mul_assoc,hi,one_mul,← mul_assoc,hj,one_mul,add_neg_cancel]
    · rw [hpos,hz,hy,← mul_assoc,← mul_assoc,← right_distrib]
      have h : A b*j+T b*i = i*j := by
          have hA : A b*j=(i*j)*(A b*A b) := by
              rw [mul_mul_mul_comm i j (A b) (A b),mul_comm i (A b),hi,one_mul,mul_comm j]
          have hT : T b*i=(i*j)*(T b*T b) := by
              rw [mul_mul_mul_comm i j (T b) (T b),mul_comm j (T b),hj,mul_one,mul_comm i]
          rw [hA,hT,← left_distrib,unit b,mul_one]
      rw [h]

theorem two_dark_finish (b : TreeN) (i j : F) (hi : A b*i=𝟙) (hj : T b*j=𝟙) (z : C) :
        let v := collision b (rotor b) (z,first b i j z)
        let w := collision b (rotor b) (v.1,second j z)
        negAxis v.2=𝟘 ∧ negAxis w.2=𝟘 ∧ w.1=czero := by
    intro v w
    obtain ⟨hd,hneg,hpos⟩ := first_dark b i j hi hj z
    obtain ⟨hp,hq⟩ := from_read (j*(j*negAxis z)) 𝟘
    change pos (second j z)=_ at hp
    change negAxis (second j z)=𝟘 at hq
    have hz : A b*pos v.1+ -(T b*pos (second j z))=𝟘 := by
        rw [hpos,hp,← mul_assoc,← mul_assoc,hi,one_mul,← mul_assoc,hj,one_mul,add_neg_cancel]
    have hy : A b*negAxis v.1+ -(T b*negAxis (second j z))=𝟘 := by
        rw [hneg,hq,mul_zero,mul_zero,neg_zero,add_zero]
    obtain ⟨h1,h2,h3⟩ := axes b v.1 (second j z)
    refine ⟨hd,?_,axes_inj _ _ ?_ ?_⟩
    · rw [h3,hneg,hq,mul_zero,mul_zero,add_zero]
    · rw [h1,hz,hy,mul_zero,mul_zero,add_zero]
      exact (add_zero 𝟘).symm
    · rw [h2,hz,hy,mul_zero,mul_zero,neg_zero,add_zero]
      change 𝟘 = 𝟘 + -𝟘
      rw [neg_zero,add_zero]


def cap (a k d : F) : F := ((sq a+sq a)+((sq k+sq k)+sq k))+sq d

def rest (a k d x y : F) : F :=
    ((sq (a*x+k*y)+((sq (k*x)+sq (k*x))+sq (k*x)))+sq (d*x))+
        (sq (a*y)+sq (a*y))

theorem cap_nonneg (a k d : F) : 𝟘 ≤ cap a k d :=
    c109_add_nonneg (c109_add_nonneg
        (c109_add_nonneg (c109_mul_self_nonneg a) (c109_mul_self_nonneg a))
        (c109_add_nonneg (c109_add_nonneg (c109_mul_self_nonneg k) (c109_mul_self_nonneg k)) (c109_mul_self_nonneg k)))
        (c109_mul_self_nonneg d)

theorem rest_nonneg (a k d x y : F) : 𝟘 ≤ rest a k d x y :=
    c109_add_nonneg (c109_add_nonneg (c109_add_nonneg (c109_mul_self_nonneg (a*x+k*y))
        (c109_add_nonneg (c109_add_nonneg (c109_mul_self_nonneg (k*x)) (c109_mul_self_nonneg (k*x)))
            (c109_mul_self_nonneg (k*x)))) (c109_mul_self_nonneg (d*x)))
        (c109_add_nonneg (c109_mul_self_nonneg (a*y)) (c109_mul_self_nonneg (a*y)))

theorem cap_identity (a k d x y : F) :
    cap a k d*(sq x+sq y) =
      ((sq (a*x+ -(k*y))+sq (-(d*y)))+sq (k*y))+rest a k d x y := by
    let a' := PE.var o
    let k' := PE.var (s o)
    let d' := PE.var (s (s o))
    let x' := PE.var (s (s (s o)))
    let y' := PE.var (s (s (s (s o))))
    let u := fun (t : PE) => t*t
    exact polyCheck_sound (lookup [a,k,d,x,y]) (show polyCheck
        (((u a'+u a')+((u k'+u k')+u k')+u d')*(u x'+u y'))
        (((u (a'*x'+ -(k'*y'))+u (-(d'*y')))+u (k'*y'))+
        (((u (a'*x'+k'*y')+((u (k'*x')+u (k'*x'))+u (k'*x')))+u (d'*x'))+
            (u (a'*y')+u (a'*y')))) = true from by decide +kernel)

def finishCap (b : TreeN) (i j : F) : F := cap (j*A b) (j*j) (i*T b)

theorem finish_cap (b : TreeN) (i j : F) (z : C) :
        D (first b i j z)+D (second j z) ≤ finishCap b i j*D z := by
    let x := pos z
    let y := negAxis z
    let a := j*A b
    let k := j*j
    let d := i*T b
    let C' := cap a k d
    obtain ⟨hp,hq⟩ := from_read (j*(A b*pos z+ -(j*negAxis z))) (-(i*(T b*negAxis z)))
    change pos (first b i j z)=_ at hp
    change negAxis (first b i j z)=_ at hq
    have hp' : pos (first b i j z)=a*x+ -(k*y) := by
        rw [hp,left_distrib,mul_neg,← mul_assoc,← mul_assoc]
    have hq' : negAxis (first b i j z)= -(d*y) := by
        rw [hq,← mul_assoc]
    obtain ⟨hp2,hq2⟩ := from_read (j*(j*negAxis z)) 𝟘
    change pos (second j z)=_ at hp2
    change negAxis (second j z)=𝟘 at hq2
    have hp2' : pos (second j z)=k*y := by rw [hp2,← mul_assoc]
    have h := cap_identity a k d x y
    have he : sq x+sq y=D z+D z := axis_energy z
    have h1 : sq (a*x+ -(k*y))+sq (-(d*y))=D (first b i j z)+D (first b i j z) := by
        rw [← hp',← hq']
        exact axis_energy _
    have h2 : sq (k*y)=D (second j z)+D (second j z) := by
        have h := axis_energy (second j z)
        rw [hp2',hq2,mul_zero,add_zero] at h
        exact h
    rw [he,left_distrib,h1,h2,← add_add_add_comm] at h
    let X := D (first b i j z)+D (second j z)
    let Y := C'*D z
    have hl : X+X≤Y+Y := by
        change C'*(D z)+C'*(D z)=X+X+rest a k d x y at h
        rw [h]
        have hn := TreeR.add_le_add_left (X+X) (rest_nonneg a k d x y)
        rw [add_zero] at hn
        exact hn
    change X ≤ Y
    apply TreeR.le_of_not_lt
    intro ht
    have h1 := TreeR.add_lt_add_right Y ht
    have h2 := TreeR.add_lt_add_right X ht
    rw [add_comm X Y] at h1
    exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le (TreeR.lt_trans h1 h2) hl)

theorem long_optimal_prefix (p : OmegaNode o) (c : SixArm.Site) (x v : TreeN → C)
        (hx : ∀ b, r173RotationUnit (x b))
        (hv : ∀ b, MomentSpec (R b) (rotor b) (v b)) (a : TreeN → Stream)
        (I : TreeN → F) (charge : ∀ b, (R b+R b)*I b=cost b (x b))
        (window : TreeN → TreeN) (hw : LongWindow window)
        (he : ∀ b n, inputPrefix (a b) n+cl104Pow (R b) n*I b=I b) :
        ConvergesTo (fun b => inputPrefix (a b) (window b)) 𝟙 :=
    DarkBudgetComplete.long_prefix_limit a I
        (DarkBudgetComplete.optimal_arity_limit p c x v hx hv I charge) window hw he


theorem no_loss_inlet (b : TreeN) (i : F) (hi : A b*i=𝟙) (z w : C)
        (hd : negAxis (collision b (rotor b) (z,w)).2=𝟘)
        (hb : bias b z w=𝟘) :
        w=DarkFeedback.control (rotor b) i c109Half z := by
    have hc := (DarkCost.axes b z w).2.2
    rw [hd] at hc
    have hn := congrArg (fun t => -(T b*negAxis z)+t) hc.symm
    rw [← add_assoc,neg_add_cancel,zero_add,add_zero] at hn
    have hq := congrArg (fun t => i*t) hn
    rw [← mul_assoc,mul_comm i (A b),hi,one_mul,mul_neg] at hq
    have hp := congrArg (fun t => t+T b*(A b*pos z+ -(T b*negAxis z))) hb
    rw [bias,add_assoc,neg_add_cancel,add_zero,zero_add] at hp
    change w=fromAxes (T b*(A b*pos z+ -(T b*negAxis z))) (-(i*(T b*negAxis z)))
    obtain ⟨hl,hr⟩ := from_read (T b*(A b*pos z+ -(T b*negAxis z))) (-(i*(T b*negAxis z)))
    exact axes_inj _ _ (hp.trans hl.symm) (hq.trans hr.symm)

theorem unique_optimal_history (b : TreeN) (w v : State) (hx : w.x=v.x)
        (hw : silent b w) (hv : silent b v)
        (hw' : ∀ n, bias b (bank b w n) (w.inlet n)=𝟘)
        (hv' : ∀ n, bias b (bank b v n) (v.inlet n)=𝟘) :
        ∀ n, bank b w n=bank b v n ∧ w.inlet n=v.inlet n := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr (native_outlet_amplitude_pos b))
    have step_unique (n : TreeN) (h : bank b w n=bank b v n) : w.inlet n=v.inlet n := by
        have h1 : negAxis (collision b (rotor b) (bank b w n,w.inlet n)).2=𝟘 := by
            rw [← at_tick]
            exact hw n
        have h2 : negAxis (collision b (rotor b) (bank b v n,v.inlet n)).2=𝟘 := by
            rw [← at_tick]
            exact hv n
        rw [no_loss_inlet b i hi _ _ h1 (hw' n),no_loss_inlet b i hi _ _ h2 (hv' n),h]
    intro n
    induction n with
    | nil => exact ⟨hx,step_unique o hx⟩
    | cons d n ih =>
        cases d
        have h : bank b w (s n)=bank b v (s n) := by
            have hh := at_tick b w n
            rw [ih.1,ih.2,← at_tick b v n] at hh
            exact congrArg Prod.fst hh
        exact ⟨h,step_unique (s n) h⟩

end CNNA.DarkFiniteFinish
