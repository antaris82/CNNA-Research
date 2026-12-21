import ModeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock CNNA.PaperFNativeSampling
namespace CNNA.BandLock

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def positive (x : C) : Prop := G x ∧ 𝟘 < x.2

private theorem sum_pos {a b : F} (ha : 𝟘 < a) (hb : 𝟘 < b) : 𝟘 < a+b := by
    have h := TreeR.add_lt_add_right b ha
    rw [zero_add] at h
    exact TreeR.lt_trans hb h

theorem cross_phase {x y u v : C} (hy : G y) (hv : G v) (hw : M x y = M u v) :
        M u (I y) = M x (I v) := by
    have h : M u (I y) = M (M u v) (M (I y) (I v)) := by
        rw [r173Rotation_mul_assoc, r173Rotation_mul_comm (I y),
            CNNA.JointStep.cancel_turn v hv]
    rw [h,← hw,r173Rotation_mul_assoc,CNNA.JointStep.cancel_turn y hy]

theorem time_balance {x y u v : C} (hy : G y) (hv : G v) (hw : M x y = M u v) :
        (u.1+ -x.1)*(v.2+y.2)+(v.1+ -y.1)*(u.2+x.2) = 𝟘 := by
    have hi := congrArg Prod.snd hw
    have hc := congrArg Prod.snd (cross_phase hy hv hw)
    change x.2*y.1+x.1*y.2 = u.2*v.1+u.1*v.2 at hi
    change u.2*y.1+u.1*(-y.2) = x.2*v.1+x.1*(-v.2) at hc
    have h : (u.1+ -x.1)*(v.2+y.2)+(v.1+ -y.1)*(u.2+x.2)
            = ((u.2*v.1+u.1*v.2)+ -(x.2*y.1+x.1*y.2))+
              ((x.2*v.1+x.1*(-v.2))+ -(u.2*y.1+u.1*(-y.2))) := by
        let A := PE.var o
        let B := PE.var (s o)
        let H := PE.var (s (s o))
        let J := PE.var (s (s (s o)))
        let U := PE.var (s (s (s (s o))))
        let V := PE.var (s (s (s (s (s o)))))
        let P := PE.var (s (s (s (s (s (s o))))))
        let Q := PE.var (s (s (s (s (s (s (s o)))))))
        exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2,u.1,u.2,v.1,v.2]) (show polyCheck
            ((U+ -A)*(Q+J)+(P+ -H)*(V+B))
            (((V*P+U*Q)+ -(B*H+A*J))+((B*P+A*(-Q))+ -(V*H+U*(-J)))) = true from by decide +kernel)
    rw [h,hi,hc,add_neg_cancel,add_neg_cancel,zero_add]

theorem parallel_lock {x y u v : C} (hx : positive x) (hy : positive y)
        (hu : positive u) (hv : positive v) (hw : M x y = M u v)
        (hh : u.1+ -x.1 = v.1+ -y.1) : u.1 = x.1 ∧ v.1 = y.1 := by
    have h := time_balance hy.1 hv.1 hw
    have hp := sum_pos (sum_pos hv.2 hy.2) (sum_pos hu.2 hx.2)
    rw [← hh,← left_distrib,mul_comm] at h
    have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne (TreeR.ne_of_apart (Or.inr hp)) h
    exact ⟨eq_of_add_neg_eq_zero hz,eq_of_add_neg_eq_zero (hh.symm.trans hz)⟩

theorem square_split (x y : C) :
        (x.1+ -y.1)*(x.1+ -y.1)+(x.2+y.2)*(x.2+y.2) =
            D x + D y + -((M x y).1+(M x y).1) := by
    let A := PE.var o
    let B := PE.var (s o)
    let H := PE.var (s (s o))
    let J := PE.var (s (s (s o)))
    let R := A*H+ -(B*J)
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        ((A+ -H)*(A+ -H)+(B+J)*(B+J))
        ((A*A+B*B)+(H*H+J*J)+ -(R+R)) = true from by decide +kernel)

theorem space_square {x y u v : C} (hx : D x = D u) (hy : D y = D v)
        (hk : M x y = M u v) (hp : x.2+y.2 = u.2+v.2) :
        (x.1+ -y.1)*(x.1+ -y.1) = (u.1+ -v.1)*(u.1+ -v.1) := by
    have h := square_split x y
    rw [hx,hy,hk,hp,← square_split u v] at h
    exact add_right_cancel h


private theorem delta_eq {a b c d : F} (h : a+ -b = c+ -d) : c+ -a = d+ -b := by
    have t : (c+ -a)+ -(d+ -b) = (c+ -d)+ -(a+ -b) := by
        rw [neg_add,neg_add,add_add_add_comm]
    apply eq_of_add_neg_eq_zero
    rw [t,h,add_neg_cancel]

theorem trace_sum {x y u v : C} (hx : positive x) (hy : positive y)
        (hu : positive u) (hv : positive v) (hw : M x y = M u v)
        (hd : (x.1+ -y.1)*(x.1+ -y.1) = (u.1+ -v.1)*(u.1+ -v.1)) :
        x.1+y.1 = u.1+v.1 := by
    apply TreeR.eq_of_not_not_eq
    intro hn
    let a := x.1+ -y.1
    let b := u.1+ -v.1
    have hne : a + -b ≠ 𝟘 := by
        intro h
        obtain ⟨hl,hr⟩ := parallel_lock hx hy hu hv hw (delta_eq (eq_of_add_neg_eq_zero h))
        exact hn (by rw [hl,hr])
    have hdiff : (a+ -b)*(a+b) = 𝟘 := by
        rw [right_distrib,neg_mul,left_distrib a a b,left_distrib b a b,mul_comm b a,show a*a=b*b from hd,
            add_comm (b*b),add_neg_cancel]
    have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne hne hdiff
    have hh : y.1+ -x.1 = u.1+ -v.1 := by
        apply eq_of_add_neg_eq_zero
        change y.1+ -x.1+ -b = 𝟘
        have hnz := congrArg (fun r : F => -r) hz
        change -(x.1+ -y.1+b) = -𝟘 at hnz
        rw [neg_add,neg_add,neg_neg,neg_zero,add_comm (-x.1)] at hnz
        exact hnz
    have hw' : M y x = M u v := by rw [r173Rotation_mul_comm y x,hw]
    obtain ⟨hl,hr⟩ := parallel_lock hy hx hu hv hw' (delta_eq hh)
    exact hn (by rw [hl,hr,add_comm])

theorem weighted_re (x y : C) :
        D y*x.1 + D x*y.1 = (M x y).1*(x.1+y.1)+(M x y).2*(x.2+y.2) := by
    let A := PE.var o
    let B := PE.var (s o)
    let H := PE.var (s (s o))
    let J := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        ((H*H+J*J)*A+(A*A+B*B)*H)
        ((A*H+ -(B*J))*(A+H)+(B*H+A*J)*(B+J)) = true from by decide +kernel)

theorem weighted_im (x y : C) :
        D y*x.2 + D x*y.2 = (M x y).2*(x.1+y.1)+ -((M x y).1*(x.2+y.2)) := by
    let A := PE.var o
    let B := PE.var (s o)
    let H := PE.var (s (s o))
    let J := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        ((H*H+J*J)*B+(A*A+B*B)*J)
        ((B*H+A*J)*(A+H)+ -((A*H+ -(B*J))*(B+J))) = true from by decide +kernel)

theorem weighted_cancel {a b x y u v : F} (hne : a ≠ b) (hs : x+y = u+v)
        (hw : a*x+b*y = a*u+b*v) : x = u ∧ y = v := by
    have hz : a+ -b ≠ 𝟘 := fun h => hne (eq_of_add_neg_eq_zero h)
    have h (r t : F) : a*r+b*t+ -(b*(r+t)) = (a+ -b)*r := by
        rw [left_distrib,neg_add,add_add_add_comm,add_neg_cancel,add_zero,right_distrib,neg_mul]
    have he : x = u := TreeR.mul_left_cancel_of_ne hz (by rw [← h x y,← h u v,hw,hs])
    rw [he] at hs
    exact ⟨he,add_left_cancel hs⟩

theorem space_lock {x y u v : C} (hx : D x = D u) (hy : D y = D v)
        (hk : M x y = M u v) (hp : x.2+y.2 = u.2+v.2)
        (ht : x.1+y.1 = u.1+v.1) (hne : D x ≠ D y) : x = u ∧ y = v := by
    have hr : D y*x.1 + D x*y.1 = D y*u.1 + D x*v.1 := by
        rw [weighted_re,hx,hy,hk,ht,hp,weighted_re]
    have hi : D y*x.2 + D x*y.2 = D y*u.2 + D x*v.2 := by
        rw [weighted_im,hx,hy,hk,ht,hp,weighted_im]
    obtain ⟨ha,hb⟩ := weighted_cancel (Ne.symm hne) ht hr
    obtain ⟨hc,hd⟩ := weighted_cancel (Ne.symm hne) hp hi
    exact ⟨Prod.ext ha hc, Prod.ext hb hd⟩


def spatial (b : TreeN) (q : C) : C := (traceHalf b q,shift b q)
def temporal (b : TreeN) (q : C) (e : F) : C := (traceHalf b q,e)

def onBand (b : TreeN) (q : C) (e : F) : Prop :=
    G q ∧ 𝟘 < e ∧ shell (shift b q) (gap b) e

theorem on_time {b : TreeN} {q : C} {e : F} (h : onBand b q e) :
        positive (temporal b q e) := by
    refine ⟨?_,h.2.1⟩
    change traceHalf b q*traceHalf b q+e*e=𝟙
    rw [show e*e=shift b q*shift b q+gap b*gap b from h.2.2]
    exact unit_symbol b q h.1

theorem spatial_norm (b : TreeN) {q : C} (hq : G q) :
        D (spatial b q) = nativeOutletSurvival b := by
    change cl104A b*q.1*(cl104A b*q.1)+cl104A b*q.2*(cl104A b*q.2) = _
    change q.1*q.1+q.2*q.2 = 𝟙 at hq
    rw [mul_mul_mul_comm (cl104A b) q.1 (cl104A b),mul_mul_mul_comm (cl104A b) q.2 (cl104A b),
        ← left_distrib,hq,mul_one]
    rfl

theorem spatial_injective (b : TreeN) {q r : C} (h : spatial b q = spatial b r) : q = r := by
    have ha := TreeR.ne_of_apart (Or.inr (native_outlet_amplitude_pos b))
    exact Prod.ext (TreeR.mul_left_cancel_of_ne ha (congrArg Prod.fst h))
        (TreeR.mul_left_cancel_of_ne ha (congrArg Prod.snd h))

theorem spatial_mul (b c : TreeN) (q r : C) :
        M (spatial b q) (spatial c r) = scale (cl104A b*cl104A c) (M q r) := by
    unfold spatial shift traceHalf scale r173RotationMul
    dsimp only
    apply Prod.ext
    · dsimp only
      rw [mul_mul_mul_comm (cl104A b) q.1 (cl104A c),mul_mul_mul_comm (cl104A b) q.2 (cl104A c),
        left_distrib,mul_neg]
    · dsimp only
      rw [mul_mul_mul_comm (cl104A b) q.2 (cl104A c),mul_mul_mul_comm (cl104A b) q.1 (cl104A c),
        left_distrib]

theorem same_energy {b : TreeN} {q : C} {e f : F} (he : onBand b q e) (hf : onBand b q f) :
        e = f := by
    have h : e*e = f*f := he.2.2.trans hf.2.2.symm
    have hz : (e+f)*(e+ -f) = 𝟘 := by
        rw [left_distrib,mul_neg,right_distrib,right_distrib,mul_comm f e,h,add_comm (f*f),add_neg_cancel]
    exact eq_of_add_neg_eq_zero
        (TreeR.eq_zero_of_mul_eq_zero_of_ne (TreeR.ne_of_apart (Or.inr (sum_pos he.2.1 hf.2.1))) hz)

theorem lock_of_separation {b c : TreeN} {q r u v : C} {e f g h : F}
        (hq : onBand b q e) (hr : onBand c r f) (hu : onBand b u g) (hv : onBand c v h)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal c r f) = M (temporal b u g) (temporal c v h))
        (hp : shift b q+shift c r = shift b u+shift c v)
        (hs : nativeOutletSurvival b ≠ nativeOutletSurvival c) :
        q = u ∧ r = v ∧ e = g ∧ f = h := by
    have h1 := (spatial_norm b hq.1).trans (spatial_norm b hu.1).symm
    have h2 := (spatial_norm c hr.1).trans (spatial_norm c hv.1).symm
    have h3 : M (spatial b q) (spatial c r) = M (spatial b u) (spatial c v) := by
        rw [spatial_mul,hk,spatial_mul]
    have h4 : D (spatial b q) ≠ D (spatial c r) := by
        rw [spatial_norm b hq.1,spatial_norm c hr.1]
        exact hs
    have hd := space_square h1 h2 h3 hp
    have ht := trace_sum (on_time hq) (on_time hr) (on_time hu) (on_time hv) hw
        hd
    obtain ⟨hx,hy⟩ := space_lock h1 h2 h3 hp ht h4
    have huq := spatial_injective b hx
    have hvr := spatial_injective c hy
    subst u
    subst v
    exact ⟨rfl,rfl,same_energy hq hu,same_energy hr hv⟩


private theorem qne {x : QStar} (h : 𝟘 < x) : x ≠ 𝟘 :=
    Ne.symm (TOField.ne_of_lt h)

private theorem qplus {x y : QStar} (hx : 𝟘 < x) (hy : 𝟘 ≤ y) : 𝟘 < x+y :=
    TOField.lt_of_lt_of_le hx (TOField.le_add_of_nonneg_right hy)

private theorem qbound (b c : TreeN) : (𝟘 : QStar) ≤ 𝟙+ -(c109T b+c109T c) := by
    apply TOField.sub_nonneg_of_le
    rcases TOField.le_total (c109T b) (c109T c) with h | h
    · exact TOField.le_trans (TOField.add_le_add_right _ h) (TOField.le_of_sub_nonneg (c109_one_sub_two_t c))
    · exact TOField.le_trans (TOField.add_le_add_left _ h) (TOField.le_of_sub_nonneg (c109_one_sub_two_t b))

theorem tick_injective {b c : TreeN} (h : c109T b = c109T c) : b = c := by
    have hu (j : TreeN) : c109T j*r249P j = 𝟙 :=
        TField.inv_mul_cancel' (qne (TOField.natCast_pos (TreeN.zero_lt_succ _)))
    have he : r249P b = r249P c :=
        TField.mul_left_cancel' (qne (c109_t_pos b)) (by rw [hu,h,hu])
    exact TreeN.succ_injective (TreeN.succ_injective (TOField.natCast_injective he))

theorem lambda_injective {b c : TreeN} (h : ffGapAdjacent b = ffGapAdjacent c) : b = c := by
    let x := c109T b
    let y := c109T c
    let d := x*y+(x+y)*(𝟙+ -(x+y))
    have hd : 𝟘 < d :=
        qplus (TOField.mul_pos (c109_t_pos b) (c109_t_pos c))
          (TOField.mul_nonneg (c109_q_add_nonneg (TOField.le_of_lt (c109_t_pos b))
            (TOField.le_of_lt (c109_t_pos c))) (qbound b c))
    have hf : d*(x+ -y) = ffGapAdjacent b + -ffGapAdjacent c := by
        rw [c109_lam_t,c109_lam_t]
        let X := PE.var o
        let Y := PE.var (s o)
        exact polyCheck_sound (lookup [x,y]) (show polyCheck
            ((X*Y+(X+Y)*(PE.one+ -(X+Y)))*(X+ -Y))
            (X*X*(PE.one+ -X)+ -(Y*Y*(PE.one+ -Y))) = true from by decide +kernel)
    rw [h,add_neg_cancel] at hf
    exact tick_injective (eq_of_add_neg_eq_zero (TField.eq_zero_of_mul_eq_zero_left (qne hd) hf))

private theorem lambda_short (b : TreeN) : ffGapAdjacent b < c109T b := by
    let x := c109T b
    have hx : 𝟘 < x := c109_t_pos b
    have he : 𝟘 ≤ 𝟙+ -x := by
        have h := c109_q_add_nonneg (c109_one_sub_two_t b) (TOField.le_of_lt hx)
        change 𝟘 ≤ 𝟙 + -(x+x)+x at h
        rw [neg_add,add_assoc,add_assoc,neg_add_cancel,add_zero] at h
        exact h
    have hp : 𝟘 < x*x*x+x*(𝟙+ -x) :=
        qplus (TOField.mul_pos (TOField.mul_pos hx hx) hx) (TOField.mul_nonneg (TOField.le_of_lt hx) he)
    have h : ffGapAdjacent b+(x*x*x+x*(𝟙+ -x)) = x := by
        rw [c109_lam_t]
        let X := PE.var o
        exact polyCheck_sound (lookup [x]) (show polyCheck
            (X*X*(PE.one+ -X)+(X*X*X+X*(PE.one+ -X))) X = true from by decide +kernel)
    have hs := TOField.add_lt_add_left (ffGapAdjacent b) hp
    rw [add_zero,h] at hs
    exact hs

theorem amplitude_injective {b c : TreeN} (h : cl104A b = cl104A c) : b = c := by
    rw [cl104_a_rational,cl104_a_rational] at h
    have hh := TreeR.ofQ_injective h
    let two : QStar := 𝟙+𝟙
    let eight := two*(two*two)
    have ht : 𝟘 < two := qplus TOField.zero_lt_one TOField.zero_le_one
    have hn : eight ≠ 𝟘 := qne (TOField.mul_pos ht (TOField.mul_pos ht ht))
    unfold cl104AQ at hh
    have hh' := congrArg (fun z : QStar => -z) (CRing.add_left_cancel hh)
    rw [neg_neg,neg_neg] at hh'
    have hq := TField.mul_left_cancel' hn hh'
    let x := ffGapAdjacent b
    let y := ffGapAdjacent c
    have hlt : x+y < 𝟙 := TOField.lt_of_lt_of_le
        (TOField.add_lt_add_right y (lambda_short b)) (TOField.le_trans
            (TOField.add_le_add_left _ (TOField.le_of_lt (lambda_short c)))
            (TOField.le_of_sub_nonneg (qbound b c)))
    have hd : 𝟙+ -(x+y) ≠ 𝟘 := fun he => TOField.ne_of_lt hlt (eq_of_add_neg_eq_zero he).symm
    have hf : (𝟙+ -(x+y))*(x+ -y) = x*(𝟙+ -x)+ -(y*(𝟙+ -y)) := by
        let X := PE.var o
        let Y := PE.var (s o)
        exact polyCheck_sound (lookup [x,y]) (show polyCheck
            ((PE.one+ -(X+Y))*(X+ -Y)) (X*(PE.one+ -X)+ -(Y*(PE.one+ -Y))) = true from by decide +kernel)
    change x*(𝟙+ -x) = y*(𝟙+ -y) at hq
    rw [hq,add_neg_cancel] at hf
    exact lambda_injective (eq_of_add_neg_eq_zero (TField.eq_zero_of_mul_eq_zero_left hd hf))

theorem survival_injective {b c : TreeN} (h : nativeOutletSurvival b = nativeOutletSurvival c) : b = c := by
    have hn := TreeR.ne_of_apart
        (Or.inr (sum_pos (native_outlet_amplitude_pos b) (native_outlet_amplitude_pos c)))
    unfold nativeOutletSurvival at h
    apply amplitude_injective
    apply eq_of_add_neg_eq_zero
    apply TreeR.eq_zero_of_mul_eq_zero_of_ne hn
    rw [left_distrib,mul_neg,right_distrib,right_distrib,mul_comm (cl104A c) (cl104A b),h,
        add_comm (cl104A c*cl104A c),add_neg_cancel]

theorem native_lock {b c : TreeN} (hbc : b ≠ c) {q r u v : C} {e f g h : F}
        (hq : onBand b q e) (hr : onBand c r f) (hu : onBand b u g) (hv : onBand c v h)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal c r f) = M (temporal b u g) (temporal c v h))
        (hp : shift b q+shift c r = shift b u+shift c v) :
        q = u ∧ r = v ∧ e = g ∧ f = h :=
    lock_of_separation hq hr hu hv hk hw hp (fun hn => hbc (survival_injective hn))


def subtract (x y : C) : C := (x.1+ -y.1,x.2+ -y.2)

theorem product_difference (x u v : C) :
        M (subtract x u) (subtract x v) =
            subtract (cadd (M x x) (M u v)) (M x (cadd u v)) := by
    let A := PE.var o
    let B := PE.var (s o)
    let H := PE.var (s (s o))
    let J := PE.var (s (s (s o)))
    let U := PE.var (s (s (s (s o))))
    let V := PE.var (s (s (s (s (s o)))))
    apply Prod.ext
    · exact polyCheck_sound (lookup [x.1,x.2,u.1,u.2,v.1,v.2]) (show polyCheck
        ((A+ -H)*(A+ -U)+ -((B+ -J)*(B+ -V)))
        (((A*A+ -(B*B))+(H*U+ -(J*V)))+ -(A*(H+U)+ -(B*(J+V)))) = true from by decide +kernel)
    · exact polyCheck_sound (lookup [x.1,x.2,u.1,u.2,v.1,v.2]) (show polyCheck
        ((B+ -J)*(A+ -U)+(A+ -H)*(B+ -V))
        (((B*A+A*B)+(J*U+H*V))+ -(B*(H+U)+A*(J+V))) = true from by decide +kernel)

theorem product_zero {x y u v : C} (hs : cadd x y = cadd u v) (hp : M x y = M u v) :
        M (subtract x u) (subtract x v) = czero := by
    rw [product_difference,← hs,← hp,cmul_add]
    exact Prod.ext (add_neg_cancel _) (add_neg_cancel _)

private theorem sum_square_zero {x y : F} (h : x*x+y*y = 𝟘) : x = 𝟘 := by
    have hn := TreeR.add_le_add_left (x*x) (c109_mul_self_nonneg y)
    rw [add_zero,h] at hn
    have hx := TreeR.le_antisymm hn (c109_mul_self_nonneg x)
    exact TreeR.eq_of_not_not_eq (fun hne => hne (TreeR.eq_zero_of_mul_eq_zero_of_ne hne hx))

theorem norm_delta_zero {x y : C} (h : D (subtract x y) = 𝟘) : x = y := by
    unfold r173RotationNorm at h
    have ht := sum_square_zero h
    rw [add_comm] at h
    exact Prod.ext (eq_of_add_neg_eq_zero ht) (eq_of_add_neg_eq_zero (sum_square_zero h))

theorem other_root {x u v : C} (h : M (subtract x u) (subtract x v) = czero)
        (hne : x ≠ u) : x = v := by
    have hd := congrArg r173RotationNorm h
    rw [r173Rotation_norm_mul] at hd
    have hz : D czero = 𝟘 := by
        change (𝟘 : F)*𝟘+𝟘*𝟘 = 𝟘
        rw [zero_mul,zero_add]
    rw [hz] at hd
    exact norm_delta_zero (TreeR.eq_zero_of_mul_eq_zero_of_ne (fun hn => hne (norm_delta_zero hn)) hd)

theorem roots {b c : TreeN} {q r u v : C} {e f g h : F}
        (hq : onBand b q e) (hr : onBand c r f) (hu : onBand b u g) (hv : onBand c v h)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal c r f) = M (temporal b u g) (temporal c v h))
        (hp : shift b q+shift c r = shift b u+shift c v) :
        M (subtract (spatial b q) (spatial b u)) (subtract (spatial b q) (spatial c v)) = czero := by
    have h1 := (spatial_norm b hq.1).trans (spatial_norm b hu.1).symm
    have h2 := (spatial_norm c hr.1).trans (spatial_norm c hv.1).symm
    have h3 : M (spatial b q) (spatial c r) = M (spatial b u) (spatial c v) := by
        rw [spatial_mul,hk,spatial_mul]
    have hd := space_square h1 h2 h3 hp
    have ht := trace_sum (on_time hq) (on_time hr) (on_time hu) (on_time hv) hw hd
    exact product_zero (y := spatial c r) (Prod.ext ht hp) h3

theorem swap_if_changed {b : TreeN} {q r u v : C} {e f g h : F}
        (hq : onBand b q e) (hr : onBand b r f) (hu : onBand b u g) (hv : onBand b v h)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal b r f) = M (temporal b u g) (temporal b v h))
        (hp : shift b q+shift b r = shift b u+shift b v) (hne : q ≠ u) :
        q = v ∧ r = u ∧ e = h ∧ f = g := by
    have hx := spatial_injective b (other_root (roots hq hr hu hv hk hw hp)
        (fun he => hne (spatial_injective b he)))
    subst v
    rw [r173Rotation_mul_comm u q] at hk
    have hy := congrArg (M (I q)) hk
    rw [CNNA.JointStep.cancel_back q hq.1,CNNA.JointStep.cancel_back q hq.1] at hy
    subst u
    exact ⟨rfl,rfl,same_energy hq hv,same_energy hr hu⟩


theorem exchange_requires_equal_width {b c : TreeN} {q r u v : C} {e f g h : F}
        (hq : onBand b q e) (hr : onBand c r f) (hu : onBand b u g) (hv : onBand c v h)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal c r f) = M (temporal b u g) (temporal c v h))
        (hp : shift b q+shift c r = shift b u+shift c v) (hne : q ≠ u) :
        b = c ∧ q = v ∧ r = u ∧ e = h ∧ f = g := by
    have hz := other_root (roots hq hr hu hv hk hw hp) (fun he => hne (spatial_injective b he))
    have ht := congrArg r173RotationNorm hz
    rw [spatial_norm b hq.1,spatial_norm c hv.1] at ht
    have hbc := survival_injective ht
    subst c
    exact ⟨rfl,swap_if_changed hq hr hu hv hk hw hp hne⟩

theorem additive_lock {b c : TreeN} {q r u v : C} {e f g h : F}
        (hq : onBand b q e) (hr : onBand c r f) (hu : onBand b u g) (hv : onBand c v h)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal c r f) = M (temporal b u g) (temporal c v h))
        (hp : shift b q+shift c r = shift b u+shift c v) (obs : TreeN → C → F → F) :
        obs b q e + obs c r f = obs b u g + obs c v h := by
    apply TreeR.eq_of_not_not_eq
    intro hn
    have hne : q ≠ u := by
        intro he
        subst u
        have hvr := congrArg (M (I q)) hk
        rw [CNNA.JointStep.cancel_back q hq.1,CNNA.JointStep.cancel_back q hq.1] at hvr
        subst v
        exact hn (by rw [same_energy hq hu,same_energy hr hv])
    obtain ⟨hbc,hqv,hru,heh,hfg⟩ := exchange_requires_equal_width hq hr hu hv hk hw hp hne
    exact hn (by rw [hbc,hqv,hru,heh,hfg,add_comm])

theorem energy_sum {b c : TreeN} {q r u v : C} {e f g h : F}
        (hq : onBand b q e) (hr : onBand c r f) (hu : onBand b u g) (hv : onBand c v h)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal c r f) = M (temporal b u g) (temporal c v h))
        (hp : shift b q+shift c r = shift b u+shift c v) :
        e+f = g+h :=
    additive_lock hq hr hu hv hk hw hp (fun _ _ z => z)

def moving (b : TreeN) (q : C) (e : F) (x : C) : Prop :=
    G q ∧ 𝟘 < e ∧ G x ∧ eigen (shift b q) (gap b) e x

theorem to_band {b : TreeN} {q x : C} {e : F} (h : moving b q e x) : onBand b q e :=
    ⟨h.1,h.2.1,mode_shell _ _ _ _ h.2.2.2 h.2.2.1⟩

theorem same_reads {b : TreeN} {q x y : C} {e : F}
        (hx : moving b q e x) (hy : moving b q e y) :
        current x = current y ∧ compareRate x = compareRate y := by
    have hn := TreeR.ne_of_apart (Or.inr hx.2.1)
    have h1 : D x = 𝟙 := hx.2.2.1
    have h2 : D y = 𝟙 := hy.2.2.1
    constructor
    · apply TreeR.mul_left_cancel_of_ne hn
      rw [current_response _ _ _ _ hx.2.2.2,current_response _ _ _ _ hy.2.2.2,h1,h2]
    · apply TreeR.mul_left_cancel_of_ne hn
      rw [rate_response _ _ _ _ hx.2.2.2,rate_response _ _ _ _ hy.2.2.2,h1,h2]

theorem clock_lock {b c : TreeN} (hbc : b ≠ c) {q r u v x y z w : C} {e f g h : F}
        (hq : moving b q e x) (hr : moving c r f y) (hu : moving b u g z) (hv : moving c v h w)
        (hk : M q r = M u v)
        (hw : M (temporal b q e) (temporal c r f) = M (temporal b u g) (temporal c v h))
        (hp : shift b q+shift c r = shift b u+shift c v) :
        (current x = current z ∧ compareRate x = compareRate z) ∧
        (current y = current w ∧ compareRate y = compareRate w) := by
    obtain ⟨hqu,hrv,heg,hfh⟩ := native_lock hbc (to_band hq) (to_band hr)
        (to_band hu) (to_band hv) hk hw hp
    subst u
    subst v
    subst g
    subst h
    exact ⟨same_reads hq hu,same_reads hr hv⟩

end CNNA.BandLock
