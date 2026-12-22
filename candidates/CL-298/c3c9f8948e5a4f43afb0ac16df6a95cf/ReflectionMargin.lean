import CollisionMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.CollisionPhase CNNA.BalanceCone CNNA.CollisionMargin CNNA.ClockReadoutBound
namespace CNNA.ReflectionMargin

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem negative_axis (c a b u v : F) (hc : c < 𝟙)
        (horient : b*u < a*v) (hmass : a*u < b*v) :
        𝟘 < -(width c a b*((u+v)*(u+v))+ -(width c u v*((a+b)*(a+b)))) := by
    rw [CNNA.CollisionPhase.defect]
    have hc' : 𝟘 < 𝟙+ -c := by
      rw [TreeR.lt_def,neg_zero,add_zero]
      exact hc
    have he : (𝟙 : F)+𝟙+ -(c+c)=(𝟙+ -c)+(𝟙+ -c) := by rw [neg_add,add_add_add_comm]
    have h1 : 𝟘 < a*v+ -(b*u) := by
      rw [TreeR.lt_def,neg_zero,add_zero]
      exact horient
    have h2 : 𝟘 < b*v+ -(a*u) := by
      rw [TreeR.lt_def,neg_zero,add_zero]
      exact hmass
    rw [he,← mul_neg,← mul_neg,neg_add,neg_neg,add_comm (-(a*u))]
    exact TreeR.mul_pos (sum_pos hc' hc') (TreeR.mul_pos h1 h2)

theorem axis_recoil (c a b u v g : F)
        (hl : 𝟘 < a+b) (hr : 𝟘 < u+v) (hg : 𝟘 < g)
        (hq : 𝟘 < width c u v)
        (hs : g*g*width c u v=width c a b)
        (hd : 𝟘 < -(width c a b*((u+v)*(u+v))+ -(width c u v*((a+b)*(a+b))))) :
        g*(u+v) < a+b := by
    have he : ((a+b)*(a+b)+ -((g*(u+v))*(g*(u+v))))*width c u v =
        -(width c a b*((u+v)*(u+v))+ -(width c u v*((a+b)*(a+b)))) := by
      rw [← hs]
      let L := PE.var o
      let R := PE.var (s o)
      let G := PE.var (s (s o))
      let Q := PE.var (s (s (s o)))
      exact polyCheck_sound (lookup [a+b,u+v,g,width c u v]) (show polyCheck
        ((L*L+ -((G*R)*(G*R)))*Q) (-((G*G*Q)*(R*R)+ -(Q*(L*L)))) = true from by decide +kernel)
    have h : 𝟘 < (a+b)*(a+b)+ -((g*(u+v))*(g*(u+v))) :=
      c109_pos_of_mul_pos hq (by rw [he]; exact hd)
    have hf : ((a+b)+ -(g*(u+v)))*((a+b)+g*(u+v)) =
        (a+b)*(a+b)+ -((g*(u+v))*(g*(u+v))) := by
      let A := PE.var o
      let B := PE.var (s o)
      exact polyCheck_sound (lookup [a+b,g*(u+v)]) (show polyCheck
        ((A+ -B)*(A+B)) (A*A+ -(B*B)) = true from by decide +kernel)
    have z := c109_pos_of_mul_pos (sum_pos hl (TreeR.mul_pos hg hr)) (by rw [hf]; exact h)
    rw [TreeR.lt_def,neg_zero,add_zero] at z
    exact z

theorem reflected_plus_decreases (c a b u v g : F)
        (hl : 𝟘 < a+b) (hr : 𝟘 < u+v) (hg : 𝟘 < g)
        (hq : 𝟘 < width c u v) (hs : g*g*width c u v=width c a b)
        (hc : c < 𝟙) (horient : b*u < a*v) (hmass : a*u < b*v) :
        g*(u+v) < a+b :=
    axis_recoil c a b u v g hl hr hg hq hs (negative_axis c a b u v hc horient hmass)

theorem fixed_product_recoil (U V A B : F)
        (hv : 𝟘 < V) (ha : 𝟘 < A) (hu : A < U) (hf : U*V=A*B) :
        V < B ∧ 𝟘 < (U+ -V)+ -(A+ -B) := by
    have h : A*(B+ -V)=(U+ -A)*V := by
      rw [left_distrib,mul_neg,right_distrib,neg_mul,← hf]
    have hh : 𝟘 < U+ -A := by
      rw [TreeR.lt_def,neg_zero,add_zero]
      exact hu
    have hb : 𝟘 < B+ -V := by
      apply c109_pos_of_mul_pos ha
      rw [mul_comm,h]
      exact TreeR.mul_pos hh hv
    have hl : V < B := by
      rw [TreeR.lt_def,neg_zero,add_zero] at hb
      rw [TreeR.lt_def]
      exact hb
    have he : (U+ -V)+ -(A+ -B) = (U+ -A)+(B+ -V) := by
      rw [neg_add,neg_neg,add_add_add_comm,add_comm (-V) B]
    rw [he]
    exact ⟨hl,sum_pos hh hb⟩

theorem plus_total (x y : Mode) : energy x y+momentum x y=plus x+plus y := by
    unfold CNNA.BalanceCone.energy momentum plus
    rw [add_add_add_comm]

theorem minus_total (x y : Mode) : energy x y+ -momentum x y=minus x+minus y := by
    unfold CNNA.BalanceCone.energy momentum minus
    rw [neg_add,add_add_add_comm]

theorem double_momentum (x y : Mode) :
        (plus x+plus y)+ -(minus x+minus y)=momentum x y+momentum x y := by
    unfold plus minus momentum
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let D := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [x.e,x.p,y.e,y.p]) (show polyCheck
      ((A+B+(C+D))+ -((A+ -B)+(C+ -D))) ((B+D)+(B+D)) = true from by decide +kernel)

theorem actual_reflection_sign {x y u v : Mode} (g : F)
        (hm : Match x y u v) (hx : valid x) (hy : valid y) (hu : valid u) (hv : valid v)
        (hg : 𝟘 < g) (hU : 𝟘 < plus x+plus y) (hV : 𝟘 < minus x+minus y)
        (h1 : plus u=g*minus x) (h2 : plus v=g*minus y)
        (hc : (r173RotationMul (time x) (time y)).1 < 𝟙)
        (hq : 𝟘 < width (r173RotationMul (time x) (time y)).1 (minus x) (minus y))
        (horient : plus y*minus x < plus x*minus y) (hmass : m2 x < m2 y) :
        𝟘 < momentum x y+ -(momentum u v) := by
    let c := (r173RotationMul (time x) (time y)).1
    have hwidth := width_preserved hm hx hy hu hv
    change width c (plus u) (plus v)=width c (plus x) (plus y) at hwidth
    rw [h1,h2,mul_comm g (minus x),mul_comm g (minus y),← scaled] at hwidth
    rw [mul_comm (width c (minus x) (minus y))] at hwidth
    have ho : plus u+plus v=g*(minus x+minus y) := by rw [h1,h2,left_distrib]
    have hmass' : plus x*minus x < plus y*minus y := by rwa [product,product]
    have hl := reflected_plus_decreases c (plus x) (plus y) (minus x) (minus y) g
        hU hV hg hq hwidth hc horient hmass'
    rw [← ho] at hl
    have ht := total_product hm hx hy hu hv
    unfold form at ht
    rw [plus_total,minus_total,plus_total,minus_total] at ht
    have ha : 𝟘 < plus u+plus v := by rw [ho]; exact TreeR.mul_pos hg hV
    have hsign := (fixed_product_recoil _ _ _ _ hV ha hl ht).2
    rw [double_momentum,double_momentum,neg_add,add_add_add_comm] at hsign
    exact c109_pos_of_mul_pos (sum_pos TreeR.zero_lt_one TreeR.zero_lt_one) (by
        rw [left_distrib,mul_one]
        exact hsign)

theorem reflection_sign_from_orientation {x y u v : Mode}
        (hm : Match x y u v) (hx : valid x) (hy : valid y) (hu : valid u) (hv : valid v)
        (hU : 𝟘 < plus x+plus y) (hV : 𝟘 < minus x+minus y)
        (hmx : 𝟘 < minus x) (hmv : 𝟘 < minus v) (hpu : 𝟘 < plus u)
        (hne : orient u v ≠ orient x y)
        (hc : (r173RotationMul (time x) (time y)).1 < 𝟙)
        (hq : 𝟘 < width (r173RotationMul (time x) (time y)).1 (minus x) (minus y))
        (horient : plus y*minus x < plus x*minus y) (hmass : m2 x < m2 y) :
        𝟘 < momentum x y+ -(momentum u v) := by
    have ha := aligned hm hy hv hmv (reflected hm hx hy hu hv hne)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := minus x) (Or.inr hmx)
    have pi : 𝟘 < i := c109_pos_of_mul_pos hmx (by rw [mul_comm,hi]; exact TreeR.zero_lt_one)
    let g := plus u*i
    have hg : 𝟘 < g := TreeR.mul_pos hpu pi
    have h1 : plus u=g*minus x := by
      unfold g
      rw [mul_assoc,mul_comm i,hi,mul_one]
    have h2 : plus v=g*minus y := by
      apply TreeR.mul_left_cancel_of_apart (Or.inr hmx)
      calc
        minus x*plus v = plus v*minus x := mul_comm _ _
        _ = plus u*minus y := ha.symm
        _ = (g*minus x)*minus y := by rw [← h1]
        _ = minus x*(g*minus y) := by rw [mul_comm g (minus x),mul_assoc]
    exact actual_reflection_sign g hm hx hy hu hv hg hU hV h1 h2 hc hq horient hmass

theorem native_null_positive (b : TreeN) (q : r173RotationCoord) (e : F)
        (h : CNNA.BandLock.onBand b q e) :
        𝟘 < plus (atMode b q e) ∧ 𝟘 < minus (atMode b q e) := by
    have hcap := native_speed_cap b q e h
    have hle := TreeR.mul_lt_mul_of_pos_left h.2.1 (native_amplitude_lt_one b)
    rw [mul_comm e (cl104A b),mul_one] at hle
    have h1 := TreeR.lt_of_le_of_lt hcap.1 hle
    have h2 := TreeR.lt_of_le_of_lt hcap.2 hle
    rw [TreeR.lt_def] at h1 h2
    rw [neg_neg] at h2
    change (𝟘 : F) < e+CNNA.ModeClock.shift b q ∧ 𝟘 < e+ -CNNA.ModeClock.shift b q
    simp only [TreeR.lt_def,neg_zero,add_zero]
    exact ⟨h2,h1⟩

theorem finite_required (d h dobs hobs ed eh r B R A T : F)
        (hd : Enclosed d dobs ed) (hh : Enclosed h hobs eh)
        (hm : r+(eh+ed) ≤ hobs+ -dobs) (hp : r+(eh+ed) ≤ hobs+dobs)
        (hb : causal B R) (hc : causal A T) (hD : A+ -B=d) (hH : T+ -R=h) :
        r ≤ B+B ∧ r ≤ A+A := by
    have h1 := finite_margin hd hh hm hp
    have h2 := (lower_bounds hb hc hD hH).1
    exact ⟨TreeR.le_trans h1.1 h2.1,TreeR.le_trans h1.2 h2.2⟩

end CNNA.ReflectionMargin
