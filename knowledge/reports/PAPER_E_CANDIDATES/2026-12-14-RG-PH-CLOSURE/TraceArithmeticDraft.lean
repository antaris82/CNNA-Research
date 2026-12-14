import Phase3_0200.FoilNativeFlow
import RESEARCH_R240_ROTATION_ORDERS.R240_RotationOrders

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

set_option maxHeartbeats 10000000

theorem ff_ew_even_trace_bezout_poly (m : TreeZ) :
    (((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))+ -𝟙)*(-(𝟙+((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))+((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))*((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))))+((𝟙+𝟙)*(m*m*m))*(((𝟙+𝟙)+(𝟙+𝟙))*((𝟙+ -((𝟙+𝟙)*(m*m)))*(𝟙+ -((𝟙+𝟙)*(m*m)))*(𝟙+ -((𝟙+𝟙)*(m*m))))) = 𝟙 := by
    let pm := PE.var TreeN.zero
    have h : polyCheck ((((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))+ -PE.one)*(-(PE.one+((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))+((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))*((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))))+((PE.one+PE.one)*(pm*pm*pm))*(((PE.one+PE.one)+(PE.one+PE.one))*((PE.one+ -((PE.one+PE.one)*(pm*pm)))*(PE.one+ -((PE.one+PE.one)*(pm*pm)))*(PE.one+ -((PE.one+PE.one)*(pm*pm)))))) (PE.one) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [m]) h

theorem ff_ew_odd_trace_bezout_mod_p (m : TreeZ) :
    (((𝟙+𝟙)+(𝟙+𝟙))*((m+m+𝟙)+ -𝟙)+ -((𝟙+𝟙)*((m+m+𝟙)*(m+m+𝟙)*(m+m+𝟙))))*(-((m+𝟙)*(m+𝟙)))+(m+m+𝟙)*((((𝟙+𝟙)+(𝟙+𝟙))+ -((𝟙+𝟙)*((m+m+𝟙)*(m+m+𝟙))))*((m+𝟙)*(m+𝟙))+ -(m+m+𝟙)+ -(𝟙+𝟙)) = 𝟙 := by
    let pm := PE.var TreeN.zero
    have h : polyCheck ((((PE.one+PE.one)+(PE.one+PE.one))*((pm+pm+PE.one)+ -PE.one)+ -((PE.one+PE.one)*((pm+pm+PE.one)*(pm+pm+PE.one)*(pm+pm+PE.one))))*(-((pm+PE.one)*(pm+PE.one)))+(pm+pm+PE.one)*((((PE.one+PE.one)+(PE.one+PE.one))+ -((PE.one+PE.one)*((pm+pm+PE.one)*(pm+pm+PE.one))))*((pm+PE.one)*(pm+PE.one))+ -(pm+pm+PE.one)+ -(PE.one+PE.one))) (PE.one) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [m]) h

theorem ff_ew_trace_bezout_lift_poly (a d u v : TreeZ) :
    a*(u*(𝟙+(d*v+(d*v)*(d*v))))+(d*d*d)*(v*v*v) = (a*u+d*v)*(𝟙+(d*v+(d*v)*(d*v)))+ -(d*v+(d*v)*(d*v)) := by
    let pa := PE.var TreeN.zero
    let pd := PE.var (TreeN.succ (TreeN.zero))
    let pu := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have h : polyCheck (pa*(pu*(PE.one+(pd*pv+(pd*pv)*(pd*pv))))+(pd*pd*pd)*(pv*pv*pv)) ((pa*pu+pd*pv)*(PE.one+(pd*pv+(pd*pv)*(pd*pv)))+ -(pd*pv+(pd*pv)*(pd*pv))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,d,u,v]) h

theorem ff_ew_trace_bezout_square_poly (a d w t : TreeZ) :
    (a*w+d*t)*(a*w+d*t) = (a*a)*(w*w)+d*((a*w)*t+(a*w)*t+d*(t*t)) := by
    let pa := PE.var TreeN.zero
    let pd := PE.var (TreeN.succ (TreeN.zero))
    let pw := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pt := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have h : polyCheck ((pa*pw+pd*pt)*(pa*pw+pd*pt)) ((pa*pa)*(pw*pw)+pd*((pa*pw)*pt+(pa*pw)*pt+pd*(pt*pt))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,d,w,t]) h

theorem ff_ew_trace_double_square_poly (x y : TreeR QStar) :
    (x+x)*(x+x) = (x*x+y*y)+(x*x+y*y)+(x*x+ -(y*y))+(x*x+ -(y*y)) := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    have h : polyCheck ((px+px)*(px+px)) ((px*px+py*py)+(px*px+py*py)+(px*px+ -(py*py))+(px*px+ -(py*py))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y]) h

theorem ff_ew_trace_scaled_square_poly (d e x : TreeR QStar) :
    ((d*e)*(x+x))*((d*e)*(x+x)) = d*((d*(e*e))*((x+x)*(x+x))) := by
    let pd := PE.var TreeN.zero
    let pe := PE.var (TreeN.succ (TreeN.zero))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have h : polyCheck (((pd*pe)*(px+px))*((pd*pe)*(px+px))) (pd*((pd*(pe*pe))*((px+px)*(px+px)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [d,e,x]) h

theorem ff_ew_rotation_norm_poly (a b x y : TreeR QStar) :
    (a*x+ -(b*y))*(a*x+ -(b*y))+(b*x+a*y)*(b*x+a*y) = (a*a+b*b)*(x*x+y*y) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have h : polyCheck ((pa*px+ -(pb*py))*(pa*px+ -(pb*py))+(pb*px+pa*py)*(pb*px+pa*py)) ((pa*pa+pb*pb)*(px*px+py*py)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,x,y]) h

theorem ff_ew_trace_bezout_cube (a d u v : TreeZ) (h : a*u+d*v = 𝟙) :
    a*(u*(𝟙+(d*v+(d*v)*(d*v))))+(d*d*d)*(v*v*v) = 𝟙 := by
    rw [ff_ew_trace_bezout_lift_poly,h,one_mul,add_assoc,add_neg_cancel,add_zero]

theorem ff_ew_trace_coprime_square_not_multiple (a d q : TreeZ)
    (h : ∃ w t : TreeZ, a*w+d*t = 𝟙) (hd : ∀ z : TreeZ, d*z ≠ 𝟙) :
    a*a ≠ d*q := by
    intro he
    obtain ⟨w,t,hw⟩ := h
    have hh : 𝟙 = d*(q*(w*w)+((a*w)*t+(a*w)*t+d*(t*t))) := by
        calc
            _ = (a*w+d*t)*(a*w+d*t) := by rw [hw,one_mul]
            _ = (a*a)*(w*w)+d*((a*w)*t+(a*w)*t+d*(t*t)) :=
                ff_ew_trace_bezout_square_poly a d w t
            _ = _ := by rw [he,mul_assoc,← left_distrib]
    exact hd _ hh.symm

theorem ff_ew_trace_numerator_square_not_multiple (a d q : TreeZ)
    (h : ∃ w t : TreeZ, a*w+d*t = 𝟙) (hd : ∀ z : TreeZ, d*z ≠ 𝟙) (n : TreeN) :
    (r240Trace a d n).2*(r240Trace a d n).2 ≠ d*q :=
    ff_ew_trace_coprime_square_not_multiple _ d q (r240_trace_bezout a d h n) hd

theorem ff_ew_trace_mirror_exclusion (q : r173RotationCoord) (hu : r173RotationUnit q)
    (a d : TreeZ) (h : r235Embed d*(q.1+q.1) = r235Embed a)
    (hc : ∃ w t : TreeZ, a*w+d*t = 𝟙) (hd : ∀ z : TreeZ, d*z ≠ 𝟙)
    (n : TreeN) (hp : r173RotationUnit (r240Powers q (TreeN.succ n))) :
    let z := r240Powers q (TreeN.succ n)
    z.1*z.1 ≠ z.2*z.2 := by
    dsimp only
    intro he
    let z := r240Powers q (TreeN.succ n)
    let e := r240Den d n
    let a' := (r240Trace a d n).2
    change z.1*z.1 = z.2*z.2 at he
    change z.1*z.1+z.2*z.2 = 𝟙 at hp
    have htw : (z.1+z.1)*(z.1+z.1) = 𝟙+𝟙 := by
        rw [ff_ew_trace_double_square_poly,hp,he,add_neg_cancel,add_zero,add_zero]
    have ht : r235Embed a' = r235Embed (d*e)*(z.1+z.1) := by
        have hh := (r240_trace_embedding q hu a d h n).2
        rw [r240_den_succ] at hh
        exact hh
    have hdiv : r235Embed (a'*a') = r235Embed (d*((d*(e*e))*r235TwoZ)) := by
        rw [r235_embed_mul a' a',ht,r235_embed_mul d e,ff_ew_trace_scaled_square_poly,htw]
        rw [r235_embed_mul d ((d*(e*e))*r235TwoZ),r235_embed_mul (d*(e*e)) r235TwoZ,
            r235_embed_mul d (e*e),r235_embed_mul e e,r235_embed_two]
    exact ff_ew_trace_numerator_square_not_multiple a d ((d*(e*e))*r235TwoZ) hc hd n
        (TreeR.ofZRα_injective hdiv)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_even_trace_bezout_poly
#print axioms LocalStar.Rootless.ff_ew_odd_trace_bezout_mod_p
#print axioms LocalStar.Rootless.ff_ew_trace_bezout_lift_poly
#print axioms LocalStar.Rootless.ff_ew_trace_bezout_square_poly
#print axioms LocalStar.Rootless.ff_ew_trace_double_square_poly
#print axioms LocalStar.Rootless.ff_ew_trace_scaled_square_poly
#print axioms LocalStar.Rootless.ff_ew_rotation_norm_poly
#print axioms LocalStar.Rootless.ff_ew_trace_bezout_cube
#print axioms LocalStar.Rootless.ff_ew_trace_coprime_square_not_multiple
#print axioms LocalStar.Rootless.ff_ew_trace_numerator_square_not_multiple
#print axioms LocalStar.Rootless.ff_ew_trace_mirror_exclusion
