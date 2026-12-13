import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r240_cert_trace_rec : polyCheck ((((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) ((((PE.var TreeN.zero)+(PE.var TreeN.zero))*((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(-((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem r240_alg_trace_rec (a b x y : TreeR QStar) : (((a*((a*x)+(-(b*y))))+(-(b*((b*x)+(a*y)))))+((a*((a*x)+(-(b*y))))+(-(b*((b*x)+(a*y)))))) = (((a+a)*(((a*x)+(-(b*y)))+((a*x)+(-(b*y)))))+(-(((a*a)+(b*b))*(x+x)))) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r240_cert_trace_rec

private theorem r240_cert_scaled_rec : polyCheck (((PE.var TreeN.zero)*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))*((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) ((((PE.var TreeN.zero)*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-(((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) = true := by decide +kernel
private theorem r240_alg_scaled_rec (d e a x y : TreeR QStar) : ((d*(d*e))*(((a+a)*(x+x))+(-(y+y)))) = (((d*(a+a))*((d*e)*(x+x)))+(-((d*d)*(e*(y+y))))) :=
  polyCheck_sound (ρ := lookup [d,e,a,x,y]) r240_cert_scaled_rec

private theorem r240_cert_bezout_step : polyCheck (((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ TreeN.zero))*((((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))) ((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))) = true := by decide +kernel
private theorem r240_alg_bezout_step (a d x y u v w t : TreeZ) : ((((a*x)+(-((d*d)*y)))*(u*w))+(d*(((((a*u)*t)+(v*(x*w)))+((d*v)*t))+((d*y)*(u*w))))) = (((a*u)+(d*v))*((x*w)+(d*t))) :=
  polyCheck_sound (ρ := lookup [a,d,x,y,u,v,w,t]) r240_cert_bezout_step

private theorem r240_cert_unit_obstruction : polyCheck (((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.one+PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) ((PE.var TreeN.zero)*((((PE.var (TreeN.succ TreeN.zero))*(PE.one+PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r240_alg_unit_obstruction (d e u v : TreeZ) : ((((d*e)*(𝟙+𝟙))*u)+(d*v)) = (d*(((e*(𝟙+𝟙))*u)+v)) :=
  polyCheck_sound (ρ := lookup [d,e,u,v]) r240_cert_unit_obstruction

private theorem r240_cert_real_square : polyCheck (((PE.var TreeN.zero)*(PE.var TreeN.zero))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))) (((PE.var TreeN.zero)*((PE.var TreeN.zero)+(PE.var TreeN.zero)))+(-(((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r240_alg_real_square (a b : TreeR QStar) : ((a*a)+(-(b*b))) = ((a*(a+a))+(-((a*a)+(b*b)))) :=
  polyCheck_sound (ρ := lookup [a,b]) r240_cert_real_square

private theorem r240_cert_imag_square : polyCheck (((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) ((PE.var (TreeN.succ TreeN.zero))*((PE.var TreeN.zero)+(PE.var TreeN.zero))) = true := by decide +kernel
private theorem r240_alg_imag_square (a b : TreeR QStar) : ((b*a)+(a*b)) = (b*(a+a)) :=
  polyCheck_sound (ρ := lookup [a,b]) r240_cert_imag_square

private theorem r240_cert_neg_sum : polyCheck ((-(PE.var TreeN.zero))+((PE.var TreeN.zero)+(PE.var TreeN.zero))) (PE.var TreeN.zero) = true := by decide +kernel
private theorem r240_alg_neg_sum (a : TreeR QStar) : ((-a)+(a+a)) = a :=
  polyCheck_sound (ρ := lookup [a]) r240_cert_neg_sum

def r240Powers (q : r173RotationCoord) (n : TreeN) : r173RotationCoord :=
  UnaryPath.iterate (r173RotationMul q) n r173RotationOne

theorem r240_power_succ (q : r173RotationCoord) (n : TreeN) :
    r240Powers q (TreeN.succ n) = r173RotationMul q (r240Powers q n) := rfl

theorem r240_power_one (q : r173RotationCoord) : r240Powers q TreeN.one = q :=
  r173Rotation_mul_one q

theorem r240_trace_recurrence (q : r173RotationCoord) (hu : r173RotationUnit q) (n : TreeN) :
    (r240Powers q (TreeN.succ (TreeN.succ n))).1 + (r240Powers q (TreeN.succ (TreeN.succ n))).1 =
      (q.1+q.1)*((r240Powers q (TreeN.succ n)).1+(r240Powers q (TreeN.succ n)).1) +
        -((r240Powers q n).1+(r240Powers q n).1) := by
  let a := q.1
  let b := q.2
  let x := (r240Powers q n).1
  let y := (r240Powers q n).2
  change a*a+b*b = 𝟙 at hu
  change (a*(a*x + -(b*y)) + -(b*(b*x+a*y))) + (a*(a*x + -(b*y)) + -(b*(b*x+a*y))) =
    (a+a)*((a*x + -(b*y))+(a*x + -(b*y))) + -(x+x)
  refine (r240_alg_trace_rec a b x y).trans ?_
  rw [hu,one_mul]

def r240Den (d : TreeZ) (n : TreeN) : TreeZ :=
  UnaryPath.iterate (fun z => d*z) n 𝟙

theorem r240_den_succ (d : TreeZ) (n : TreeN) : r240Den d (TreeN.succ n) = d*r240Den d n := rfl

def r240TraceStep (a d : TreeZ) (p : TreeZ × TreeZ) : TreeZ × TreeZ :=
  (p.2, a*p.2 + -(d*d*p.1))

def r240Trace (a d : TreeZ) (n : TreeN) : TreeZ × TreeZ :=
  UnaryPath.iterate (r240TraceStep a d) n (r235TwoZ,a)

theorem r240_trace_step (a d : TreeZ) (n : TreeN) :
    r240Trace a d (TreeN.succ n) = r240TraceStep a d (r240Trace a d n) := rfl

theorem r240_trace_bezout (a d : TreeZ) (h : ∃ u v : TreeZ, a*u+d*v = 𝟙) (n : TreeN) :
    ∃ w t : TreeZ, (r240Trace a d n).2*w+d*t = 𝟙 := by
  obtain ⟨u,v,hu⟩ := h
  induction n with
  | nil => exact ⟨u,v,hu⟩
  | cons c n ih =>
    cases c
    obtain ⟨w,t,hw⟩ := ih
    let x := (r240Trace a d n).2
    let y := (r240Trace a d n).1
    refine ⟨u*w,(a*u)*t+v*(x*w)+d*v*t+d*y*(u*w),?_⟩
    change (a*x + -(d*d*y))*(u*w)+d*((a*u)*t+v*(x*w)+d*v*t+d*y*(u*w)) = 𝟙
    refine (r240_alg_bezout_step a d x y u v w t).trans ?_
    change x*w+d*t = 𝟙 at hw
    rw [hu,hw,one_mul]

theorem r240_scaled_trace (q : r173RotationCoord) (hu : r173RotationUnit q)
    (a d : TreeZ) (h : r235Embed d*(q.1+q.1) = r235Embed a) (n : TreeN) :
    r235Embed (r240Den d (TreeN.succ (TreeN.succ n)))*
      ((r240Powers q (TreeN.succ (TreeN.succ n))).1+(r240Powers q (TreeN.succ (TreeN.succ n))).1) =
    r235Embed a*(r235Embed (r240Den d (TreeN.succ n))*((r240Powers q (TreeN.succ n)).1+(r240Powers q (TreeN.succ n)).1)) +
      -(r235Embed (d*d)*(r235Embed (r240Den d n)*((r240Powers q n).1+(r240Powers q n).1))) := by
  rw [r240_trace_recurrence q hu n,r240_den_succ d (TreeN.succ n),r240_den_succ d n]
  rw [r235_embed_mul d (d*r240Den d n),r235_embed_mul d (r240Den d n),r235_embed_mul d d]
  refine (r240_alg_scaled_rec (r235Embed d) (r235Embed (r240Den d n)) q.1
    (r240Powers q (TreeN.succ n)).1 (r240Powers q n).1).trans ?_
  rw [h]

theorem r240_trace_embedding (q : r173RotationCoord) (hu : r173RotationUnit q)
    (a d : TreeZ) (h : r235Embed d*(q.1+q.1) = r235Embed a) (n : TreeN) :
    r235Embed (r240Trace a d n).1 = r235Embed (r240Den d n)*((r240Powers q n).1+(r240Powers q n).1) ∧
    r235Embed (r240Trace a d n).2 = r235Embed (r240Den d (TreeN.succ n))*((r240Powers q (TreeN.succ n)).1+(r240Powers q (TreeN.succ n)).1) := by
  induction n with
  | nil =>
    constructor
    · change r235Embed r235TwoZ = (𝟙 : TreeR QStar)*(𝟙+𝟙)
      rw [one_mul,r235_embed_two]
    · change r235Embed a = r235Embed (d*𝟙)*((r240Powers q TreeN.one).1+(r240Powers q TreeN.one).1)
      rw [mul_one,r240_power_one]
      exact h.symm
  | cons c n ih =>
    cases c
    constructor
    · exact ih.2
    · change r235Embed (a*(r240Trace a d n).2 + -(d*d*(r240Trace a d n).1)) =
        r235Embed (r240Den d (TreeN.succ (TreeN.succ n)))*
        ((r240Powers q (TreeN.succ (TreeN.succ n))).1+(r240Powers q (TreeN.succ (TreeN.succ n))).1)
      rw [r235_embed_add,r235_embed_mul a,r235_embed_neg (d*d*(r240Trace a d n).1),r235_embed_mul (d*d),ih.1,ih.2]
      exact (r240_scaled_trace q hu a d h n).symm

theorem r240_positive_power_no_return (q : r173RotationCoord) (hu : r173RotationUnit q)
    (a d : TreeZ) (h : r235Embed d*(q.1+q.1) = r235Embed a)
    (hcop : ∃ u v : TreeZ, a*u+d*v = 𝟙) (hden : ∀ z : TreeZ, d*z ≠ 𝟙) (n : TreeN) :
    (r240Powers q (TreeN.succ n)).1 ≠ 𝟙 := by
  intro he
  have hx := (r240_trace_embedding q hu a d h n).2
  rw [he,← r235_embed_two,← r235_embed_mul] at hx
  have hz := TreeR.ofZRα_injective hx
  obtain ⟨w,t,hw⟩ := r240_trace_bezout a d hcop n
  rw [hz,r240_den_succ] at hw
  change ((d*r240Den d n)*(𝟙+𝟙))*w+d*t = 𝟙 at hw
  exact hden ((r240Den d n*(𝟙+𝟙))*w+t) ((r240_alg_unit_obstruction d (r240Den d n) w t).symm.trans hw)

theorem r240_nat_product_ne_one (d n : TreeN) :
    TreeN.succ (TreeN.succ d)*TreeN.succ n ≠ TreeN.one := by
  intro h
  change TreeN.succ (n + TreeN.succ (n + d*TreeN.succ n)) = TreeN.one at h
  rw [TreeN.add_succ] at h
  exact TreeN.succ_ne_zero _ (TreeN.succ_injective h)

theorem r240_integer_den_nonunit (d : TreeN) (z : TreeZ) :
    TreeZ.ofN (TreeN.succ (TreeN.succ d))*z ≠ 𝟙 := by
  intro h
  cases TreeZ.sign z with
  | zero hz =>
    rw [hz,mul_zero] at h
    exact TreeZ.zero_ne_one h
  | pos n hz =>
    rw [hz,← TreeZ.ofN_mul] at h
    exact r240_nat_product_ne_one d n (TreeZ.ofN_injective h)
  | neg n hz =>
    rw [hz,mul_neg,← TreeZ.ofN_mul] at h
    let k := TreeN.succ (TreeN.succ d)*TreeN.succ n
    change -TreeZ.ofN k = 𝟙 at h
    have hh : TreeZ.ofN k + 𝟙 = 𝟘 :=
      (congrArg (fun x : TreeZ => TreeZ.ofN k+x) h.symm).trans (add_neg_cancel _)
    have hzero : TreeZ.ofN (TreeN.succ k) = 𝟘 :=
      (congrArg TreeZ.ofN (TreeN.add_one k).symm).trans ((TreeZ.ofN_add k TreeN.one).trans hh)
    exact TreeZ.ofN_ne_zero (TreeN.zero_lt_succ _) hzero

theorem r240_positive_power_no_return_coprime (q : r173RotationCoord) (hu : r173RotationUnit q)
    (a : TreeZ) (d : TreeN) (h : r235Embed (TreeZ.ofN (TreeN.succ (TreeN.succ d)))*(q.1+q.1) = r235Embed a)
    (hcop : ∃ u v : TreeZ, a*u+TreeZ.ofN (TreeN.succ (TreeN.succ d))*v = 𝟙) (n : TreeN) :
    (r240Powers q (TreeN.succ n)).1 ≠ 𝟙 :=
  r240_positive_power_no_return q hu a _ h hcop (r240_integer_den_nonunit d) n

theorem r240_order_three_square (q : r173RotationCoord) (hu : r173RotationUnit q)
    (h : q.1+q.1 = -𝟙) : r173RotationMul q q = r173RotationInv q := by
  apply Prod.ext
  · change q.1*q.1 + -(q.2*q.2) = q.1
    refine (r240_alg_real_square q.1 q.2).trans ?_
    have hnorm : q.1*q.1+q.2*q.2 = 𝟙 := hu
    rw [hnorm,h,mul_neg,mul_one,← h]
    exact r240_alg_neg_sum q.1
  · change q.2*q.1+q.1*q.2 = -q.2
    rw [r240_alg_imag_square,h,mul_neg,mul_one]

theorem r240_order_three_cube (q : r173RotationCoord) (hu : r173RotationUnit q)
    (h : q.1+q.1 = -𝟙) : r173RotationMul q (r173RotationMul q q) = r173RotationOne := by
  rw [r240_order_three_square q hu h]
  exact r173Rotation_mul_inv q hu

theorem r240_order_three_not_one (q : r173RotationCoord) (h : q.1+q.1 = -𝟙) : q ≠ r173RotationOne := by
  intro he
  rw [he] at h
  change (𝟙 : TreeR QStar)+𝟙 = -𝟙 at h
  have hz : r235Embed r235TwoZ = r235Embed (-𝟙) :=
    r235_embed_two.trans (h.trans (r235_embed_neg 𝟙).symm)
  have hn : r235TwoZ ≠ (-𝟙 : TreeZ) := by decide +kernel
  exact hn (TreeR.ofZRα_injective hz)

theorem r240_order_three_not_two (q : r173RotationCoord) (hu : r173RotationUnit q)
    (h : q.1+q.1 = -𝟙) : r173RotationMul q q ≠ r173RotationOne := by
  intro he
  have hh := r240_order_three_cube q hu h
  rw [he,r173Rotation_mul_one] at hh
  exact r240_order_three_not_one q h hh

theorem r240_bin_quaternary_conditional (q : r173RotationCoord) (hu : r173RotationUnit q)
    (h : r235Embed r235ThreeZ*(q.1+q.1) = r235Embed (-r235FourZ)) (n : TreeN) :
    (r240Powers q (TreeN.succ n)).1 ≠ 𝟙 := by
  have hb : ∃ u v : TreeZ, (-r235FourZ)*u+r235ThreeZ*v = 𝟙 :=
    ⟨-𝟙,-𝟙,by decide +kernel⟩
  exact r240_positive_power_no_return_coprime q hu (-r235FourZ) TreeN.one h hb n

end LocalStar.Rootless
