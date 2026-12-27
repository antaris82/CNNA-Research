import Phase3_0261.CL288JointStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.JointStep

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "h" => c109Half

def area (v w : C) : F := v.1*w.2+ -(v.2*w.1)
def cross (v w : C) : F :=
    ((v.1+v.2)*(v.1+ -v.2)+(w.1+w.2)*(w.1+ -w.2))*h

theorem diagonal_area (v w : C) :
        ((w.1+w.2)*(v.1+ -v.2)+ -((v.1+v.2)*(w.1+ -w.2)))*h = area v w := by
    have hc : (w.1+w.2)*(v.1+ -v.2)+ -((v.1+v.2)*(w.1+ -w.2)) =
            area v w + area v w := by
        let X := PE.var o
        let Y := PE.var (s o)
        let Z := PE.var (s (s o))
        let T := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [v.1,v.2,w.1,w.2]) (show polyCheck
            ((Z+T)*(X+ -Y)+ -((X+Y)*(Z+ -T))) ((X*T+ -(Y*Z))+(X*T+ -(Y*Z))) = true from by decide +kernel)
    rw [hc,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem lagrange (x y z t : F) :
        ((x*x)*h+(y*y)*h)*((z*z)*h+(t*t)*h) =
        ((x*z+y*t)*h)*((x*z+y*t)*h)+((y*z+ -(x*t))*h)*((y*z+ -(x*t))*h) := by
    have ha := r173Rotation_norm_identity x y z (-t)
    rw [mul_neg,neg_neg,mul_neg,r67C_id7] at ha
    rw [← right_distrib,← right_distrib,mul_mul_mul_comm (x*x+y*y) h (z*z+t*t),
        ← ha,right_distrib,mul_mul_mul_comm (x*z+y*t) (x*z+y*t) h,
        mul_mul_mul_comm (y*z+ -(x*t)) (y*z+ -(x*t)) h]

theorem product_gap (v w : C) :
        (plus v+plus w)*(minus v+minus w) = cross v w*cross v w+area v w*area v w := by
    unfold plus minus cross
    rw [lagrange,diagonal_area]

theorem scaled_area (t a : F) (v w : C) :
        area (M (creal t) v) (M (creal a) w) = t*a*area v w := by
    rw [creal_scale,creal_scale]
    change t*v.1*(a*w.2)+ -(t*v.2*(a*w.1)) = t*a*(v.1*w.2+ -(v.2*w.1))
    rw [mul_mul_mul_comm t v.1 a,mul_mul_mul_comm t v.2 a,left_distrib,mul_neg]

theorem rotated_area (u v : C) :
        area v (M u v) = u.2*D v := by
    let X := PE.var o
    let Y := PE.var (s o)
    let A := PE.var (s (s o))
    let B := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [v.1,v.2,u.1,u.2]) (show polyCheck
        (X*(B*X+A*Y)+ -(Y*(A*X+ -(B*Y)))) (B*(X*X+Y*Y)) = true from by decide +kernel)

def gap (b : TreeN) (u : C) : F := cl104Beta b*(cl104Beta b*cl104A b)*u.2

theorem first_area (b : TreeN) (u : C) (w : State) (hw : quiet w)
        (hx : r173RotationUnit w.x) :
        area (pulse b u w o) (pulse b u w (s o)) = gap b u := by
    change D w.x = 𝟙 at hx
    rw [emission b u w hw,emission b u w hw,scaled_area,cl104_pow_succ,cl104_pow_zero,
        mul_one,mul_one,outletPhase,outletPhase,r240_power_succ]
    change cl104Beta b*(cl104Beta b*cl104A b)*area (M w.x r173RotationOne)
        (M w.x (M u r173RotationOne)) = _
    rw [r173Rotation_mul_one,r173Rotation_mul_one,r173Rotation_mul_comm w.x u,rotated_area,hx,mul_one]
    rfl

theorem two_tick_gap (b : TreeN) (u : C) (w : State) (hw : quiet w)
        (hx : r173RotationUnit w.x) :
        gap b u*gap b u ≤ book plus b u w (s (s o))*book minus b u w (s (s o)) := by
    let v := pulse b u w o
    let t := pulse b u w (s o)
    change gap b u*gap b u ≤ (plus t+(plus v+𝟘))*(minus t+(minus v+𝟘))
    rw [add_zero,add_zero,add_comm (plus t),add_comm (minus t),product_gap]
    have ha : area v t = gap b u := first_area b u w hw hx
    rw [ha]
    have hh := TreeR.add_le_add_right (gap b u*gap b u) (c109_mul_self_nonneg (cross v t))
    rw [zero_add] at hh
    exact hh

theorem native_gap_pos (b : TreeN) : 𝟘 < gap b (rotor b)*gap b (rotor b) := by
    have hb : 𝟘 < cl104Beta b*cl104Beta b := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have ha := native_outlet_amplitude_pos b
    change 𝟘 < cl104Beta b*(cl104Beta b*cl104A b)*cl104Beta b*
        (cl104Beta b*(cl104Beta b*cl104A b)*cl104Beta b)
    rw [mul_mul_mul_comm (cl104Beta b*(cl104Beta b*cl104A b)) (cl104Beta b)
        (cl104Beta b*(cl104Beta b*cl104A b)),← mul_assoc (cl104Beta b) (cl104Beta b) (cl104A b)]
    exact TreeR.mul_pos (TreeR.mul_pos (TreeR.mul_pos hb ha) (TreeR.mul_pos hb ha)) hb

theorem two_occupied (b : TreeN) (w : State) (hw : quiet w) (hx : r173RotationUnit w.x) :
        𝟘 < book plus b (rotor b) w (s (s o))*book minus b (rotor b) w (s (s o)) :=
    TreeR.lt_of_lt_of_le (native_gap_pos b) (two_tick_gap b (rotor b) w hw hx)

end CNNA.JointStep
