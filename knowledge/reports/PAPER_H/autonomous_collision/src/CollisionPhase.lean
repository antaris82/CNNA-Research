import NativeMode

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.CollisionPhase
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "Z" => r173RotationCoord

structure Mode where
    c : F
    p : F
    e : F

def time (x : Mode) : Z := (x.c,x.e)
def space (x : Mode) : Z := (x.c,x.p)
def a2 (x : Mode) : F := D (space x)
def m2 (x : Mode) : F := x.e*x.e+ -(x.p*x.p)
def plus (x : Mode) : F := x.e+x.p
def minus (x : Mode) : F := x.e+ -x.p
def gram (x y : Mode) : F := x.e*y.e+ -(x.p*y.p)
def orient (x y : Mode) : F := x.p*y.e+ -(x.e*y.p)
def valid (x : Mode) : Prop := D (time x) = 𝟙

structure Match (x y u v : Mode) : Prop where
    first : a2 u = a2 x
    second : a2 v = a2 y
    walk : M (space u) (space v) = M (space x) (space y)
    tick : M (time u) (time v) = M (time x) (time y)

theorem native_mode (b : TreeN) (q : Z) (e : F) (hq : r173RotationUnit q)
        (he : ModeClock.shell (ModeClock.shift b q) (ModeClock.gap b) e) :
        valid ⟨ModeClock.traceHalf b q,ModeClock.shift b q,e⟩ := by
    change ModeClock.traceHalf b q * ModeClock.traceHalf b q + e*e = 𝟙
    rw [show e*e = _ from he]
    exact ModeClock.unit_symbol b q hq

theorem mass (x : Mode) (hx : valid x) : m2 x = 𝟙+ -a2 x := by
    change x.c*x.c+x.e*x.e=𝟙 at hx
    change x.e*x.e+ -(x.p*x.p) = 𝟙+ -(x.c*x.c+x.p*x.p)
    rw [← hx,neg_add,add_add_add_comm,add_neg_cancel,zero_add]

theorem product (x : Mode) : plus x * minus x = m2 x := by
    let E := PE.var o
    let P := PE.var (s o)
    exact polyCheck_sound (lookup [x.e,x.p]) (show polyCheck
        ((E+P)*(E+ -P)) (E*E+ -(P*P)) = true from by decide +kernel)

theorem read_gram (x y : Mode) :
        gram x y = (M (space x) (space y)).1+ -(M (time x) (time y)).1 := by
    change _ = (x.c*y.c+ -(x.p*y.p))+ -(x.c*y.c+ -(x.e*y.e))
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]
    rfl

theorem invariant {x y u v : Mode} (h : Match x y u v) : gram u v = gram x y := by
    rw [read_gram,read_gram x y,h.walk,h.tick]

theorem determinant (x y : Mode) :
        orient x y * orient x y = gram x y * gram x y + -(m2 x * m2 y) := by
    let E := PE.var o
    let P := PE.var (s o)
    let H := PE.var (s (s o))
    let Q := PE.var (s (s (s o)))
    let R := P*H+ -(E*Q)
    let G := E*H+ -(P*Q)
    exact polyCheck_sound (lookup [x.e,x.p,y.e,y.p]) (show polyCheck
        (R*R) (G*G+ -((E*E+ -(P*P))*(H*H+ -(Q*Q)))) = true from by decide +kernel)

theorem reflected {x y u v : Mode} (h : Match x y u v) (hx : valid x) (hy : valid y)
        (hu : valid u) (hv : valid v) (hn : orient u v ≠ orient x y) :
        orient u v = -orient x y := by
    have hh : orient u v * orient u v = orient x y * orient x y := by
        rw [determinant,determinant x y,invariant h,mass u hu,mass v hv,h.first,h.second,
            mass x hx,mass y hy]
    have hn' : orient u v+ -orient x y ≠ 𝟘 :=
        fun e => hn (add_right_cancel (e.trans (add_neg_cancel (orient x y)).symm))
    have f (i j : F) : (i+ -j)*(i+j) = i*i+ -(j*j) := by
        let I := PE.var o
        let J := PE.var (s o)
        exact polyCheck_sound (lookup [i,j]) (show polyCheck
            ((I+ -J)*(I+J)) (I*I+ -(J*J)) = true from by decide +kernel)
    have ht : (orient u v+ -orient x y)*(orient u v+orient x y)=𝟘 := by
        rw [f,hh,add_neg_cancel]
    exact add_right_cancel ((TreeR.eq_zero_of_mul_eq_zero_of_ne hn' ht).trans
        (neg_add_cancel (orient x y)).symm)

theorem cross (x y : Mode) : plus x * minus y = gram x y + orient x y := by
    let E := PE.var o
    let P := PE.var (s o)
    let H := PE.var (s (s o))
    let Q := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [x.e,x.p,y.e,y.p]) (show polyCheck
        ((E+P)*(H+ -Q)) ((E*H+ -(P*Q))+(P*H+ -(E*Q))) = true from by decide +kernel)

theorem aligned {x y u v : Mode} (h : Match x y u v) (hy : valid y)
        (hv : valid v) (hpos : 𝟘 < minus v) (hr : orient u v = -orient x y) :
        plus u * minus y = plus v * minus x := by
    have hc : plus u * minus v = plus y * minus x := by
        rw [cross,cross,invariant h,hr]
        unfold gram orient
        rw [neg_add,neg_neg,mul_comm y.e x.e,mul_comm y.p x.p,mul_comm y.p x.e,
            mul_comm y.e x.p,add_comm (-(x.p*y.e))]
    apply TreeR.mul_left_cancel_of_apart (Or.inr hpos)
    rw [← mul_assoc,mul_comm (minus v),hc,mul_comm (plus y),mul_assoc,product,
        ← mul_assoc (minus v),mul_comm (minus v),product,mass v hv,h.second,
        mass y hy,mul_comm]

def width (c u v : F) : F := u*u+v*v+(c+c)*(u*v)
def phaseKey (a b : F) (t r : Z) := a+b+ -((M t r).1+(M t r).1)

theorem identity (x y : Mode) (hx : valid x) (hy : valid y) :
        width (M (time x) (time y)).1 (plus x) (plus y) =
        phaseKey (a2 x) (a2 y) (M (time x) (time y)) (M (space x) (space y)) := by
    let C := PE.var o
    let P := PE.var (s o)
    let E := PE.var (s (s o))
    let B := PE.var (s (s (s o)))
    let Q := PE.var (s (s (s (s o))))
    let H := PE.var (s (s (s (s (s o)))))
    let U := E+P
    let V := H+Q
    let T := C*B+ -(E*H)
    let R := C*B+ -(P*Q)
    let Z₁ := T*R+ -((E*B+C*H)*(P*B+C*Q))
    have aux : width (M (time x) (time y)).1 (plus x) (plus y) =
        phaseKey (a2 x) (a2 y) (M (time x) (time y)) (M (space x) (space y))
        + (D (time x)+ -𝟙)*((y.c*y.c+y.c*y.c)+ -(y.e*y.p+y.e*y.p)+ -𝟙)
        + (D (time y)+ -𝟙)*(𝟙+ -(x.e*x.e+x.e*x.e)+ -(x.e*x.p+x.e*x.p)) := by
        exact polyCheck_sound (lookup [x.c,x.p,x.e,y.c,y.p,y.e]) (show polyCheck
            (U*U+V*V+(T+T)*(U*V))
            ((C*C+P*P+(B*B+Q*Q)+ -(Z₁+Z₁))+
            (C*C+E*E+ -PE.one)*((B*B+B*B)+ -(H*Q+H*Q)+ -PE.one)+
            (B*B+H*H+ -PE.one)*(PE.one+ -(E*E+E*E)+ -(E*P+E*P))) = true from by decide +kernel)
    unfold valid at hx hy
    rw [aux,hx,hy,add_neg_cancel,zero_mul,zero_mul,add_zero,add_zero]

theorem width_preserved {x y u v : Mode} (h : Match x y u v) (hx : valid x) (hy : valid y)
        (hu : valid u) (hv : valid v) :
        width (M (time x) (time y)).1 (plus u) (plus v) =
        width (M (time x) (time y)).1 (plus x) (plus y) := by
    rw [identity x y hx hy,← h.tick,identity u v hu hv,h.walk,h.first,h.second]

theorem scaled (c a b d : F) : width c a b * (d*d) = width c (a*d) (b*d) := by
    unfold width
    rw [right_distrib,right_distrib,mul_assoc (c+c),mul_mul_mul_comm a a d,
        mul_mul_mul_comm b b d,mul_mul_mul_comm a b d]

theorem reflection_axis {x y u v : Mode} (h : Match x y u v) (hx : valid x) (hy : valid y)
        (hu : valid u) (hv : valid v) (hpos : 𝟘 < minus v) (hn : orient u v ≠ orient x y) :
        width (M (time x) (time y)).1 (plus x) (plus y) * (minus x*minus x) =
        width (M (time x) (time y)).1 (minus x) (minus y) * (plus u*plus u) := by
    have hh := aligned h hy hv hpos (reflected h hx hy hu hv hn)
    rw [← width_preserved h hx hy hu hv,scaled,scaled,← hh,mul_comm (minus x) (plus u),
        mul_comm (minus y) (plus u)]

theorem defect (c a b u v : F) :
        width c a b*((u+v)*(u+v)) + -(width c u v*((a+b)*(a+b))) =
        (𝟙+𝟙+ -(c+c))*((a*v+ -(b*u))*(a*u+ -(b*v))) := by
    let C := PE.var o
    let A := PE.var (s o)
    let B := PE.var (s (s o))
    let U := PE.var (s (s (s o)))
    let V := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [c,a,b,u,v]) (show polyCheck
        ((A*A+B*B+(C+C)*(A*B))*((U+V)*(U+V))+ -((U*U+V*V+(C+C)*(U*V))*((A+B)*(A+B))))
        ((PE.one+PE.one+ -(C+C))*((A*V+ -(B*U))*(A*U+ -(B*V)))) = true from by decide +kernel)

end CNNA.CollisionPhase
