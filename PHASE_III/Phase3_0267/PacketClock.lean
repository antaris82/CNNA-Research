import Phase3_0267.ModeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.ModeClock
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "J" => CNNA.ModeClock.current
local notation "T" => compareRate
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def det2 (x y : C) : F := (x.1*y.2+ -(x.2*y.1))+(x.1*y.2+ -(x.2*y.1))

def total (f : C → F) : List C → F
    | [] => 𝟘
    | x::xs => f x + total f xs

def spread : List C → F
    | [] => 𝟘
    | x::xs => total (fun y => det2 x y * det2 x y) xs + spread xs

theorem two_cross (x y : C) :
        D x*D y+D x*D y = (J x*J y+J x*J y)+(T x*T y+T x*T y)+det2 x y*det2 x y := by
    let X := PE.var o
    let Y := PE.var (s o)
    let U := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    let A := (X*X+Y*Y)*(U*U+V*V)
    let B := (X*X+ -(Y*Y))*(U*U+ -(V*V))
    let H := (X*Y+X*Y)*(U*V+U*V)
    let R := X*V+ -(Y*U)
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        (A+A) ((B+B)+(H+H)+(R+R)*(R+R)) = true from by decide +kernel)

def cross (x : C) (xs : List C) (f : C → F) : F :=
    f x * total f xs + f x * total f xs

theorem cross_step (x y : C) (xs : List C) (f : C → F) :
        cross x (y::xs) f = (f x*f y+f x*f y)+cross x xs f := by
    unfold cross
    rw [total,left_distrib,add_add_add_comm]

theorem total_cross (x : C) (xs : List C) :
        cross x xs D = cross x xs J + cross x xs T +
            total (fun y => det2 x y * det2 x y) xs := by
    induction xs with
    | nil =>
        unfold cross
        simp only [total,mul_zero,zero_add]
    | cons y ys ih =>
        rw [cross_step,cross_step x y ys J,cross_step x y ys T,ih,two_cross,total]
        rw [add_add_add_comm,add_add_add_comm (J x*J y+J x*J y) (T x*T y+T x*T y)]

theorem square_total (x : C) (xs : List C) (f : C → F) :
        total f (x::xs) * total f (x::xs) =
        (f x*f x + total f xs*total f xs) + cross x xs f := by
    unfold cross
    rw [total,right_distrib,left_distrib,left_distrib,mul_comm (total f xs) (f x),
        add_comm (f x*total f xs) (total f xs*total f xs),add_add_add_comm]

theorem packet_clock (xs : List C) :
        total D xs * total D xs = total J xs * total J xs + total T xs * total T xs + spread xs := by
    induction xs with
    | nil => simp only [total,spread,zero_mul,zero_add]
    | cons x xs ih =>
        rw [square_total,square_total x xs J,square_total x xs T,← quadratures,ih,total_cross,spread]
        simp only [add_assoc,add_comm,add_left_comm]

theorem spread_nonneg (xs : List C) : 𝟘 ≤ spread xs := by
    induction xs with
    | nil => exact TreeR.le_refl _
    | cons x xs ih =>
        rw [spread]
        apply c109_add_nonneg _ ih
        clear ih
        induction xs with
        | nil => exact TreeR.le_refl _
        | cons y ys hy =>
            rw [total]
            exact c109_add_nonneg (c109_mul_self_nonneg _) hy

end CNNA.ModeClock
