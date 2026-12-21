import TwoInputs

open CSR CRing TField TreeR
namespace LocalStar.Rootless.TimePair
open OneOrbit SingleDark Relations TwoInputs PolyId

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "N" => r173RotationNorm
local notation "P" => r240Powers
local notation "Q" => ffFoilAdjacentCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem delayed_area (b h : TreeN) (z : C) :
        sep z (orbit b h z) = (P (Q b) h).2 * N z := by
    let x := PE.var o
    let y := PE.var TreeN.one
    let a := PE.var TreeN.two
    let r := PE.var (s TreeN.two)
    have hc : polyCheck (x*(r*x+a*y) + -(y*(a*x + -(r*y)))) (r*(x*x+y*y)) = true := by decide +kernel
    exact polyCheck_sound (lookup [z.1,z.2,(P (Q b) h).1,(P (Q b) h).2]) hc

theorem delayed_state (b h n : TreeN) (z : C) :
        orbit b n (orbit b h z) = orbit b (n+h) z := by
    unfold orbit
    rw [power_add, r173Rotation_mul_assoc]

theorem delayed_read (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
        (f a n h : TreeN) (z : C) (l : Bool) :
        reading g b c f a n (orbit b h z) l = reading g b c f a (n+h) z l := by
    let p := ffFoilFeederAnchor g
    have he := ff_foil_adjacent_actual_iterate p b c h z.1 z.2
    dsimp only at he
    unfold reading
    dsimp only
    rw [omegaHaarCompletion_responseIterate_add p _ _ n h,he]
    rfl

theorem delay_floor (g : FFLateralSite) (hg : g.arity = o)
        (b : TreeN) (c : Child (r248Arity b)) (f a n h : TreeN) (z : C) :
        let t := fun j => reading g b c f a j z
        sq ((P (Q b) h).2 * N z) ≤
            (t n false + t (n+h) false) * (t n true + t (n+h) true) := by
    have he := product_floor g hg b c f a n z (orbit b h z)
    unfold sumRead at he
    rw [delayed_area,delayed_read,delayed_read] at he
    exact he

theorem lag_ne (b h : TreeN) : (P (Q b) (s h)).2 ≠ 𝟘 := by
    intro hz
    apply lag_visible b h
    let u := P (Q b) (s h)
    change u.2 = 𝟘 at hz
    change u.2*u.1+u.1*u.2 = 𝟘
    rw [hz,zero_mul,mul_zero,add_zero]

end LocalStar.Rootless.TimePair

#print axioms LocalStar.Rootless.TimePair.delayed_area
#print axioms LocalStar.Rootless.TimePair.delayed_state
#print axioms LocalStar.Rootless.TimePair.delayed_read
#print axioms LocalStar.Rootless.TimePair.delay_floor
#print axioms LocalStar.Rootless.TimePair.lag_ne
