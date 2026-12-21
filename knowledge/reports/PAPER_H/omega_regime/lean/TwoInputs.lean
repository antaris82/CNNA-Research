import Relations

open CSR CRing TField TreeR
namespace LocalStar.Rootless.TwoInputs
open OneOrbit SingleDark Relations PolyId

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem total (g : FFLateralSite) (hg : g.arity = o)
        (b : TreeN) (c : Child (r248Arity b)) (f a n : TreeN) (z : C) :
        reading g b c f a n z false + reading g b c f a n z true = N z := by
    let p := ffFoilFeederAnchor g
    let v := orbit b n z
    have hu : N (r240Powers (ffFoilAdjacentCoord b) n) = 𝟙 := c109_powers_unit _ (cr1aef_unit b) n
    have hv : N v = N z := by rw [show v = orbit b n z from rfl,orbit,r173Rotation_norm_mul,hu,one_mul]
    have hs := ff_foil_adjacent_actual_iterate p b c n z.1 z.2
    dsimp only at hs
    unfold reading
    dsimp only
    rw [hs]
    exact (c109_feeder_register_complete g hg b f a c v.1 v.2).trans hv

private theorem scale_aux (L R A W : F)
        (h : sq A + sq (L + -R) + sq (W+W) = sq (L+R)) :
        L*R = sq W + sq (A*c109Half) := by
    let X := PE.var o
    let Y := PE.var TreeN.one
    let T := PE.var TreeN.two
    let Z := PE.var (s TreeN.two)
    let K := PE.var (s (s TreeN.two))
    let lhs := Z*Z + (X + -Y)*(X + -Y) + (T+T)*(T+T)
    let rhs := (X+Y)*(X+Y)
    have hc : polyCheck ((X*Y)*((K+K)*(K+K)) + (lhs*(K*K)))
        ((T*T*((K+K)*(K+K))+(Z*K)*(Z*K)) + rhs*(K*K)) = true := by decide +kernel
    let k := c109Half
    have he : (L*R)*((k+k)*(k+k)) + ((sq A + sq (L + -R) + sq (W+W))*(k*k)) =
        ((W*W)*((k+k)*(k+k))+(A*k)*(A*k)) + sq (L+R)*(k*k) :=
        polyCheck_sound (lookup [L,R,W,A,k]) hc
    have hk : k+k = 𝟙 := c109_half_double
    rw [hk,mul_one,mul_one,mul_one,h] at he
    exact add_right_cancel he

def sumRead (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
        (f a n : TreeN) (z w : C) (l : Bool) : F :=
    reading g b c f a n z l + reading g b c f a n w l

theorem exact_product (g : FFLateralSite) (hg : g.arity = o)
        (b : TreeN) (c : Child (r248Arity b)) (f a n : TreeN) (z w : C) :
        sumRead g b c f a n z w false * sumRead g b c f a n z w true =
            sq (sep z w) + sq (((doubled b n z).1 + (doubled b n w).1)*c109Half) := by
    apply scale_aux
    unfold sumRead
    rw [neg_add,add_add_add_comm (reading g b c f a n z false) (reading g b c f a n w false)
        (-(reading g b c f a n z true)) (-(reading g b c f a n w true)),
        add_add_add_comm (reading g b c f a n z false) (reading g b c f a n w false)
        (reading g b c f a n z true) (reading g b c f a n w true),total g hg,total g hg]
    exact composite g hg b c f a n z w

theorem product_floor (g : FFLateralSite) (hg : g.arity = o)
        (b : TreeN) (c : Child (r248Arity b)) (f a n : TreeN) (z w : C) :
        sq (sep z w) ≤ sumRead g b c f a n z w false * sumRead g b c f a n z w true := by
    rw [exact_product g hg]
    have he := TreeR.add_le_add_left (sq (sep z w))
        (c109_mul_self_nonneg (((doubled b n z).1 + (doubled b n w).1)*c109Half))
    rw [add_zero] at he
    exact he

end LocalStar.Rootless.TwoInputs

#print axioms LocalStar.Rootless.TwoInputs.total
#print axioms LocalStar.Rootless.TwoInputs.exact_product
#print axioms LocalStar.Rootless.TwoInputs.product_floor
