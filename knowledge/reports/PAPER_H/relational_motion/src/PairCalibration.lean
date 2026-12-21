import RelativeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock
open LocalStar.Rootless.ResponseCone
namespace CNNA.RelativeClock
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "J" => CNNA.ModeClock.current
local notation "T" => compareRate

def between (g h : Boost) : Boost :=
    ⟨g.u*h.v,g.v*h.u,TreeR.mul_pos g.up h.vp,TreeR.mul_pos g.vp h.up,by
        rw [mul_mul_mul_comm,g.unit,mul_comm h.v,h.unit,one_mul]⟩

theorem through (g h l : Boost) (z : NullPair) :
        boost (between g h) (boost (between h l) z) = boost (between g l) z := by
    apply Prod.ext
    · change g.u*h.v*(h.u*l.v*z.1) = g.u*l.v*z.1
      rw [← mul_assoc,← mul_assoc,mul_assoc g.u h.v,mul_comm h.v,h.unit,mul_one]
    · change g.v*h.u*(h.v*l.u*z.2) = g.v*l.u*z.2
      rw [← mul_assoc,← mul_assoc,mul_assoc g.v h.u,h.unit,mul_one]

theorem calibrated (g h : Boost) (x y : C)
        (gx : g.u*T x = 𝟙+J x) (gy : g.v*T x = 𝟙+ -(J x))
        (hx : h.u*T y = 𝟙+J y) (hy : h.v*T y = 𝟙+ -(J y)) :
        (between g h).u * relRate x y = relDen x y + relNum x y ∧
        (between g h).v * relRate x y = relDen x y + -relNum x y := by
    let X := PE.var o
    let Y := PE.var (s o)
    constructor
    · change g.u*h.v*(T x*T y) = _
      rw [mul_mul_mul_comm,gx,hy]
      exact polyCheck_sound (lookup [J x,J y]) (show polyCheck
        ((PE.one+X)*(PE.one+ -Y)) ((PE.one+ -(X*Y))+(X+ -Y)) = true from by decide +kernel)
    · change g.v*h.u*(T x*T y) = _
      rw [mul_mul_mul_comm,gy,hx]
      exact polyCheck_sound (lookup [J x,J y]) (show polyCheck
        ((PE.one+ -X)*(PE.one+Y)) ((PE.one+ -(X*Y))+ -(X+ -Y)) = true from by decide +kernel)

end CNNA.RelativeClock
