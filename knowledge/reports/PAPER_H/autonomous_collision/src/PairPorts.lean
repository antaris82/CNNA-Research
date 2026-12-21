import CollisionPhase
import PacketClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock
namespace CNNA.CollisionPhase
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => r173RotationNorm
local notation "Z" => r173RotationCoord
local notation "J" => CNNA.ModeClock.current
local notation "T" => compareRate

def opposite (x y : Z) : Z := (x.1*y.2,x.2*y.1)

theorem weight (x y : Z) :
        D (opposite x y) + D (opposite x y) = D x*D y+ -(J x*J y) := by
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let H := PE.var (s (s (s o)))
    let R := A*H*(A*H)+B*C*(B*C)
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        (R+R) ((A*A+B*B)*(C*C+H*H)+ -((A*A+ -(B*B))*(C*C+ -(H*H)))) = true from by decide +kernel)

theorem flux (x y : Z) :
        J (opposite x y) + J (opposite x y) = J x*D y + -(D x*J y) := by
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let H := PE.var (s (s (s o)))
    let R := A*H*(A*H)+ -(B*C*(B*C))
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        (R+R) ((A*A+ -(B*B))*(C*C+H*H)+ -((A*A+B*B)*(C*C+ -(H*H)))) = true from by decide +kernel)

theorem delay (x y : Z) : T (opposite x y)+T (opposite x y) = T x*T y := by
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let H := PE.var (s (s (s o)))
    let R := A*H*(B*C)+A*H*(B*C)
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        (R+R) ((A*B+A*B)*(C*H+C*H)) = true from by decide +kernel)

def reads (a : Mode) (m : F) (x : Z) := r173RotationUnit x ∧ eigen a.p m a.e x

theorem optical (a : Mode) (m : F) (x : Z) (h : reads a m x) :
        a.e*J x = a.p ∧ a.e*T x=m := by
    have hu : D x = 𝟙 := h.1
    have j := current_response _ _ _ _ h.2
    have t := rate_response _ _ _ _ h.2
    rw [hu,mul_one] at j t
    exact ⟨j,t⟩

def scaledRead (a b : Mode) (x y : Z) (f : Z → F) :=
    a.e*b.e*(f (opposite x y)+f (opposite x y))

theorem ports {a b : Mode} {m n : F} {x y : Z} (hx : reads a m x) (hy : reads b n y) :
        scaledRead a b x y D = gram a b ∧ scaledRead a b x y J = orient a b ∧
        scaledRead a b x y T = m*n := by
    have h := optical _ _ _ hx
    have k := optical _ _ _ hy
    have h1 : D x = 𝟙 := hx.1
    have k1 : D y = 𝟙 := hy.1
    unfold scaledRead
    constructor
    · rw [weight,h1,k1,one_mul,left_distrib,mul_one,mul_neg,mul_mul_mul_comm a.e b.e,
          h.1,k.1]
      rfl
    constructor
    · rw [flux,h1,k1,mul_one,one_mul,left_distrib,mul_neg,mul_assoc a.e b.e (J y),k.1,
          mul_comm a.e b.e,mul_assoc,h.1,mul_comm b.e a.p]
      rfl
    · rw [delay,mul_mul_mul_comm,h.2,k.2]

theorem measured_reversal {a b c d : Mode} {m n : F} {x y z w : Z}
        (ha : valid a) (hb : valid b) (hc : valid c) (hd : valid d)
        (hx : reads a m x) (hy : reads b n y) (hz : reads c m z) (hw : reads d n w)
        (h : Match a b c d) (hn : orient c d ≠ orient a b) :
        scaledRead c d z w D = scaledRead a b x y D ∧
        scaledRead c d z w J = -scaledRead a b x y J ∧
        scaledRead c d z w T = scaledRead a b x y T := by
    obtain ⟨h₁,h₂,h₃⟩ := ports hx hy
    obtain ⟨k₁,k₂,k₃⟩ := ports hz hw
    rw [h₁,h₂,h₃,k₁,k₂,k₃]
    exact ⟨invariant h,reflected h ha hb hc hd hn,rfl⟩

end CNNA.CollisionPhase
