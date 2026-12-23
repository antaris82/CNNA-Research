import FreeFlight

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.SixArm CNNA.FreeFlight
namespace CNNA.AsyncWidth

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord

theorem scatter_separate (a b h k q m n : F) :
    scatter (a+b) (h+ -k+(m*a+ -(n*b)))
        (q+(m+m)*h+m*m*a+(n+n)*k+n*n*b) =
    scatter (a+b) (h+ -k) q+
        (m+n)*((a*k+b*h)+(a*k+b*h))+(m+n)*(m+n)*(a*b) := by
    unfold scatter sq
    let A := PE.var o
    let B := PE.var (s o)
    let H := PE.var (s (s o))
    let K := PE.var (s (s (s o)))
    let Q := PE.var (s (s (s (s o))))
    let M := PE.var (s (s (s (s (s o)))))
    let T := PE.var (s (s (s (s (s (s o))))))
    exact polyCheck_sound (lookup [a,b,h,k,q,m,n]) (show polyCheck
        ((A+B)*(Q+(M+M)*H+M*M*A+(T+T)*K+T*T*B)+
            -((H+ -K+(M*A+ -(T*B)))*(H+ -K+(M*A+ -(T*B)))))
        ((A+B)*Q+ -((H+ -K)*(H+ -K))+
            (M+T)*((A*K+B*H)+(A*K+B*H))+(M+T)*(M+T)*(A*B)) = true from by decide +kernel)

section Actual
variable (p : N) (c : Site) (b : TreeN) (z : C) (x : V p) (L : List TreeN)
local notation "f" => channel p c x false
local notation "g" => channel p c x true

def separateSecond (m n : TreeN) : F :=
    second (L.map (fun j => m+j)) (channel p c (path p c b z x m) false) +
    second (L.map (fun j => n+j)) (channel p c (path p c b z x n) true)

def separateWidth (m n : TreeN) : F :=
    scatter (energy L f g) (separateReads p c b z x L m n) (separateSecond p c b z x L m n)

variable (hz : r173RotationUnit z)
include hz

theorem separate_second (m n : TreeN) :
    separateSecond p c b z x L m n = originSq L f g +
        (tick m+tick m)*first L f+sq (tick m)*total L f+
        (tick n+tick n)*first L g+sq (tick n)*total L g := by
    unfold separateSecond originSq
    rw [(band_values p c b z x L hz false m).2.2,
        (band_values p c b z x L hz true n).2.2,shift_second,shift_second]
    rw [← add_assoc,← add_assoc]
    rw [add_assoc (second L f),add_comm (_ + _) (second L g),← add_assoc,
        ← add_assoc,add_comm (second L g) (second L f)]

theorem separate_width (m n : TreeN) :
    separateWidth p c b z x L m n = initialSpread L f g+
        (tick m+tick n)*(mixed L f g+mixed L f g)+
        (tick m+tick n)*(tick m+tick n)*(total L f*total L g) := by
    rw [separateWidth,asynchronous p c b z x L hz,separate_second p c b z x L hz]
    unfold initialSpread FreeFlight.energy offset mixed sq
    exact scatter_separate _ _ _ _ _ _ _

theorem same_sum_width (m n r t : TreeN) (h : m+n = r+t) :
    separateWidth p c b z x L m n = separateWidth p c b z x L r t := by
    rw [separate_width p c b z x L hz,separate_width p c b z x L hz,
        ← tick_add, ← tick_add, h]

omit hz in
theorem synchronous_width (n : TreeN) :
    separateWidth p c b z x L n n = width p c b z x L n := rfl

end Actual
end CNNA.AsyncWidth
