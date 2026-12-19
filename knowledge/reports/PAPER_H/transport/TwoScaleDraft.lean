import EdgeReturnDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.TwoScale
open SComplex PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar

def Wave (a : F) (x : TreeN → F) :=
  ∀ n, x (s (s n)) + x n = a * x (s n)

def remove (a : F) (z : TreeN → F) (n : TreeN) :=
  z (s (s n)) + z n + -(a * z (s n))

theorem isolate (a b : F) (x y : TreeN → F) (hx : Wave a x) (hy : Wave b y) (n : TreeN) :
    remove a (fun k => x k + y k) n = (b + -a)*y (s n) := by
  unfold remove
  rw [add_add_add_comm,hx,hy,left_distrib,neg_add]
  let r := PE.var o
  let v := PE.var TreeN.one
  let u := PE.var TreeN.two
  let w := PE.var (s TreeN.two)
  have h : polyCheck ((r*u+v*w)+(-(r*u)+ -(r*w))) ((v + -r)*w) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b,x (s n),y (s n)]) h

theorem separate (a b : F) (x y : TreeN → F) (hx : Wave a x) (hy : Wave b y)
    (hd : b + -a ≠ 𝟘) (n : TreeN) (z : F) :
    remove a (fun k => x k + y k) n = (b + -a)*z ↔ y (s n) = z := by
  rw [isolate a b x y hx hy n]
  constructor
  · exact TreeR.mul_left_cancel_of_ne hd
  · intro h
    rw [h]

theorem determinant (a b x y : F) :
    (x*a+y*b)*(x*a*a*a+y*b*b*b) + -((x*a*a+y*b*b)*(x*a*a+y*b*b)) =
      x*y*a*b*(a + -b)*(a + -b) := by
  let r := PE.var o
  let v := PE.var TreeN.one
  let u := PE.var TreeN.two
  let w := PE.var (s TreeN.two)
  have h : polyCheck ((u*r+w*v)*(u*r*r*r+w*v*v*v) + -((u*r*r+w*v*v)*(u*r*r+w*v*v)))
      (u*w*r*v*(r + -v)*(r + -v)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b,x,y]) h

theorem eliminate (x y z u v : F) :
    x*(u*z + -(v*y)) + -(y*(u*y + -(v*x))) = (x*z + -(y*y))*u := by
  let a := PE.var o
  let b := PE.var TreeN.one
  let c := PE.var TreeN.two
  let d := PE.var (s TreeN.two)
  let e := PE.var (s (s TreeN.two))
  have h : polyCheck (a*(d*c + -(e*b)) + -(b*(d*b + -(e*a)))) ((a*c + -(b*b))*d) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y,z,u,v]) h

theorem unique (x y z w u v r t : F) (h : x*z + -(y*y) ≠ 𝟘) (hx : x ≠ 𝟘)
    (ha : z = u*y + -(v*x)) (hb : w = u*z + -(v*y))
    (hc : z = r*y + -(t*x)) (hd : w = r*z + -(t*y)) :
    u = r ∧ v = t := by
  have he := eliminate x y z u v
  have hf := eliminate x y z r t
  rw [← hb,← ha] at he
  rw [← hd,← hc] at hf
  have hu := TreeR.mul_left_cancel_of_ne h (he.symm.trans hf)
  rw [hu] at ha
  have hv := CRing.add_left_cancel (ha.symm.trans hc)
  have ht := congrArg (fun q : F => -q) hv
  change -(-(v*x)) = -(-(t*x)) at ht
  rw [neg_neg,neg_neg,mul_comm v,mul_comm t] at ht
  exact ⟨hu,TreeR.mul_left_cancel_of_ne hx ht⟩

end LocalStar.Rootless.TwoScale
