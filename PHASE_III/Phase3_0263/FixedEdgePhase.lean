import Phase3_0263.FixedEdgeEntryLimit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FixedEdgePhase
open EdgeReturn FixedEdgeMatrix FixedEdgeEntryLimit PolyId SComplex StarCompression VisibleStride

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "t" => omegaRealTwo

def stride (r : F) : F := r*r + -t

theorem jump_identity (r : F) (n : TreeN) :
    let z := shape r n
    z.2.2 = (stride r + -𝟙)*z.2.1 + (stride r + -t)*z.1 + t := by
  induction n with
  | nil =>
    change r*r + -𝟙 = (r*r + -t + -𝟙)*𝟙 + (r*r + -t + -t)*𝟘 + t
    let x := PE.var o
    let u := PE.one + PE.one
    have h : polyCheck (x*x + -PE.one)
        ((x*x + -u + -PE.one)*PE.one + (x*x + -u + -u)*PE.zero + u) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [r]) h
  | cons h n ih =>
    cases h
    let z := shape r n
    let w := stride r
    change w*z.2.2 + -z.2.1 = (w + -𝟙)*z.2.2 + (w + -t)*(z.1+z.2.1) + t
    rw [show z.2.2 = (w + -𝟙)*z.2.1 + (w + -t)*z.1 + t from ih]
    let c := PE.var o
    let a := PE.var TreeN.one
    let b := PE.var TreeN.two
    let u := PE.one + PE.one
    let d := (c + -PE.one)*b + (c + -u)*a + u
    have h : polyCheck (c*d + -b)
        ((c + -PE.one)*d + (c + -u)*(a+b) + u) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [w,z.1,z.2.1]) h

theorem affine (r : F) (n : TreeN) :
    (shape r (s (s n))).1 = stride r * (shape r (s n)).1 + -(shape r n).1 + t := by
  let z := shape r n
  let w := stride r
  change z.1+z.2.1+z.2.2 = w*(z.1+z.2.1) + -z.1 + t
  rw [show z.2.2 = (w + -𝟙)*z.2.1 + (w + -t)*z.1 + t from jump_identity r n]
  let c := PE.var o
  let a := PE.var TreeN.one
  let b := PE.var TreeN.two
  let u := PE.one + PE.one
  have h : polyCheck (a+b + ((c + -PE.one)*b + (c + -u)*a + u))
      (c*(a+b) + -a + u) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [w,z.1,z.2.1]) h

def doubledCos (r : F) (n : TreeN) : F := t + (stride r + -t)*(shape r n).1

theorem doubled_zero (r : F) : doubledCos r o = t := by
  unfold doubledCos
  change t + (stride r + -t)*𝟘 = t
  rw [mul_zero,add_zero]

theorem doubled_one (r : F) : doubledCos r TreeN.one = stride r := by
  unfold doubledCos
  change t + (stride r + -t)*(𝟘+𝟙) = stride r
  rw [zero_add,mul_one,← add_assoc,add_comm t,add_assoc,add_neg_cancel,add_zero]

theorem doubled_recurrence (r : F) (n : TreeN) :
    doubledCos r (s (s n)) = stride r * doubledCos r (s n) + -doubledCos r n := by
  unfold doubledCos
  rw [affine]
  let c := PE.var o
  let a := PE.var TreeN.one
  let b := PE.var TreeN.two
  let u := PE.one + PE.one
  have h : polyCheck (u + (c + -u)*(c*a + -b + u))
      (c*(u + (c + -u)*a) + -(u + (c + -u)*b)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [stride r,(shape r (s n)).1,(shape r n).1]) h

theorem actual_scale (k m n : TreeN) :
    doubledCos (trace k m) n =
      t + (t*(𝟙 + -ofQ (gain k m))) * amplitude k m n := by
  unfold doubledCos stride trace slope amplitude
  let g := PE.var o
  let a := PE.var TreeN.one
  let u := PE.one + PE.one
  let r := u*(u*g + -PE.one)
  have h : polyCheck (u + (r*r + -u + -u)*a)
      (u + (u*(PE.one + -g))*(a * -(u*(u*(u*g))))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (gain k m),(shape (trace k m) n).1]) h

end LocalStar.Rootless.FixedEdgePhase
