import LocalStar.PolyIdentity
import TreeAnalysis.OrderedField
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): support source candidates/CL-218/38478761abf844c7b46ccdbe631ab090/CollectiveSpectrumDraft.lean bound by sha256 in the accepted candidate's support.tsv, body verbatim; integrated as native module Phase3_0220.CL218CollectiveSpectrum.

open CSR CRing TField TOField
namespace LocalStar.Rootless.CollectiveSpectrum
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure Col (K : Type) where
    r : K
    x : K
    b : K
    y : K

section Formulas
variable {K : Type} [Add K] [Mul K] [Neg K]

def first (a s c : K) (z : Col K) : Col K :=
    let j := z.r + c*z.b
    ⟨z.r + -(a*j) + s*z.x, z.x + -(s*j) + -(a*z.x), z.b, z.y⟩

def second (b t c : K) (z : Col K) : Col K :=
    let j := z.b + c*z.r
    ⟨z.r, z.x, z.b + -(b*j) + t*z.y, z.y + -(t*j) + -(b*z.y)⟩

def word (a s b t c : K) (z : Col K) : Col K :=
    second b t c (first a s c z)

def det3 (a b c d e f g h i : K) : K :=
    a*(e*i + -(f*h)) + -(b*(d*i + -(f*g))) + c*(d*h + -(e*g))

def det4 (p q r s : Col K) : K :=
    p.r*det3 q.x q.b q.y r.x r.b r.y s.x s.b s.y +
    -(p.x*det3 q.r q.b q.y r.r r.b r.y s.r s.b s.y) +
    p.b*det3 q.r q.x q.y r.r r.x r.y s.r s.x s.y +
    -(p.y*det3 q.r q.x q.b r.r r.x r.b s.r s.x s.b)

def shifted (a s b t c u z x : K) : K :=
    let f := word a s b t c
    let i := f ⟨u,z,z,z⟩
    let j := f ⟨z,u,z,z⟩
    let k := f ⟨z,z,u,z⟩
    let l := f ⟨z,z,z,u⟩
    det4 ⟨(x+u)+ -i.r,-i.x,-i.b,-i.y⟩ ⟨-j.r,(x+u)+ -j.x,-j.b,-j.y⟩
        ⟨-k.r,-k.x,(x+u)+ -k.b,-k.y⟩ ⟨-l.r,-l.x,-l.b,(x+u)+ -l.y⟩

def raw (a b c u x f g : K) : K :=
    (x*x+(a+a)*x+f)*(x*x+(b+b)*x+g) + -((c*c)*(x+u)*(a*x+f)*(b*x+g))

def twiceSum (a b r : K) : K := (a+a)+(b+b)+ -(a*b*r)

def fourProduct (a b r u : K) : K := (a+a)*(b+b)*(u+ -r)

def reduced (a b r u x : K) : K :=
    x*x*x*x + twiceSum a b r*x*x*(x+u) + fourProduct a b r u*(x+u)*(x+u)

end Formulas

section Ring
variable {K : Type} [CRing K]

theorem shift_expansion (a s b t c x : K) :
    shifted a s b t c 𝟙 𝟘 x = raw a b c 𝟙 x (a*a+s*s) (b*b+t*t) := by
    let A := PE.var TreeN.zero
    let S := PE.var TreeN.one
    let B := PE.var TreeN.two
    let T := PE.var (TreeN.succ TreeN.two)
    let C := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    let X := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
    have hc : polyCheck (shifted A S B T C PE.one PE.zero X)
        (raw A B C PE.one X (A*A+S*S) (B*B+T*T)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,s,b,t,c,x]) hc

theorem shift_reduction (a b c x : K) :
    raw a b c 𝟙 x (a+a) (b+b) = reduced a b (c*c) 𝟙 x := by
    let A := PE.var TreeN.zero
    let B := PE.var TreeN.one
    let C := PE.var TreeN.two
    let X := PE.var (TreeN.succ TreeN.two)
    have hc : polyCheck (raw A B C PE.one X (A+A) (B+B))
        (reduced A B (C*C) PE.one X) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,x]) hc

theorem characteristic (a s b t c x : K) (ha : a*a+s*s=a+a) (hb : b*b+t*t=b+b) :
    shifted a s b t c 𝟙 𝟘 x = reduced a b (c*c) 𝟙 x := by
    rw [shift_expansion, ha, hb, shift_reduction]

def traceDefect (a s b t c : K) : K :=
    let V := word a s b t c
    (𝟙 + -(V ⟨𝟙,𝟘,𝟘,𝟘⟩).r) + (𝟙 + -(V ⟨𝟘,𝟙,𝟘,𝟘⟩).x) +
    (𝟙 + -(V ⟨𝟘,𝟘,𝟙,𝟘⟩).b) + (𝟙 + -(V ⟨𝟘,𝟘,𝟘,𝟙⟩).y)

theorem trace_formula (a s b t c : K) :
    traceDefect a s b t c = twiceSum a b (c*c) := by
    let A := PE.var TreeN.zero
    let S := PE.var TreeN.one
    let B := PE.var TreeN.two
    let T := PE.var (TreeN.succ TreeN.two)
    let C := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    let V := word A S B T C
    let z := PE.zero
    let u := PE.one
    have hc : polyCheck ((u + -(V ⟨u,z,z,z⟩).r) + (u + -(V ⟨z,u,z,z⟩).x) +
        (u + -(V ⟨z,z,u,z⟩).b) + (u + -(V ⟨z,z,z,u⟩).y))
        (twiceSum A B (C*C)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,s,b,t,c]) hc

theorem determinant_formula (a s b t c : K) (ha : a*a+s*s=a+a) (hb : b*b+t*t=b+b) :
    shifted a s b t c 𝟙 𝟘 𝟘 = fourProduct a b (c*c) 𝟙 := by
    rw [characteristic a s b t c 𝟘 ha hb]
    unfold reduced
    rw [mul_zero, mul_zero, zero_mul, zero_add, zero_add, zero_add, mul_one, mul_one]

def two : K := 𝟙+𝟙

def four : K := two + two

def eight : K := four + four

def decay (l : K) : K := eight*l*(𝟙 + -l)

def spin (l r x : K) : K := four*(𝟙 + -(l+l))*r*x

theorem spin_square (l r x : K) (hr : r*r=l) (hx : x*x=𝟙+ -l) :
    spin l r x * spin l r x =
    (four*(𝟙 + -(l+l)))*(four*(𝟙 + -(l+l)))*l*(𝟙+ -l) := by
    have aux (a : K) : (a*r*x)*(a*r*x) = (a*a)*(r*r)*(x*x) := by
        let A := PE.var TreeN.zero
        let R := PE.var TreeN.one
        let X := PE.var TreeN.two
        have hc : polyCheck ((A*R*X)*(A*R*X)) ((A*A)*(R*R)*(X*X)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [a,r,x]) hc
    unfold spin
    rw [aux,hr,hx]

theorem calibrated (l r x : K) (hr : r*r=l) (hx : x*x=𝟙+ -l) :
    decay l * decay l + spin l r x * spin l r x = decay l + decay l := by
    rw [spin_square l r x hr hx]
    let L := PE.var TreeN.zero
    let u := PE.one
    let f := (u+u)+(u+u)
    let d := (f+f)*L*(u+ -L)
    let g := f*(u + -(L+L))
    have hc : polyCheck (d*d + g*g*L*(u+ -L)) (d+d) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [l]) hc

def firstLoss (a s b t c r x : K) : K :=
    let z := word a s b t c ⟨r,x,𝟘,𝟘⟩
    𝟙 + -(r*(z.r + c*z.b) + x*z.x)

theorem first_loss (a s b t c r x : K) :
    firstLoss a s b t c r x =
    𝟙 + -(r*r+x*x) + a*(r*r+x*x) + b*(c*c)*((𝟙 + -a)*(r*r) + s*r*x) := by
    let A := PE.var TreeN.zero
    let S := PE.var TreeN.one
    let B := PE.var TreeN.two
    let T := PE.var (TreeN.succ TreeN.two)
    let C := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    let R := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
    let X := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
    let z := word A S B T C ⟨R,X,PE.zero,PE.zero⟩
    let u := PE.one
    have hc : polyCheck (u + -(R*(z.r+C*z.b)+X*z.x))
        (u + -(R*R+X*X) + A*(R*R+X*X) + B*(C*C)*((u + -A)*(R*R) + S*R*X)) =
        true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,s,b,t,c,r,x]) hc

def lossFactor (l : K) : K :=
    (four + 𝟙) + -((four*(four+𝟙))*l) + (four*four)*l*l

theorem loss_formula (l b t c r x : K) (hr : r*r=l) (hx : x*x=𝟙+ -l) :
    firstLoss (decay l) (spin l r x) b t c r x =
        decay l + b*(c*c)*(l*lossFactor l) := by
    have hsum : l + (𝟙 + -l) = 𝟙 := by rw [add_comm 𝟙, ← add_assoc, add_neg_cancel, zero_add]
    have hspin : spin l r x*r*x = four*(𝟙 + -(l+l))*l*(𝟙 + -l) := by
        unfold spin
        rw [mul_right_comm _ x r, mul_assoc _ r r, mul_assoc _ x x, hr, hx]
    have hl : (𝟙 + -decay l)*l + four*(𝟙 + -(l+l))*l*(𝟙 + -l) = l*lossFactor l := by
        let L := PE.var TreeN.zero
        let u := PE.one
        let f := (u+u)+(u+u)
        let d := (f+f)*L*(u+ -L)
        have hc : polyCheck ((u + -d)*L + f*(u + -(L+L))*L*(u + -L))
            (L*((f+u) + -((f*(f+u))*L) + (f*f)*L*L)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [l]) hc
    rw [first_loss, hr, hx, hsum, add_neg_cancel, mul_one, zero_add, hspin, hl]

def disc (a b r : K) : K :=
    twiceSum a b r * twiceSum a b r + -(four * fourProduct a b r 𝟙)

theorem disc_decomposition (a b r : K) :
    disc a b r =
    four*((a + -b)*(a + -b)) + four*(a*b*r)*(four + -(a+b)) + (a*b*r)*(a*b*r) := by
    let A := PE.var TreeN.zero
    let B := PE.var TreeN.one
    let R := PE.var TreeN.two
    let f := (PE.one+PE.one)+(PE.one+PE.one)
    let T := twiceSum A B R
    let P := fourProduct A B R PE.one
    have hc : polyCheck (T*T + -(f*P))
        (f*((A + -B)*(A + -B)) + f*(A*B*R)*(f + -(A+B)) + (A*B*R)*(A*B*R)) =
        true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,r]) hc

theorem calibrated_ceiling (l : K) :
    two + -decay l = two*((𝟙 + -(l+l))*(𝟙 + -(l+l))) := by
    let L := PE.var TreeN.zero
    let u := PE.one
    let f := (u+u)+(u+u)
    have hc : polyCheck ((u+u) + -((f+f)*L*(u+ -L)))
        ((u+u)*((u + -(L+L))*(u + -(L+L)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [l]) hc

theorem factor_characteristic (a s b t c u v x : K) (ha : a*a+s*s=a+a) (hb : b*b+t*t=b+b)
    (hs : twiceSum a b (c*c) = u+v) (hp : fourProduct a b (c*c) 𝟙 = u*v) :
    shifted a s b t c 𝟙 𝟘 x = (x*x+u*(x+𝟙))*(x*x+v*(x+𝟙)) := by
    rw [characteristic a s b t c x ha hb]
    unfold reduced
    rw [hs,hp]
    let U := PE.var TreeN.zero
    let V := PE.var TreeN.one
    let X := PE.var TreeN.two
    have hc : polyCheck (X*X*X*X+(U+V)*X*X*(X+PE.one)+U*V*(X+PE.one)*(X+PE.one))
        ((X*X+U*(X+PE.one))*(X*X+V*(X+PE.one))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u,v,x]) hc

theorem product_arity (a b r p : K) (hp : p*(𝟙 + -r)=𝟙) :
    p * fourProduct a b r 𝟙 = (a+a)*(b+b) := by
    unfold fourProduct
    rw [mul_comm p, mul_assoc, mul_comm _ p, hp, mul_one]

end Ring

section Ordered
variable {K : Type} [TOField K]

private theorem sq_nonneg (z : K) : 𝟘 ≤ z*z := by
    cases nonneg_total z with
    | inl h => exact zero_le_of_nonneg (nonneg_mul _ _ h h)
    | inr h =>
        rw [← neg_mul_neg]
        exact zero_le_of_nonneg (nonneg_mul _ _ h h)

private theorem add_positive {x y : K} (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y :=
    lt_trans hx (lt_add_of_pos_right hy)

private theorem sub_positive {x y : K} (h : x < y) : 𝟘 < y + -x := by
    have h' := add_lt_add_right (-x) h
    rwa [add_neg_cancel] at h'

private theorem two_positive : 𝟘 < (two : K) :=
    add_positive zero_lt_one zero_lt_one

private theorem four_positive : 𝟘 < (four : K) :=
    add_positive two_positive two_positive

theorem decay_bounds (l : K) (hl : 𝟘 < l) (hu : l < 𝟙) :
    𝟘 < decay l ∧ decay l ≤ two := by
    constructor
    · exact mul_pos (mul_pos (add_positive four_positive four_positive) hl) (sub_positive hu)
    · apply le_of_sub_nonneg
      rw [calibrated_ceiling]
      exact mul_nonneg (le_of_lt two_positive) (sq_nonneg _)

theorem separation (l m r : K) (hl : 𝟘 < l) (hu : l < 𝟙) (hm : 𝟘 < m) (hv : m < 𝟙)
    (hr : 𝟘 < r) (ht : r < 𝟙) :
    𝟘 < fourProduct (decay l) (decay m) r 𝟙 ∧ 𝟘 < disc (decay l) (decay m) r := by
    obtain ⟨hlp,hlu⟩ := decay_bounds l hl hu
    obtain ⟨hmp,hmu⟩ := decay_bounds m hm hv
    have h := mul_pos (mul_pos hlp hmp) hr
    constructor
    · exact mul_pos (mul_pos (add_positive hlp hlp) (add_positive hmp hmp)) (sub_positive ht)
    · rw [disc_decomposition]
      have h1 := mul_nonneg (le_of_lt (four_positive (K := K))) (sq_nonneg (decay l + -decay m))
      have h2 := mul_nonneg (le_of_lt (mul_pos four_positive h)) (sub_nonneg_of_le (add_le_add hlu hmu))
      exact lt_of_le_of_lt (le_trans h1 (le_add_of_nonneg_right h2))
        (lt_add_of_pos_right (mul_pos h h))

end Ordered
end LocalStar.Rootless.CollectiveSpectrum
