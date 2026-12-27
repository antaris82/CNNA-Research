import Phase3_0270.SingleArm
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.PaperFNativeBinary CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.BaselineScale

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "O" => ffFoilAdjacentCoord o
local notation "M" => r173RotationMul
local notation "H" => c109Half
local notation "D" => r173RotationNorm
open SingleArm

def shifted (r : Triple) (b : F) : Triple := (r.1+b,r.2.1+b,r.2.2+b)
def bend (r : Triple) : F := r.2.1+r.2.1 + -r.1 + -r.2.2
def slope (r : Triple) : F := r.2.2 + -r.1

private theorem bend_poly (c d h x y b : F) (hu : c*c+d*d=𝟙) :
    let l := c*x+d*y
    let r := c*x+ -(d*y)
    let a := h*(x*x)+b
    a+a + -(h*(l*l)+b) + -(h*(r*r)+b) =
      (h+h)*(d*d)*(x*x + -(y*y)) := by
  let c' := PE.var o
  let d' := PE.var u
  let h' := PE.var TreeN.two
  let x' := PE.var (s TreeN.two)
  let y' := PE.var (s (s TreeN.two))
  let b' := PE.var (s (s (s TreeN.two)))
  let l := c'*x'+d'*y'
  let r := c'*x'+ -(d'*y')
  let a := h'*(x'*x')*(c'*c'+d'*d')+b'
  have he := fast_sound (lookup [c,d,h,x,y,b]) (show fastCheck
    (a+a + -(h'*(l*l)+b') + -(h'*(r*r)+b'))
    ((h'+h')*(d'*d')*(x'*x' + -(y'*y'))) = true from by decide +kernel)
  change _ at he
  dsimp only at he ⊢
  change (h*(x*x)*(c*c+d*d)+b)+(h*(x*x)*(c*c+d*d)+b) +
    -(h*((c*x+d*y)*(c*x+d*y))+b) + -(h*((c*x+ -(d*y))*(c*x+ -(d*y)))+b) = _ at he
  rw [hu,mul_one] at he
  exact he

private theorem slope_poly (c d h x y b : F) :
    let l := c*x+d*y
    let r := c*x+ -(d*y)
    (h*(r*r)+b) + -(h*(l*l)+b) = -((h+h)+(h+h))*c*d*x*y := by
  let c' := PE.var o
  let d' := PE.var u
  let h' := PE.var TreeN.two
  let x' := PE.var (s TreeN.two)
  let y' := PE.var (s (s TreeN.two))
  let b' := PE.var (s (s (s TreeN.two)))
  let l := c'*x'+d'*y'
  let r := c'*x'+ -(d'*y')
  exact fast_sound (lookup [c,d,h,x,y,b]) (show fastCheck
    ((h'*(r*r)+b') + -(h'*(l*l)+b'))
    (-((h'+h')+(h'+h'))*c'*d'*x'*y') = true from by decide +kernel)

private theorem radial (c d x y : F) :
    let a := (d*d)*(x*x+ -(y*y))
    let b := -(𝟙+𝟙)*c*d*x*y
    c*c*(a*a)+d*d*(b*b) =
      c*c*(d*d)*(d*d)*((x*x+y*y)*(x*x+y*y)) := by
  let c' := PE.var o
  let d' := PE.var u
  let x' := PE.var TreeN.two
  let y' := PE.var (s TreeN.two)
  let a := (d'*d')*(x'*x'+ -(y'*y'))
  let b := -(PE.one+PE.one)*c'*d'*x'*y'
  exact fast_sound (lookup [c,d,x,y]) (show fastCheck
    (c'*c'*(a*a)+d'*d'*(b*b))
    (c'*c'*(d'*d')*(d'*d')*((x'*x'+y'*y')*(x'*x'+y'*y'))) = true from by decide +kernel)

private theorem ellipse (c d x y b : F) (hu : c*c+d*d=𝟙) :
    let r : Triple := (H*((c*x+d*y)*(c*x+d*y))+b,
      H*(x*x)+b,H*((c*x+ -(d*y))*(c*x+ -(d*y)))+b)
    c*c*(bend r*bend r)+d*d*(slope r*slope r) =
      c*c*(d*d)*(d*d)*((x*x+y*y)*(x*x+y*y)) := by
  dsimp only [bend,slope]
  rw [bend_poly c d H x y b hu, slope_poly c d H x y b,
    c109_half_double,one_mul]
  exact radial c d x y

private theorem previous (q : C) (k : TreeN) :
    turn q k = M (r173RotationInv O) (turn q (s k)) := by
  rw [turn_succ,← r173Rotation_mul_assoc,r173Rotation_mul_comm (r173RotationInv O),
    r173Rotation_mul_inv O (c109_coord_unit o apparatus.out),
    r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one]

private theorem row_ellipse (v q : C) (i : Bool) (b : F)
    (hu : v.1*v.1+v.2*v.2=𝟙) :
    let r : Triple := (deposit i (M (r173RotationInv v) q)+b,
      deposit i q+b,deposit i (M v q)+b)
    v.1*v.1*(bend r*bend r)+v.2*v.2*(slope r*slope r) =
      v.1*v.1*(v.2*v.2)*(v.2*v.2)*(D q*D q) := by
  rcases q with ⟨x,y⟩
  cases i
  · have h : (deposit false (M (r173RotationInv v) (x,y))+b,
          deposit false (x,y)+b,deposit false (M v (x,y))+b) =
        (H*((v.1*x+v.2*y)*(v.1*x+v.2*y))+b,H*(x*x)+b,
          H*((v.1*x+ -(v.2*y))*(v.1*x+ -(v.2*y)))+b) := by
      change (H*((v.1*x+ -(-v.2*y))*(v.1*x+ -(-v.2*y)))+b,_,_) = _
      rw [neg_mul,neg_neg]
      rfl
    dsimp only
    rw [h]
    exact ellipse v.1 v.2 x y b hu
  · have hv : v.1*v.1+(-v.2)*(-v.2)=𝟙 := by rw [neg_mul_neg,hu]
    have he := ellipse v.1 (-v.2) y x b hv
    dsimp only at he
    rw [neg_mul_neg] at he
    simp only [neg_mul,neg_neg] at he
    have h : (deposit true (M (r173RotationInv v) (x,y))+b,
          deposit true (x,y)+b,deposit true (M v (x,y))+b) =
        (H*((v.1*y+ -(v.2*x))*(v.1*y+ -(v.2*x)))+b,H*(y*y)+b,
          H*((v.1*y+ v.2*x)*(v.1*y+ v.2*x))+b) := by
      change (H*((-v.2*x+v.1*y)*(-v.2*x+v.1*y))+b,
        H*(y*y)+b,H*((v.2*x+v.1*y)*(v.2*x+v.1*y))+b) = _
      rw [neg_mul,add_comm (-(v.2*x)),add_comm (v.2*x)]
    dsimp only
    rw [h]
    change _ = v.1*v.1*(v.2*v.2)*(v.2*v.2)*((x*x+y*y)*(x*x+y*y))
    rw [add_comm (x*x) (y*y)]
    exact he

theorem offset_free_square (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN)
    (k : TreeN) (b : F) :
    let r := shifted (window p q i hold k) b
    O.1*O.1*(bend r*bend r)+O.2*O.2*(slope r*slope r) =
      O.1*O.1*(O.2*O.2)*(O.2*O.2)*(D q*D q) := by
  dsimp only [shifted,window]
  rw [row_eq,row_eq,row_eq]
  unfold weightAt
  rw [previous q k,turn_succ q (s k),← turn_norm q (s k)]
  exact row_ellipse O (turn q (s k)) i b (c109_coord_unit o apparatus.out)

private theorem coefficient_ne : O.1*O.1*(O.2*O.2)*(O.2*O.2) ≠ 𝟘 := by
  have hc : O.1 ≠ 𝟘 := by
    intro he
    apply RateRecovery.coupling_ne
    rw [he,zero_mul,zero_add]
  have hd : O.2 ≠ 𝟘 := by
    intro he
    apply RateRecovery.coupling_ne
    rw [he,mul_zero,zero_add]
  have hcc := TreeR.mul_ne_zero' hc hc
  have hdd := TreeR.mul_ne_zero' hd hd
  exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hcc hdd) hdd

private theorem norm_nonnegative (q : C) : 𝟘 ≤ D q := by
  have h := TreeR.add_le_add (c109_mul_self_nonneg q.1) (c109_mul_self_nonneg q.2)
  rwa [zero_add] at h

theorem capacity_identified {p p' : N} {q q' : C} {i i' : Bool}
    {hold hold' : TreeN → TreeN} {k k' : TreeN} {b b' : F}
    (he : shifted (window p q i hold k) b = shifted (window p' q' i' hold' k') b') :
    capacity q = capacity q' := by
  have h := offset_free_square p q i hold k b
  have h' := offset_free_square p' q' i' hold' k' b'
  dsimp only at h h'
  rw [he] at h
  have hn := TreeR.mul_left_cancel_of_ne coefficient_ne (h.symm.trans h')
  have hd := r83C_nonneg_square_root_unique _ _ (norm_nonnegative q) (norm_nonnegative q') hn
  unfold capacity
  rw [hd]

def linear (r : Triple) : F := eight r.1 + -(r.2.1+r.2.1) + eight r.2.2

private theorem shift_linear_poly (a c d b : F) :
    linear (shifted (a,c,d) b) =
      linear (a,c,d) + (eight b + (SingleArm.four b+(b+b))) := by
  let a' := PE.var o
  let c' := PE.var u
  let d' := PE.var TreeN.two
  let b' := PE.var (s TreeN.two)
  let f (x : PE) := (x+x)+(x+x)
  let e (x : PE) := f x+f x
  exact fast_sound (lookup [a,c,d,b]) (show fastCheck
    (e (a'+b') + -((c'+b')+(c'+b')) + e (d'+b'))
    (e a' + -(c'+c') + e d' + (e b'+(f b'+(b'+b')))) = true from by decide +kernel)

private theorem double_seven (b : F) :
    ofQ r162SevenQ*(b+b) = eight b + (SingleArm.four b+(b+b)) := by
  rw [r162SevenQ_eq_natCast]
  change ofQ (𝟙+(𝟙+(𝟙+(𝟙+(𝟙+(𝟙+(𝟙+(𝟘:QStar))))))))*(b+b) = _
  simp only [ofQ_add,ofQ_one,add_zero,right_distrib,one_mul,SingleArm.eight,
    SingleArm.four,add_assoc]

theorem shifted_linear (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN)
    (k : TreeN) (b : F) :
    linear (shifted (window p q i hold k) b) = ofQ r162SevenQ*capacity q + ofQ r162SevenQ*(b+b) := by
  unfold window
  rw [shift_linear_poly,← double_seven]
  unfold linear
  rw [row_eq,row_eq,row_eq,← SingleArm.scale i q k]

theorem baseline_identified {p p' : N} {q q' : C} {i i' : Bool}
    {hold hold' : TreeN → TreeN} {k k' : TreeN} {b b' : F}
    (he : shifted (window p q i hold k) b = shifted (window p' q' i' hold' k') b') :
    b = b' := by
  have hc := capacity_identified he
  have hl := congrArg linear he
  rw [shifted_linear,shifted_linear,hc] at hl
  have h₂ := add_left_cancel hl
  have hz : (ofQ r162SevenQ : F) ≠ 𝟘 := by
    have h := ofQ_lt_ofQ r162SevenQ_pos
    rw [ofQ_zero] at h
    intro he
    rw [he] at h
    exact TreeR.lt_irrefl _ h
  have h₃ := TreeR.mul_left_cancel_of_ne hz h₂
  exact (half_cancel b).symm.trans ((congrArg (fun x : F => H*x) h₃).trans (half_cancel b'))

private theorem shift_cancel (r t : Triple) (b : F)
    (he : shifted r b = shifted t b) : r = t := by
  apply Prod.ext
  · exact add_right_cancel (congrArg Prod.fst he)
  · apply Prod.ext
    · exact add_right_cancel (congrArg (fun r : Triple => r.2.1) he)
    · exact add_right_cancel (congrArg (fun r : Triple => r.2.2) he)

theorem unshifted_identified {p p' : N} {q q' : C} {i i' : Bool}
    {hold hold' : TreeN → TreeN} {k k' : TreeN} {b b' : F}
    (he : shifted (window p q i hold k) b = shifted (window p' q' i' hold' k') b') :
    window p q i hold k = window p' q' i' hold' k' := by
  have hb := baseline_identified he
  rw [hb] at he
  exact shift_cancel _ _ b' he

private theorem following_window_congr (r t : Triple) (h : r = t) :
    following (r.1,r.2.1) = following (t.1,t.2.1) := congrArg (fun z : Triple => following (z.1,z.2.1)) h

theorem potential_identified {p p' : N} {q q' : C} {i i' : Bool}
    {hold hold' : TreeN → TreeN} {k k' : TreeN} {b b' : F}
    (he : shifted (window p q i hold k) b = shifted (window p' q' i' hold' k') b') :
    valueAt i q k = valueAt i' q' k' ∧ valueAt i q (s k) = valueAt i' q' (s k') := by
  have h := unshifted_identified he
  refine ⟨?_,?_⟩
  · rw [← first_eq p q i hold k,← first_eq p' q' i' hold' k',h]
  · rw [← following_eq p q i hold k,← following_eq p' q' i' hold' k']
    exact following_window_congr (window p q i hold k) (window p' q' i' hold' k') h

end CNNA.PaperEPrototype.BaselineScale
