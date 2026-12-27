import Phase3_0271.D3EarlyLocal
import Phase3_0271.CosUnique

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperERegeneration CNNA.PaperECompletion

namespace CNNA.PaperEWaiting.AngleDefect

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def ordinate (x : Quad) : F := r84C_sqrtR (𝟙+ -(eval x*eval x))
def scalar (x y : Quad) : F := eval x*eval y+ordinate x*ordinate y
def defect (x y : Quad) : F := 𝟙 + -scalar x y

theorem square_bound (x : Quad) (hx : Inside x) : eval x*eval x ≤ 𝟙 := by
  cases decideNonneg x with
  | isTrue h =>
    have q := TreeR.mul_le_mul_of_nonneg_left h hx.2
    rw [mul_one] at q
    exact TreeR.le_trans q hx.2
  | isFalse h =>
    have hl := TreeR.le_of_not_lt (fun e => h (TreeR.le_of_lt e))
    have ha := TreeR.neg_le_neg hl
    rw [neg_zero] at ha
    have hb := TreeR.neg_le_neg hx.1
    rw [neg_neg] at hb
    have hc := TreeR.mul_le_mul_of_nonneg_left ha hb
    rw [mul_one,neg_mul_neg] at hc
    exact TreeR.le_trans hc hb

theorem ord_nonneg (x : Quad) : 𝟘 ≤ ordinate x := r84C_sqrtR_nonneg _

theorem ord_square (x : Quad) (h : Inside x) : ordinate x*ordinate x = 𝟙 + -(eval x*eval x) :=
  r84C_sqrtR_square _ (gap_nonneg (square_bound x h))

theorem norm (x : Quad) (h : Inside x) : eval x*eval x+ordinate x*ordinate x=𝟙 := by
  rw [ord_square x h,add_left_comm,add_neg_cancel,add_zero]

theorem chord (x y : Quad) (hx : Inside x) (hy : Inside y) :
    (eval x + -eval y)*(eval x + -eval y)+(ordinate x + -ordinate y)*(ordinate x + -ordinate y) = defect x y + defect x y := by
  let X := PE.var o
  let Y := PE.var (s o)
  let U := PE.var (s (s o))
  let V := PE.var (s (s (s o)))
  have e := polyCheck_sound (lookup [eval x,eval y,ordinate x,ordinate y]) (show polyCheck
    ((X+ -Y)*(X+ -Y)+(U+ -V)*(U+ -V))
    ((X*X+U*U)+(Y*Y+V*V)+ -(X*Y+U*V)+ -(X*Y+U*V))=true from by decide +kernel)
  change (eval x + -eval y)*(eval x + -eval y)+(ordinate x + -ordinate y)*(ordinate x + -ordinate y) =
    (eval x*eval x+ordinate x*ordinate x)+(eval y*eval y+ordinate y*ordinate y)+ -scalar x y+ -scalar x y at e
  rw [e,norm x hx,norm y hy,defect,add_add_add_comm,add_assoc]

theorem defect_nonneg (x y : Quad) (hx : Inside x) (hy : Inside y) : 𝟘 ≤ defect x y := by
  have h := TreeR.add_le_add (c109_mul_self_nonneg (eval x + -eval y)) (c109_mul_self_nonneg (ordinate x + -ordinate y))
  rw [zero_add,chord x y hx hy] at h
  have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h
  rwa [mul_zero,left_distrib,half_split] at t

theorem defect_pos (x y : Quad) (hx : Inside x) (hy : Inside y) (h : eval x < eval y) : 𝟘 < defect x y := by
  have d := gap_pos h
  have hp := TreeR.mul_pos d d
  have e : (eval x + -eval y) = -(eval y + -eval x) := by rw [neg_add,neg_neg,add_comm]
  have hq : 𝟘 < (eval x+ -eval y)*(eval x+ -eval y) := by rw [e,neg_mul_neg]; exact hp
  have ht := TreeR.add_le_add_left ((eval x+ -eval y)*(eval x+ -eval y)) (c109_mul_self_nonneg (ordinate x+ -ordinate y))
  rw [add_zero] at ht
  have r := TreeR.lt_of_lt_of_le hq ht
  rw [chord x y hx hy] at r
  have t := TreeR.mul_lt_mul_of_pos_left c109_half_pos r
  rwa [mul_zero,left_distrib,half_split] at t

theorem dot_nonnegative (x y : Quad) (h : (𝟘 ≤ eval x ∧ 𝟘 ≤ eval y) ∨ (eval x ≤ 𝟘 ∧ eval y ≤ 𝟘)) : 𝟘 ≤ scalar x y := by
  have h2 := r84C_mul_nonneg (ord_nonneg x) (ord_nonneg y)
  have h1 : 𝟘 ≤ eval x*eval y := by
    rcases h with a|a
    · exact r84C_mul_nonneg a.1 a.2
    · have z := r84C_mul_nonneg (nneg a.1) (nneg a.2)
      rwa [neg_mul_neg] at z
  have z := TreeR.add_le_add h1 h2
  rwa [zero_add] at z

theorem defect_le_one (x y : Quad) (h : 𝟘 ≤ scalar x y) : defect x y ≤ 𝟙 := by
  have z := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg h)
  rwa [neg_zero,add_zero] at z

private theorem ord_double (x : Quad) (h : Inside x) (z : F) (hz : 𝟘 ≤ z) (hs : z*z=eval x*eval x) :
    ordinate (T x) = (z+z)*ordinate x := by
  apply r83C_nonneg_square_root_unique _ _ (ord_nonneg _) (r84C_mul_nonneg (by
    have q := TreeR.add_le_add hz hz
    rwa [zero_add] at q) (ord_nonneg x))
  rw [ord_square _ (inside_T x h),eval_T]
  let X := PE.var o
  let U := PE.var (s o)
  let E := PE.one
  -- Replace the squared factors before the certificate.
  have eq : ((z+z)*ordinate x)*((z+z)*ordinate x)= (z*z+z*z+(z*z+z*z))*(ordinate x*ordinate x) := by
    exact polyCheck_sound (lookup [z,ordinate x]) (show polyCheck
      (((X+X)*U)*((X+X)*U)) ((X*X+X*X+(X*X+X*X))*(U*U))=true from by decide +kernel)
  rw [eq,hs,ord_square x h]
  exact polyCheck_sound (lookup [eval x*eval x]) (show polyCheck
    (E + -((X+X+ -E)*(X+X+ -E))) ((X+X+(X+X))*(E+ -X))=true from by decide +kernel)

theorem ord_double_pos (x : Quad) (h : Inside x) (hp : 𝟘 ≤ eval x) :
    ordinate (T x) = (eval x+eval x)*ordinate x := ord_double x h (eval x) hp rfl

theorem ord_double_neg (x : Quad) (h : Inside x) (hp : eval x ≤ 𝟘) :
    ordinate (T x) = ((-eval x)+(-eval x))*ordinate x :=
  ord_double x h (-eval x) (nneg hp) (neg_mul_neg _ _)

private theorem dot_poly (a b c d : F) (ha : a*a+c*c=𝟙) (hb : b*b+d*d=𝟙) :
    (a*a+a*a+ -𝟙)*(b*b+b*b+ -𝟙)+((a+a)*c)*((b+b)*d) =
    (a*b+c*d)*(a*b+c*d)+(a*b+c*d)*(a*b+c*d)+ -𝟙 := by
  let A := PE.var o
  let B := PE.var (s o)
  let C := PE.var (s (s o))
  let D := PE.var (s (s (s o)))
  let U := PE.one
  let R := (A*A+ -U)*(B*B+ -U)+ -(C*C*(D*D))
  have e := polyCheck_sound (lookup [a,b,c,d]) (show polyCheck
    ((A*A+A*A+ -U)*(B*B+B*B+ -U)+((A+A)*C)*((B+B)*D))
    ((A*B+C*D)*(A*B+C*D)+(A*B+C*D)*(A*B+C*D)+ -U+(R+R))=true from by decide +kernel)
  have hc : a*a+ -𝟙 = -(c*c) := by rw [← ha,neg_add,← add_assoc,add_neg_cancel,zero_add]
  have hd : b*b+ -𝟙 = -(d*d) := by rw [← hb,neg_add,← add_assoc,add_neg_cancel,zero_add]
  have er : (a*a+ -𝟙)*(b*b+ -𝟙)+ -(c*c*(d*d))=𝟘 := by rw [hc,hd,neg_mul_neg,add_neg_cancel]
  change _ = (a*b+c*d)*(a*b+c*d)+(a*b+c*d)*(a*b+c*d)+ -𝟙+
    (((a*a+ -𝟙)*(b*b+ -𝟙)+ -(c*c*(d*d)))+((a*a+ -𝟙)*(b*b+ -𝟙)+ -(c*c*(d*d)))) at e
  rw [er,zero_add,add_zero] at e
  exact e

theorem double_dot (x y : Quad) (hx : Inside x) (hy : Inside y)
    (h : (𝟘 ≤ eval x ∧ 𝟘 ≤ eval y) ∨ (eval x ≤ 𝟘 ∧ eval y ≤ 𝟘)) :
    scalar (T x) (T y) = scalar x y*scalar x y+scalar x y*scalar x y+ -𝟙 := by
  unfold scalar
  rw [eval_T,eval_T]
  rcases h with h|h
  · rw [ord_double_pos x hx h.1,ord_double_pos y hy h.2]
    exact dot_poly _ _ _ _ (norm x hx) (norm y hy)
  · rw [ord_double_neg x hx h.1,ord_double_neg y hy h.2,← neg_add,← neg_add,neg_mul (eval x+eval x),neg_mul (eval y+eval y),neg_mul_neg]
    exact dot_poly _ _ _ _ (norm x hx) (norm y hy)

theorem defect_grow (x y : Quad) (hx : Inside x) (hy : Inside y)
    (h : (𝟘 ≤ eval x ∧ 𝟘 ≤ eval y) ∨ (eval x ≤ 𝟘 ∧ eval y ≤ 𝟘)) :
    defect x y+defect x y ≤ defect (T x) (T y) := by
  have ha := dot_nonnegative x y h
  have hb := defect_nonneg x y hx hy
  have he : defect (T x) (T y)= (defect x y+defect x y)*(𝟙+scalar x y) := by
    rw [defect,double_dot x y hx hy h]
    let A := PE.var o
    let U := PE.one
    unfold defect
    exact polyCheck_sound (lookup [scalar x y]) (show polyCheck
      (U+ -(A*A+A*A+ -U)) (((U+ -A)+(U+ -A))*(U+A))=true from by decide +kernel)
  rw [he]
  have hh := TreeR.add_le_add_left 𝟙 ha
  rw [add_zero] at hh
  have hnon := TreeR.add_le_add hb hb
  rw [zero_add] at hnon
  have t := TreeR.mul_le_mul_of_nonneg_left hnon hh
  rwa [mul_one] at t

end CNNA.PaperEWaiting.AngleDefect
