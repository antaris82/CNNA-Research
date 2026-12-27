import Phase3_0271.D3AnglePair
import Phase3_0271.D3EarlyBox

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.AngleDefect CNNA.PaperEWaiting.AnglePair CNNA.PaperEWaiting.EarlyBox
open CNNA.PaperEWaiting.LampCutoff CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.AngleHolder

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "four" => (((𝟙:F)+𝟙)+(𝟙+𝟙))
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem norm_diff (a b c d : F) (h1 : a*a+c*c=𝟙) (h2 : b*b+d*d=𝟙) :
    (a+ -b)*(a+b)= -((c+ -d)*(c+d)) := by
  let A:=PE.var o
  let B:=PE.var (s o)
  let C:=PE.var (s (s o))
  let D:=PE.var (s (s (s o)))
  have h:=polyCheck_sound (lookup [a,b,c,d]) (show polyCheck
    ((A+ -B)*(A+B)+(C+ -D)*(C+D)) ((A*A+C*C)+ -(B*B+D*D))=true from by decide +kernel)
  change (a+ -b)*(a+b)+(c+ -d)*(c+d)=(a*a+c*c)+ -(b*b+d*d) at h
  rw [h1,h2,add_neg_cancel] at h
  exact eq_of_add_neg_eq_zero (by rw [neg_neg]; exact h)

private theorem square_gap_bound (a b r : F) (ha : 𝟘≤a) (hb : 𝟘≤b) (hr : 𝟘≤r)
    (h : Tiny ((a+ -b)*(a+b)) r) : (a+ -b)*(a+ -b)≤r := by
  apply TreeR.le_of_not_lt
  intro ht
  have hp : RApart ((a+ -b)*(a+ -b)) 𝟘 := Or.inr (TreeR.lt_of_le_of_lt hr ht)
  rcases apart_of_apart_mul_left hp with hn|hn
  · have hv := TreeR.add_lt_add_right (-(a+ -b)) hn
    rw [add_neg_cancel,zero_add] at hv
    have q : -(a+ -b)≤a+b := by
      rw [neg_add,neg_neg,add_comm]
      have h1 := TreeR.le_trans (TreeR.neg_le_neg ha) (by rw [neg_zero]; exact ha)
      have z := TreeR.add_le_add_right b h1
      rwa [add_comm (-a) b] at z
    have z := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hv) q
    rw [neg_mul_neg] at z
    have e := h.negate.2
    rw [← neg_mul] at e
    exact TreeR.not_lt_of_le (TreeR.le_trans z e) ht
  · have q : a+ -b≤a+b := by
      have h1 := TreeR.le_trans (TreeR.neg_le_neg hb) (by rw [neg_zero]; exact hb)
      exact TreeR.add_le_add_left a h1
    have z := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hn) q
    exact TreeR.not_lt_of_le (TreeR.le_trans z h.2) ht

theorem holder_square (x y : Quad) (hx : Inside x) (hy : Inside y) (ε : F)
    (h : Tiny (eval x+ -eval y) ε) : angleDiff x y*angleDiff x y≤(four*four)*ε := by
  have hX : Tiny (eval x) 𝟙:=hx
  have hY : Tiny (eval y) 𝟙:=hy
  have sq := tiny_product h (hX.minus hY)
  have prod := tiny_product h (hX.plus hY)
  rw [norm_diff _ _ _ _ (norm x hx) (norm y hy)] at prod
  have g:=prod.negate
  rw [neg_neg] at g
  have hG := square_gap_bound (ordinate x) (ordinate y) (ε*(𝟙+𝟙)) (ord_nonneg x) (ord_nonneg y)
    (pos_of_tiny g) g
  have hS := TreeR.add_le_add sq.2 hG
  rw [chord x y hx hy] at hS
  have hd := angle_chord_bound x y hx hy
  have hC := TreeR.mul_le_mul_of_nonneg_left (by
    have h0:=TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))
    have h1:=TreeR.add_le_add h0 h0
    rw [zero_add] at h1
    have h2:=TreeR.add_le_add h1 h1
    rwa [zero_add] at h2) hS
  have eq : four*(ε*(𝟙+𝟙)+ε*(𝟙+𝟙))=(four*four)*ε := by
    let U:=PE.one
    let X:=PE.var o
    let A:=(U+U)+(U+U)
    exact polyCheck_sound (lookup [ε]) (show polyCheck (A*(X*(U+U)+X*(U+U))) ((A*A)*X)=true from by decide +kernel)
  rw [eq] at hC
  exact TreeR.le_trans hd hC

private theorem four_mul (x : F) : four*x=(x+x)+(x+x) := by
  rw [right_distrib,right_distrib (𝟙:F),one_mul]

private theorem eps_twice (n : TreeN) : four*ofQ (eps (s (s n)))=ofQ (eps n) := by
  rw [four_mul,← ofQ_add,eps_succ_add,← ofQ_add,eps_succ_add]

def angleMod (k : TreeN) : TreeN := s (s (s (s (k+k))))

theorem angle_modulus (x y : Quad) (hx : Inside x) (hy : Inside y) (k : TreeN)
    (h : Tiny (eval x+ -eval y) (ofQ (eps (angleMod k)))) : RClose (A x) (A y) (eps k) := by
  have hs:=holder_square x y hx hy _ h
  have e : (four*four)*ofQ (eps (angleMod k))=ofQ (eps k)*ofQ (eps k) := by
    unfold angleMod
    rw [mul_assoc,eps_twice (s (s (k+k))),eps_twice (k+k),eps_add,ofQ_mul]
  rw [e] at hs
  have hpos : (𝟘:F)≤ofQ (eps k : Q) := by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg k)
  have h1 := r67C_le_of_sq_le (angleDiff x y) (ofQ (eps k)) hpos hs
  have h2 := r67C_le_of_sq_le (-(angleDiff x y)) (ofQ (eps k)) hpos (by rw [neg_mul_neg]; exact hs)
  have h2' : -ofQ (eps k)≤angleDiff x y := by
    have z:=TreeR.neg_le_neg h2
    rwa [neg_neg] at z
  exact from_small ⟨h2',h1⟩

end CNNA.PaperEWaiting.AngleHolder
