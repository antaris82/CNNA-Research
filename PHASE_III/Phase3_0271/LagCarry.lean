import Phase3_0271.LagPulses

/-!
An integer carry convention for the actual rational phase orbit. The
positive product is tested in QStar. The doubling identity uses the
phase addition law, without an angular parametrisation.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperELagCoding LocalStar.Rootless.PortBridge

namespace CNNA.PaperECarry

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "b" => ordinate
local notation "w" => r162SevenQ
local notation "two" => ((𝟙 : QStar)+𝟙)
def abscissa (n : TreeN) := (phaseOrbit n).1
local notation "a" => abscissa

def carry (i j : TreeN) : Bool :=
  @decide (𝟘 < b i * b j * b (i+j)) (TOField.decLT _ _)

theorem carry_add (i j : TreeN) : carry i j = true ↔ 𝟘 < b i * b j * b (i+j) := by
  letI := TOField.decLT (𝟘 : QStar) (b i * b j * b (i+j))
  exact decide_eq_true_iff

private theorem product_step (c d x y r t g : QStar) :
    c*(x*r + -(g*y*t)) + -(d*g*(y*r+x*t)) =
      (c*x + -(d*g*y))*r + -(g*(d*x+c*y)*t) ∧
    d*(x*r + -(g*y*t)) + c*(y*r+x*t) =
      (d*x+c*y)*r + (c*x + -(d*g*y))*t := by
  let C := PE.var o
  let D := PE.var (s o)
  let X := PE.var (s (s o))
  let Y := PE.var (s (s (s o)))
  let R := PE.var (s (s (s (s o))))
  let T := PE.var (s (s (s (s (s o)))))
  let G := PE.var (s (s (s (s (s (s o))))))
  exact ⟨polyCheck_sound (lookup [c,d,x,y,r,t,g]) (show polyCheck
    (C*(X*R + -(G*Y*T)) + -(D*G*(Y*R+X*T)))
    ((C*X + -(D*G*Y))*R + -(G*(D*X+C*Y)*T)) = true from by decide +kernel),
    polyCheck_sound (lookup [c,d,x,y,r,t,g]) (show polyCheck
    (D*(X*R + -(G*Y*T)) + C*(Y*R+X*T))
    ((D*X+C*Y)*R + (C*X + -(D*G*Y))*T) = true from by decide +kernel)⟩

theorem phase_add (i j : TreeN) :
    a (i+j) = a i*a j + -(w*b i*b j) ∧ b (i+j) = b i*a j+a i*b j := by
  induction i with
  | nil =>
    change a j = 𝟙*a j + -(w*𝟘*b j) ∧ b j = 𝟘*a j+𝟙*b j
    rw [one_mul,mul_zero,zero_mul,neg_zero,add_zero,zero_mul,one_mul,zero_add]
    exact ⟨rfl,rfl⟩
  | cons h i ih =>
    cases h
    change phaseC*a (i+j) + -(quarterQ*w*b (i+j)) =
      (phaseC*a i + -(quarterQ*w*b i))*a j + -(w*(quarterQ*a i+phaseC*b i)*b j) ∧
      quarterQ*a (i+j) + phaseC*b (i+j) =
      (quarterQ*a i+phaseC*b i)*a j + (phaseC*a i + -(quarterQ*w*b i))*b j
    rw [ih.1,ih.2]
    exact product_step _ _ _ _ _ _ _

private theorem signs {x : QStar} (hx : x ≠ 𝟘) : 𝟘 < x ∨ x < 𝟘 := by
  rcases TOField.lt_or_le 𝟘 x with h|h
  · exact Or.inl h
  · exact Or.inr (TOField.lt_of_le_of_ne h hx)

private theorem opp {x : QStar} (h : x < 𝟘) : 𝟘 < -x := by
  have hh := TOField.neg_lt_neg h
  rwa [neg_zero] at hh

private theorem flip {x : QStar} (h : 𝟘 < x) : -x < 𝟘 := by
  have hh := TOField.neg_lt_neg h
  rwa [neg_zero] at hh

private theorem pos_add {x y : QStar} (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y :=
  TOField.lt_trans hx (TOField.lt_add_of_pos_right hy)

private theorem neg_add' {x y : QStar} (hx : x < 𝟘) (hy : y < 𝟘) : x+y < 𝟘 := by
  have h := flip (pos_add (opp hx) (opp hy))
  rwa [← neg_add,neg_neg] at h

private theorem pn {x y : QStar} (hx : 𝟘 < x) (hy : y < 𝟘) : x*y < 𝟘 := by
  have h := flip (TOField.mul_pos hx (opp hy))
  rwa [mul_neg,neg_neg] at h

private theorem nn {x y : QStar} (hx : x < 𝟘) (hy : y < 𝟘) : 𝟘 < x*y := by
  have h := TOField.mul_pos (opp hx) (opp hy)
  rwa [neg_mul,mul_neg,neg_neg] at h

private theorem scale {x : QStar} (hx : 𝟘 < x) (y : QStar) : 𝟘 < x*y ↔ 𝟘 < y := by
  constructor
  · intro h
    rcases TOField.lt_or_le 𝟘 y with hy|hy
    · exact hy
    · have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hx) hy
      rw [mul_zero] at hh
      exact False.elim (TOField.not_lt_of_le hh h)
  · exact TOField.mul_pos hx

private theorem squared {x : QStar} (hx : x ≠ 𝟘) : 𝟘 < x*x := by
  rcases signs hx with h|h
  · exact TOField.mul_pos h h
  · exact nn h h

theorem ord_nonzero (i : TreeN) (hi : i ≠ o) : b i ≠ 𝟘 := by
  cases i with
  | nil => exact False.elim (hi rfl)
  | cons d n =>
    cases d
    exact second_ne apparatus.out n

theorem carry_double (i : TreeN) : carry i i = true ↔ 𝟘 < b (i+i) := by
  rw [carry_add]
  cases i with
  | nil =>
    change (𝟘 : QStar) < 𝟘*𝟘*𝟘 ↔ 𝟘 < 𝟘
    rw [zero_mul,zero_mul]
  | cons d i =>
    cases d
    exact scale (squared (second_ne apparatus.out i)) _

theorem doubled (i : TreeN) : b (i+i) = two*(a i*b i) := by
  rw [(phase_add i i).2,mul_comm (b i),right_distrib,one_mul]

private theorem two_pos : (𝟘 : QStar) < two := pos_add TOField.zero_lt_one TOField.zero_lt_one

theorem doubled_iff (i : TreeN) : carry i i = true ↔ 𝟘 < a i*b i := by
  rw [carry_double,doubled,scale two_pos]

private theorem nz_pair (i j : TreeN) (hi : i ≠ o) : i+j ≠ o :=
  fun h => hi (TreeN.eq_zero_of_add_eq_zero_left h)

private theorem uncut (i : TreeN) (hi : i ≠ o) : a i*b i ≠ 𝟘 := by
  intro h
  have he := doubled i
  rw [h,mul_zero] at he
  exact ord_nonzero _ (nz_pair i i hi) he

private theorem reordered (i j : TreeN) : (i+i)+(j+j) = (i+j)+(i+j) := by
  rw [TreeN.add_assoc,← TreeN.add_assoc i j j,TreeN.add_comm i j,TreeN.add_assoc j,
    ← TreeN.add_assoc i j,TreeN.add_comm j i]

private theorem scalar_cancel (x y z : QStar) :
    𝟘 < two*x*(two*y)*(two*z) ↔ 𝟘 < x*y*z := by
  rw [mul_assoc two x,mul_assoc two,scale two_pos,mul_left_comm x two,mul_assoc two,
    scale two_pos,mul_left_comm _ two,scale two_pos]

theorem doubled_pair (i j : TreeN) : carry (i+i) (j+j) = true ↔
    𝟘 < (a i*b i)*(a j*b j)*(a (i+j)*b (i+j)) := by
  rw [carry_add,reordered,doubled,doubled,doubled,scalar_cancel]


private theorem cross (i j : TreeN) :
    b i*b j*b (i+j) = (b i*b i)*(a j*b j)+(b j*b j)*(a i*b i) ∧
    b i*b j*a (i+j) = (a i*b i)*(a j*b j) + -(w*((b i*b i)*(b j*b j))) := by
  rw [(phase_add i j).1,(phase_add i j).2]
  have swap (x y r t : QStar) : x*y*(r*t)=x*r*(y*t) := by
    rw [mul_assoc,mul_left_comm y r,← mul_assoc]
  constructor
  · rw [left_distrib,swap (b i) (b j) (b i) (a j),mul_comm (b j) (a j),
      mul_comm (b i) (b j),mul_comm (a i) (b j),swap (b j) (b i) (b j) (a i),
      mul_comm (b i) (a i)]
  · rw [left_distrib,swap (b i) (b j) (a i) (a j),mul_comm (b i) (a i),mul_comm (b j) (a j),
      mul_neg,mul_assoc w,mul_left_comm (b i*b j) w,swap (b i) (b j) (b i) (b j)]

private theorem agrees {x y : Bool} (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y
  · rfl
  · exact False.elim (Bool.false_ne_true (h.mpr rfl))
  · exact False.elim (Bool.false_ne_true (h.mp rfl))
  · rfl

private theorem below {p : Bool} {x : QStar} (h : p = true ↔ 𝟘 < x) (hx : x < 𝟘) :
    p = false := Bool.eq_false_iff.mpr (fun he => TOField.not_lt_of_le (TOField.le_of_lt hx) (h.mp he))

private theorem same_sign (i j : TreeN) (hp : 𝟘 < (a i*b i)*(a j*b j)) :
    carry (i+i) (j+j) = carry (i+j) (i+j) := by
  apply agrees
  rw [doubled_pair,doubled_iff,scale hp]

private theorem mixed_sign (i j : TreeN) (hi : i ≠ o) (hj : j ≠ o)
    (hp : (a i*b i)*(a j*b j) < 𝟘) :
    carry (i+i) (j+j) = carry i j ∧ carry i j = !carry (i+j) (i+j) := by
  have hr : b i*b j*a (i+j) < 𝟘 := by
    rw [(cross i j).2]
    exact neg_add' hp (flip (TOField.mul_pos r162SevenQ_pos (TOField.mul_pos
      (squared (ord_nonzero i hi)) (squared (ord_nonzero j hj)))))
  have hk : (b i*b j*a (i+j)) * (b i*b j*b (i+j)) =
      (b i*b j)*(b i*b j)*(a (i+j)*b (i+j)) := by
    rw [mul_assoc (b i*b j),mul_left_comm (a (i+j)),mul_assoc (b i*b j) (b i*b j)]
  have hs : 𝟘 < (b i*b j)*(b i*b j) := by
    rw [mul_assoc (b i),mul_left_comm (b j),← mul_assoc (b i) (b i)]
    exact TOField.mul_pos (squared (ord_nonzero i hi)) (squared (ord_nonzero j hj))
  rcases signs (uncut (i+j) (nz_pair _ _ hi)) with hz|hz
  · have hh : 𝟘 < (b i*b j*a (i+j)) * (b i*b j*b (i+j)) := by
      rw [hk]
      exact TOField.mul_pos hs hz
    have hc : carry i j = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [mul_comm] at hh
      exact TOField.not_lt_of_le (TOField.le_of_lt (pn ((carry_add _ _).mp h) hr)) hh
    have hm : (a i*b i)*(a j*b j)*(a (i+j)*b (i+j)) < 𝟘 := by
      rw [mul_comm]
      exact pn hz hp
    rw [below (doubled_pair i j) hm,hc,(doubled_iff _).mpr hz]
    exact ⟨rfl,rfl⟩
  · have hh : (b i*b j*a (i+j)) * (b i*b j*b (i+j)) < 𝟘 := by
      rw [hk]
      exact pn hs hz
    have hc : carry i j = true := by
      apply (carry_add _ _).mpr
      have hh' := opp hh
      rw [← neg_mul] at hh'
      exact (scale (opp hr) _).mp hh'
    rw [(doubled_pair i j).mpr (nn hp hz),hc,below (doubled_iff _) hz]
    exact ⟨rfl,rfl⟩

theorem carry_zero (i : TreeN) : carry o i = false ∧ carry i o = false := by
  constructor <;> apply Bool.eq_false_iff.mpr <;> rw [Ne,carry_add,show b o = 𝟘 from rfl]
  · rw [zero_mul,zero_mul]
    exact TOField.lt_irrefl _
  · rw [mul_zero,zero_mul]
    exact TOField.lt_irrefl _

private theorem bit_pair (b' : Bool) : bit b' + bit (!b') = 𝟙 := by
  cases b'
  · exact zero_add _
  · exact add_zero _

theorem carry_doubling (i j : TreeN) :
    bit (carry (i+i) (j+j)) + bit (carry i i) + bit (carry j j) =
    bit (carry i j) + bit (carry i j) + bit (carry (i+j) (i+j)) := by
  by_cases hi : i = o
  · rw [hi,TreeN.zero_add,TreeN.zero_add,(carry_zero _).1,(carry_zero _).1,
      (carry_zero _).1,bit_zero,zero_add]
  by_cases hj : j = o
  · rw [hj,TreeN.add_zero,TreeN.add_zero,(carry_zero _).2,(carry_zero _).2,
      (carry_zero _).2,bit_zero,zero_add,add_zero,zero_add,zero_add]
  have hsi := squared (ord_nonzero i hi)
  have hsj := squared (ord_nonzero j hj)
  have corr (h : (a i*b i)*(a j*b j) < 𝟘)
      (hs : bit (carry i i) + bit (carry j j) = 𝟙) :
      bit (carry (i+i) (j+j)) + bit (carry i i) + bit (carry j j) =
      bit (carry i j) + bit (carry i j) + bit (carry (i+j) (i+j)) := by
    obtain ⟨hm,hc⟩ := mixed_sign i j hi hj h
    rw [add_assoc,hs,hm,add_assoc,hc,add_comm (bit (!carry (i+j) (i+j))) (bit (carry (i+j) (i+j))),
      bit_pair]
  rcases signs (uncut i hi) with ix|ix <;> rcases signs (uncut j hj) with jx|jx
  · have hc : 𝟘 < b i*b j*b (i+j) := by
      rw [(cross i j).1]
      exact pos_add (TOField.mul_pos hsi jx) (TOField.mul_pos hsj ix)
    rw [same_sign i j (TOField.mul_pos ix jx),(doubled_iff _).mpr ix,(doubled_iff _).mpr jx,
      (carry_add _ _).mpr hc,add_assoc,add_comm (bit (carry (i+j) (i+j)))]
  · apply corr (pn ix jx)
    rw [(doubled_iff _).mpr ix,below (doubled_iff _) jx,bit_zero,add_zero,bit_one]
  · apply corr (by rw [mul_comm]; exact pn jx ix)
    rw [(doubled_iff _).mpr jx,below (doubled_iff _) ix,bit_zero,zero_add,bit_one]
  · have hc : b i*b j*b (i+j) < 𝟘 := by
      rw [(cross i j).1]
      exact neg_add' (pn hsi jx) (pn hsj ix)
    rw [same_sign i j (nn ix jx),below (doubled_iff _) ix,below (doubled_iff _) jx,
      below (carry_add _ _) hc,bit_zero,add_zero,add_zero,zero_add,zero_add]

end CNNA.PaperECarry
