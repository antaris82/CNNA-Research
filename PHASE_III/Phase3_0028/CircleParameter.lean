import Phase3_0027.SignedStages
import LocalStar.ZornCoord
import TreeAnalysis.RealOrderApartness

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

private def p3abDenSeq (c : CSeq QStar) : CSeq QStar := addSeq (constSeq 𝟙) (mulSeq c c)

private def p3abDenWit (c : CSeq QStar) : PosWit (p3abDenSeq c).seq :=
  ⟨TreeN.zero,TreeN.zero,fun n _ => by
    rw [eps_zero]
    change (𝟙 : QStar) ≤ 𝟙 + c.seq n*c.seq n
    have h := TOField.add_le_add_left (𝟙 : QStar) (LocalStar.mul_self_nonneg (c.seq n))
    rw [add_zero] at h
    exact h⟩

private def p3abInvSeq (c : CSeq QStar) : CSeq QStar := invSeq (p3abDenSeq c) (p3abDenWit c)

private theorem p3ab_rep_inv_mul (c : CSeq QStar) :
    (𝟙+mkR c*mkR c)*mkR (p3abInvSeq c) = 𝟙 :=
  mkR_sound (mul_invSeq_equiv (p3abDenSeq c) (p3abDenWit c))

def p3abCircleInv : TreeR QStar → TreeR QStar := TreeR.lift1 p3abInvSeq (fun a b h => by
  have he := mkR_sound h
  have hb := p3ab_rep_inv_mul b
  rw [← he] at hb
  exact mkR_exact (TreeR.inv_unique (p3ab_rep_inv_mul a) hb))

theorem p3ab_circle_inv_law (s : TreeR QStar) : (𝟙+s*s)*p3abCircleInv s = 𝟙 := by
  induction s using TreeR.ind_mkR with
  | h c => exact p3ab_rep_inv_mul c

theorem p3ab_circle_den_lower (s : TreeR QStar) : 𝟙 ≤ 𝟙+s*s := by
  have h := TreeR.add_le_add_left (𝟙 : TreeR QStar) (omegaReal_square_nonneg s)
  rw [add_zero] at h
  exact h

theorem p3ab_circle_inv_nonneg (s : TreeR QStar) : 𝟘 ≤ p3abCircleInv s := by
  apply TreeR.le_of_not_lt
  intro h
  have hd := TreeR.lt_of_lt_of_le (TreeR.zero_lt_one (K := QStar)) (p3ab_circle_den_lower s)
  have he := TreeR.mul_lt_mul_of_pos_left hd h
  rw [p3ab_circle_inv_law,mul_zero] at he
  exact TreeR.not_lt_of_le (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))) he

theorem p3ab_circle_inv_le_one (s : TreeR QStar) : p3abCircleInv s ≤ 𝟙 := by
  have h := TreeR.mul_le_mul_of_nonneg_left (p3ab_circle_inv_nonneg s) (p3ab_circle_den_lower s)
  rw [mul_one,mul_comm (p3abCircleInv s) (𝟙+s*s),p3ab_circle_inv_law] at h
  exact h

def p3abCircleA (s : TreeR QStar) : TreeR QStar := -(s+s)*p3abCircleInv s

def p3abCircleD (s : TreeR QStar) : TreeR QStar := (𝟙+ -(s*s))*p3abCircleInv s

private theorem p3ab_circle_cert : polyCheck
    (((-(PE.var i0+PE.var i0)*PE.var i1)*(-(PE.var i0+PE.var i0)*PE.var i1))+((PE.one+ -(PE.var i0*PE.var i0))*PE.var i1)*((PE.one+ -(PE.var i0*PE.var i0))*PE.var i1))
    (((PE.one+PE.var i0*PE.var i0)*PE.var i1)*((PE.one+PE.var i0*PE.var i0)*PE.var i1)) = true := by decide +kernel

private theorem p3ab_circle_alg (s z : TreeR QStar) :
    (-(s+s)*z)*(-(s+s)*z)+((𝟙+ -(s*s))*z)*((𝟙+ -(s*s))*z) = ((𝟙+s*s)*z)*((𝟙+s*s)*z) :=
  polyCheck_sound (ρ := lookup [s,z]) p3ab_circle_cert

theorem p3ab_circle_unit (s : TreeR QStar) : p3abCircleA s*p3abCircleA s+p3abCircleD s*p3abCircleD s = 𝟙 := by
  unfold p3abCircleA p3abCircleD
  rw [p3ab_circle_alg,p3ab_circle_inv_law,mul_one]

theorem p3ab_circle_start : p3abCircleA (-𝟙) = 𝟙 ∧ p3abCircleD (-𝟙) = 𝟘 := by
  have h := p3ab_circle_inv_law (-𝟙)
  rw [neg_mul_neg,mul_one] at h
  constructor
  · unfold p3abCircleA
    rw [← neg_add,neg_neg]
    exact h
  · unfold p3abCircleD
    rw [neg_mul_neg,mul_one,add_neg_cancel,zero_mul]

theorem p3ab_circle_end : p3abCircleA 𝟙 = -𝟙 ∧ p3abCircleD 𝟙 = 𝟘 := by
  have h := p3ab_circle_inv_law 𝟙
  rw [mul_one] at h
  constructor
  · unfold p3abCircleA
    rw [neg_mul,h]
  · unfold p3abCircleD
    rw [mul_one,add_neg_cancel,zero_mul]

theorem p3ab_circle_mid : p3abCircleA 𝟘 = 𝟘 ∧ p3abCircleD 𝟘 = 𝟙 := by
  have h := p3ab_circle_inv_law 𝟘
  rw [mul_zero,add_zero,one_mul] at h
  constructor
  · unfold p3abCircleA
    rw [zero_add,neg_zero,zero_mul]
  · unfold p3abCircleD
    rw [mul_zero,neg_zero,add_zero,one_mul,h]

private theorem p3ab_dot_cert : polyCheck
    ((-(PE.var i0+PE.var i0)*PE.var i2)*(-(PE.var i1+PE.var i1)*PE.var i3)+
      ((PE.one+ -(PE.var i0*PE.var i0))*PE.var i2)*((PE.one+ -(PE.var i1*PE.var i1))*PE.var i3)+
      (((PE.var i0+ -PE.var i1)*(PE.var i0+ -PE.var i1))+((PE.var i0+ -PE.var i1)*(PE.var i0+ -PE.var i1)))*(PE.var i2*PE.var i3))
    (((PE.one+PE.var i0*PE.var i0)*PE.var i2)*((PE.one+PE.var i1*PE.var i1)*PE.var i3)) = true := by decide +kernel

private theorem p3ab_dot_alg (s t z w : TreeR QStar) :
    (-(s+s)*z)*(-(t+t)*w)+((𝟙+ -(s*s))*z)*((𝟙+ -(t*t))*w)+
      (((s+ -t)*(s+ -t))+((s+ -t)*(s+ -t)))*(z*w) = ((𝟙+s*s)*z)*((𝟙+t*t)*w) :=
  polyCheck_sound (ρ := lookup [s,t,z,w]) p3ab_dot_cert

private theorem p3ab_chord_cert : polyCheck
    ((PE.var i0+ -PE.var i2)*(PE.var i0+ -PE.var i2)+(PE.var i1+ -PE.var i3)*(PE.var i1+ -PE.var i3))
    (((PE.var i0*PE.var i0+PE.var i1*PE.var i1)+(PE.var i2*PE.var i2+PE.var i3*PE.var i3))+
      -((PE.var i0*PE.var i2+PE.var i1*PE.var i3)+(PE.var i0*PE.var i2+PE.var i1*PE.var i3))) = true := by decide +kernel

private theorem p3ab_chord_alg (a d b e : TreeR QStar) :
    (a+ -b)*(a+ -b)+(d+ -e)*(d+ -e) = ((a*a+d*d)+(b*b+e*e))+ -((a*b+d*e)+(a*b+d*e)) :=
  polyCheck_sound (ρ := lookup [a,d,b,e]) p3ab_chord_cert

private theorem p3ab_chord_cancel (x y : TreeR QStar) : (x+y)+(x+y)+ -(x+x) = y+y := by
  rw [add_add_add_comm x y x y,add_right_comm (x+x) (y+y) (-(x+x)),add_neg_cancel,zero_add]

def p3abCircleChord (s t : TreeR QStar) : TreeR QStar :=
  (p3abCircleA s+ -(p3abCircleA t))*(p3abCircleA s+ -(p3abCircleA t))+
  (p3abCircleD s+ -(p3abCircleD t))*(p3abCircleD s+ -(p3abCircleD t))

theorem p3ab_circle_chord (s t : TreeR QStar) : p3abCircleChord s t =
    (omegaRealTwo*omegaRealTwo)*((s+ -t)*(s+ -t))*(p3abCircleInv s*p3abCircleInv t) := by
  let x := p3abCircleA s*p3abCircleA t+p3abCircleD s*p3abCircleD t
  let q := (s+ -t)*(s+ -t)
  let z := p3abCircleInv s*p3abCircleInv t
  have h : x+(q+q)*z = 𝟙 := by
    change (-(s+s)*p3abCircleInv s)*(-(t+t)*p3abCircleInv t)+
      ((𝟙+ -(s*s))*p3abCircleInv s)*((𝟙+ -(t*t))*p3abCircleInv t)+(q+q)*z = 𝟙
    rw [show (-(s+s)*p3abCircleInv s)*(-(t+t)*p3abCircleInv t)+
      ((𝟙+ -(s*s))*p3abCircleInv s)*((𝟙+ -(t*t))*p3abCircleInv t)+(q+q)*z =
      ((𝟙+s*s)*p3abCircleInv s)*((𝟙+t*t)*p3abCircleInv t) from p3ab_dot_alg s t _ _,p3ab_circle_inv_law,p3ab_circle_inv_law,mul_one]
  unfold p3abCircleChord
  rw [p3ab_chord_alg,p3ab_circle_unit,p3ab_circle_unit]
  change (𝟙+𝟙)+ -(x+x) = (omegaRealTwo*omegaRealTwo)*q*z
  calc
    (𝟙+𝟙)+ -(x+x) = (x+(q+q)*z)+(x+(q+q)*z)+ -(x+x) := by rw [h]
    _ = (q+q)*z+(q+q)*z := p3ab_chord_cancel x ((q+q)*z)
    _ = (omegaRealTwo*omegaRealTwo)*q*z := by
      rw [mul_assoc omegaRealTwo omegaRealTwo q,omegaRealTwo_mul_eq_add (omegaRealTwo*q),omegaRealTwo_mul_eq_add q,right_distrib,right_distrib,right_distrib]

theorem p3ab_circle_chord_bound (s t : TreeR QStar) : p3abCircleChord s t ≤
    (omegaRealTwo*omegaRealTwo)*((s+ -t)*(s+ -t)) := by
  rw [p3ab_circle_chord]
  have h1 := TreeR.mul_le_mul_of_nonneg_left (p3ab_circle_inv_nonneg s) (p3ab_circle_inv_le_one t)
  rw [mul_one] at h1
  have hz := TreeR.le_trans h1 (p3ab_circle_inv_le_one s)
  have hsq := omegaReal_square_nonneg (s+ -t)
  have hnon := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg omegaRealTwo) hsq
  rw [mul_zero] at hnon
  have h := TreeR.mul_le_mul_of_nonneg_left hnon hz
  rw [mul_one] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3abCircleInv
#print axioms LocalStar.Rootless.p3ab_circle_inv_law
#print axioms LocalStar.Rootless.p3ab_circle_den_lower
#print axioms LocalStar.Rootless.p3ab_circle_inv_nonneg
#print axioms LocalStar.Rootless.p3ab_circle_inv_le_one
#print axioms LocalStar.Rootless.p3abCircleA
#print axioms LocalStar.Rootless.p3abCircleD
#print axioms LocalStar.Rootless.p3ab_circle_unit
#print axioms LocalStar.Rootless.p3ab_circle_start
#print axioms LocalStar.Rootless.p3ab_circle_end
#print axioms LocalStar.Rootless.p3ab_circle_mid
#print axioms LocalStar.Rootless.p3abCircleChord
#print axioms LocalStar.Rootless.p3ab_circle_chord
#print axioms LocalStar.Rootless.p3ab_circle_chord_bound
