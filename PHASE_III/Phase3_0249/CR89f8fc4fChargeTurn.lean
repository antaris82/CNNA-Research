import Phase3_0186.GenesisDRPBankNoDrain

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChargeTurn
open LocalStar.PolyId

local notation "R" => TreeR QStar

def Law (r a b : R) : Prop :=
    (𝟙+r*r)*a = 𝟙 + -(r*r) ∧ (𝟙+r*r)*b = r+r

theorem denom_pos (r : R) : 𝟘 < 𝟙+r*r := by
    have h := TreeR.add_le_add_left (𝟙 : R) (omegaReal_square_nonneg r)
    rw [add_zero] at h
    exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one h

theorem cancel_pos {d a b : R} (hd : 𝟘 < d) (he : d*a = d*b) : a = b := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := d) (Or.inr hd)
    have h := congrArg (fun x => i*x) he
    change i*(d*a) = i*(d*b) at h
    rw [← mul_assoc,← mul_assoc,mul_comm i d,hi,one_mul,one_mul] at h
    exact h

theorem exists_turn (r : R) : ∃ a b, Law r a b := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := 𝟙+r*r) (Or.inr (denom_pos r))
    refine ⟨i*(𝟙 + -(r*r)),i*(r+r),?_,?_⟩
    · rw [← mul_assoc,hi,one_mul]
    · rw [← mul_assoc,hi,one_mul]

theorem unique {r a b u v : R} (h : Law r a b) (k : Law r u v) : a = u ∧ b = v :=
    ⟨cancel_pos (denom_pos r) (h.1.trans k.1.symm),cancel_pos (denom_pos r) (h.2.trans k.2.symm)⟩

private def x := PE.var TreeN.zero

private theorem circle :
    polyCheck ((PE.one + -(x*x))*(PE.one + -(x*x)) + (x+x)*(x+x))
        ((PE.one + x*x)*(PE.one + x*x)) = true := by decide +kernel

theorem norm {r a b : R} (h : Law r a b) : a*a+b*b = 𝟙 := by
    apply cancel_pos (TreeR.mul_pos (denom_pos r) (denom_pos r))
    rw [left_distrib,mul_mul_mul_comm,mul_mul_mul_comm (𝟙+r*r) (𝟙+r*r) b b,h.1,h.2,mul_one]
    exact polyCheck_sound (ρ := lookup [r]) circle

theorem idle : Law 𝟘 𝟙 𝟘 := by
    unfold Law
    rw [mul_one,mul_zero,mul_zero,neg_zero,add_zero,add_zero]
    exact ⟨rfl,rfl⟩

theorem full : Law 𝟙 𝟘 𝟙 := by
    unfold Law
    rw [mul_one,mul_zero,mul_one,add_neg_cancel]
    exact ⟨rfl,rfl⟩

theorem veto_square {r a b : R} (h : Law r a b) : a = 𝟘 ↔ r*r=𝟙 := by
    constructor
    · intro ha
      have e := h.1
      rw [ha,mul_zero] at e
      have z := congrArg (fun t => t+r*r) e
      change 𝟘+r*r = (𝟙 + -(r*r))+r*r at z
      rw [zero_add,LocalStar.sub_add_cancel'] at z
      exact z
    · intro e
      apply cancel_pos (denom_pos r)
      rw [h.1,e,add_neg_cancel,mul_zero]

theorem veto_iff {r a b : R} (h : Law r a b) (hr : 𝟘 ≤ r) : a = 𝟘 ↔ r=𝟙 := by
    rw [veto_square h]
    constructor
    · intro he
      have hi := TreeR.add_le_add_right (𝟙 : R) hr
      rw [zero_add] at hi
      apply cancel_pos (TreeR.lt_of_lt_of_le TreeR.zero_lt_one hi)
      rw [right_distrib,he,one_mul,mul_one,add_comm]
    · intro he
      rw [he,one_mul]

private def y := PE.var TreeN.one
private def z := PE.var (TreeN.succ TreeN.one)
private def w := PE.var (TreeN.succ (TreeN.succ TreeN.one))

private theorem distance_cert :
    polyCheck ((x + -z)*(x + -z)+(y + -w)*(y + -w))
        (((x*x+y*y) + (z*z+w*w)) + -((x*z+y*w)+(x*z+y*w))) = true := by decide +kernel

private theorem dot_cert :
    polyCheck (((PE.one+x*x)*(PE.one+y*y)) +
        -((PE.one + -(x*x))*(PE.one + -(y*y)) + (x+x)*(y+y)))
        ((PE.one+PE.one)*((x + -y)*(x + -y))) = true := by decide +kernel

def chord (a b u v : R) : R := (a + -u)*(a + -u) + (b + -v)*(b + -v)

theorem chord_identity {r s a b u v : R} (h : Law r a b) (k : Law s u v) :
    ((𝟙+r*r)*(𝟙+s*s))*chord a b u v = ((𝟙+𝟙)+(𝟙+𝟙))*((r + -s)*(r + -s)) := by
    have e : chord a b u v =
        ((a*a+b*b) + (u*u+v*v)) + -((a*u+b*v)+(a*u+b*v)) :=
        polyCheck_sound (ρ := lookup [a,b,u,v]) distance_cert
    have d : ((𝟙+r*r)*(𝟙+s*s)) + -((𝟙 + -(r*r))*(𝟙 + -(s*s)) + (r+r)*(s+s)) =
        (𝟙+𝟙)*((r + -s)*(r + -s)) := polyCheck_sound (ρ := lookup [r,s]) dot_cert
    let m := (𝟙+r*r)*(𝟙+s*s)
    have c : m*(a*u+b*v) = (𝟙 + -(r*r))*(𝟙 + -(s*s)) + (r+r)*(s+s) := by
        dsimp only [m]
        rw [left_distrib,mul_mul_mul_comm,mul_mul_mul_comm (𝟙+r*r) (𝟙+s*s) b v,h.1,k.1,h.2,k.2]
    change m * _ = _
    rw [e,norm h,norm k,left_distrib,mul_neg,left_distrib m,left_distrib m,mul_one,c,
        neg_add,add_add_add_comm]
    unfold m
    rw [d,← right_distrib]

theorem chord_bound {r s a b u v : R} (h : Law r a b) (k : Law s u v) :
    chord a b u v ≤ ((𝟙+𝟙)+(𝟙+𝟙))*((r + -s)*(r + -s)) := by
    have hg (t : R) : 𝟙 ≤ 𝟙+t*t := by
        have hh := TreeR.add_le_add_left (𝟙 : R) (omegaReal_square_nonneg t)
        rwa [add_zero] at hh
    have hu := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (denom_pos r)) (hg s)
    rw [mul_one] at hu
    have hz := TreeR.add_le_add (omegaReal_square_nonneg (a + -u)) (omegaReal_square_nonneg (b + -v))
    rw [zero_add] at hz
    have hh := TreeR.mul_le_mul_of_nonneg_left hz (TreeR.le_trans (hg r) hu)
    rw [mul_one,mul_comm _ ((𝟙+r*r)*(𝟙+s*s))] at hh
    rw [← chord_identity h k]
    exact hh

theorem overdriven {a b : R} (h : Law (𝟙+𝟙) a b) :
    let two : R := 𝟙+𝟙
    let five := 𝟙+(two+two)
    five*a = -(two+𝟙) ∧ five*b = two+two ∧ a ≠ 𝟘 := by
    have ht := TreeR.add_lt_add_right (𝟙 : R) TreeR.zero_lt_one
    rw [zero_add] at ht
    have ha := h.1
    have hb := h.2
    rw [right_distrib (𝟙 : R) 𝟙 (𝟙+𝟙),one_mul] at ha hb
    refine ⟨?_,hb,?_⟩
    · rw [ha]
      exact polyCheck_sound (ρ := lookup ([] : List R))
          (e₁ := PE.one + -((PE.one+PE.one)+(PE.one+PE.one)))
          (e₂ := -((PE.one+PE.one)+PE.one)) (by decide +kernel)
    · intro he
      have ee := (veto_iff h (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one ht))).mp he
      rw [ee] at ht
      exact TreeR.lt_irrefl _ ht

end LocalStar.Rootless.ChargeTurn
