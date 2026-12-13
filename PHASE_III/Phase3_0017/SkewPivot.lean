import Phase3_0017.RationalApproximation
import Foundation.ListSums
import Foundation.Algebra
import LocalStar.ZornCoord
import LocalStar.LongTrans

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn
local notation "S" => LocalStar.sumL

def p3qSchur (B : TreeN → TreeN → QStar) (a b : TreeN) (i j : TreeN) : QStar :=
  B i j + ((B i a * inv (B a b))*B b j + -((B i b * inv (B a b))*B a j))

private theorem p3q_pivot_skew_cert : polyCheck
    (PE.var i0 + ((PE.var i1 * PE.var i5)*PE.var i2 + -((PE.var i3 * PE.var i5)*PE.var i4)))
    (-(-(PE.var i0) + (((-(PE.var i4))*PE.var i5)*(-(PE.var i3)) + -(((-(PE.var i2))*PE.var i5)*(-(PE.var i1)))))) = true := by decide +kernel

private theorem p3q_pivot_skew_term (x a b c d k : QStar) :
    x + ((a*k)*b + -((c*k)*d)) = -(-x + (((-d)*k)*(-c) + -(((-b)*k)*(-a)))) :=
  polyCheck_sound (ρ := lookup [x,a,b,c,d,k]) p3q_pivot_skew_cert

theorem p3q_schur_skew (B : TreeN → TreeN → QStar) (hs : ∀ i j, B i j = -B j i) (a b i j : TreeN) :
    p3qSchur B a b i j = -p3qSchur B a b j i := by
  unfold p3qSchur
  have h := p3q_pivot_skew_term (B i j) (B i a) (B b j) (B i b) (B a j) (inv (B a b))
  calc
    _ = _ := h
    _ = - (B j i + ((B j a * inv (B a b))*B b i + -((B j b * inv (B a b))*B a i))) := by
      rw [← hs j i,← hs j a,← hs b i,← hs j b,← hs a i]

theorem p3q_schur_diagonal (B : TreeN → TreeN → QStar) (hs : ∀ i j, B i j = -B j i) (a b i : TreeN) :
    p3qSchur B a b i i = 𝟘 := LocalStar.eq_zero_of_eq_neg (p3q_schur_skew B hs a b i i)

def p3qLiftA (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar) : QStar :=
  inv (B a b) * S I (fun j => B b j * v j)

def p3qLiftB (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar) : QStar :=
  -(inv (B a b) * S I (fun j => B a j * v j))

def p3qLift (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar) (i : TreeN) : QStar :=
  if i = a then p3qLiftA B a b I v else if i = b then p3qLiftB B a b I v else v i

theorem p3q_lift_a (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar) :
    p3qLift B a b I v a = p3qLiftA B a b I v := by
  unfold p3qLift
  rw [ite_eq_left rfl]

theorem p3q_lift_b (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar) (hab : b ≠ a) :
    p3qLift B a b I v b = p3qLiftB B a b I v := by
  unfold p3qLift
  rw [ite_eq_right hab,ite_eq_left rfl]

theorem p3q_lift_rest (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar) (i : TreeN)
    (ha : i ≠ a) (hb : i ≠ b) : p3qLift B a b I v i = v i := by
  unfold p3qLift
  rw [ite_eq_right ha,ite_eq_right hb]

theorem p3q_lift_row (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar)
    (hab : b ≠ a) (ha : ¬ InL a I) (hb : ¬ InL b I) (i : TreeN) :
    S (a::b::I) (fun j => B i j * p3qLift B a b I v j) =
      B i a * p3qLiftA B a b I v + (B i b * p3qLiftB B a b I v + S I (fun j => B i j * v j)) := by
  change B i a * p3qLift B a b I v a + (B i b * p3qLift B a b I v b + S I (fun j => B i j * p3qLift B a b I v j)) = _
  rw [p3q_lift_a,p3q_lift_b B a b I v hab]
  have he : S I (fun j => B i j * p3qLift B a b I v j) = S I (fun j => B i j * v j) := by
    apply LocalStar.sumL_congr
    intro j hj
    rw [p3q_lift_rest B a b I v j (fun h => ha (h ▸ hj)) (fun h => hb (h ▸ hj))]
  rw [he]

theorem p3q_schur_row (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar) (i : TreeN) :
    S I (fun j => p3qSchur B a b i j * v j) =
      B i a * p3qLiftA B a b I v + (B i b * p3qLiftB B a b I v + S I (fun j => B i j * v j)) := by
  have he : S I (fun j => p3qSchur B a b i j * v j) = S I (fun j => B i j*v j +
      ((B i a*inv (B a b))*(B b j*v j) + -((B i b*inv (B a b))*(B a j*v j)))) := by
    apply LocalStar.sumL_congr
    intro j _
    unfold p3qSchur
    simp only [right_distrib,neg_mul,mul_assoc]
  rw [he,LocalStar.sumL_add,LocalStar.sumL_add,LocalStar.sumL_neg,LocalStar.sumL_mul_left,LocalStar.sumL_mul_left]
  unfold p3qLiftA p3qLiftB
  rw [mul_assoc (B i a),mul_assoc (B i b),mul_neg]
  rw [add_comm (S I (fun j => B i j*v j)),add_assoc]

theorem p3q_lift_pivot_a (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar)
    (hp : B a b ≠ 𝟘) (hz : ∀ i, B i i = 𝟘) (hab : b ≠ a) (ha : ¬ InL a I) (hb : ¬ InL b I) :
    S (a::b::I) (fun j => B a j * p3qLift B a b I v j) = 𝟘 := by
  rw [p3q_lift_row B a b I v hab ha hb,hz a,zero_mul,zero_add]
  unfold p3qLiftB
  rw [mul_neg,← mul_assoc,LocalStar.mul_inv_self hp,one_mul,neg_add_cancel]

theorem p3q_lift_pivot_b (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar)
    (hp : B a b ≠ 𝟘) (hs : ∀ i j, B i j = -B j i) (hz : ∀ i, B i i = 𝟘)
    (hab : b ≠ a) (ha : ¬ InL a I) (hb : ¬ InL b I) :
    S (a::b::I) (fun j => B b j * p3qLift B a b I v j) = 𝟘 := by
  rw [p3q_lift_row B a b I v hab ha hb,hz b,zero_mul,zero_add,hs b a]
  unfold p3qLiftA
  rw [neg_mul,← mul_assoc,LocalStar.mul_inv_self hp,one_mul,neg_add_cancel]

theorem p3q_lift_kernel (B : TreeN → TreeN → QStar) (a b : TreeN) (I : List TreeN) (v : TreeN → QStar)
    (hp : B a b ≠ 𝟘) (hs : ∀ i j, B i j = -B j i) (hz : ∀ i, B i i = 𝟘)
    (hab : b ≠ a) (ha : ¬ InL a I) (hb : ¬ InL b I)
    (hv : ∀ i, InL i I → S I (fun j => p3qSchur B a b i j * v j) = 𝟘) :
    ∀ i, InL i (a::b::I) → S (a::b::I) (fun j => B i j * p3qLift B a b I v j) = 𝟘 := by
  intro i hi
  rcases hi with h | h | h
  · subst i; exact p3q_lift_pivot_a B a b I v hp hz hab ha hb
  · subst i; exact p3q_lift_pivot_b B a b I v hp hs hz hab ha hb
  · rw [p3q_lift_row B a b I v hab ha hb,← p3q_schur_row B a b I v i]
    exact hv i h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3qSchur
#print axioms LocalStar.Rootless.p3q_schur_skew
#print axioms LocalStar.Rootless.p3q_schur_diagonal
#print axioms LocalStar.Rootless.p3qLiftA
#print axioms LocalStar.Rootless.p3qLiftB
#print axioms LocalStar.Rootless.p3qLift
#print axioms LocalStar.Rootless.p3q_lift_a
#print axioms LocalStar.Rootless.p3q_lift_b
#print axioms LocalStar.Rootless.p3q_lift_rest
#print axioms LocalStar.Rootless.p3q_lift_row
#print axioms LocalStar.Rootless.p3q_schur_row
#print axioms LocalStar.Rootless.p3q_lift_pivot_a
#print axioms LocalStar.Rootless.p3q_lift_pivot_b
#print axioms LocalStar.Rootless.p3q_lift_kernel
