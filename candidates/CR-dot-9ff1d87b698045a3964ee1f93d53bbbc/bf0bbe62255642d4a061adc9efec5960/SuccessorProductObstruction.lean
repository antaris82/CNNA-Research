import NativeSquareDescent
import TreeAnalysis.FoundationsClosure
import candidates.«CR-dot-9ff1d87b698045a3964ee1f93d53bbbc».«ea6be37edc2d486aae4382ff09cbe8c8».SuccessorFactorSeparation
import candidates.«CR-dot-9ff1d87b698045a3964ee1f93d53bbbc».«0ad003d3549f445180d26f86492a1dc5».SuccessorSquareGap

open CSR CRing TField TOField TreeZ LocalStar.PolyId LocalStar.RatNF

namespace LocalStar.Rootless.SuccessorProductObstruction
open SuccessorFactorSeparation SuccessorSquareDescent

private theorem abs_mul (a b : TreeZ) : absN (a*b) = absN a * absN b := by
  cases sign b with
  | zero E =>
    rw [E,mul_zero,← ofN_zero,absN_ofN,TreeN.mul_zero]
  | pos n E => rw [E,absN_mul_ofN,absN_ofN]
  | neg n E => rw [E,mul_neg,absN_neg,absN_mul_ofN,absN_neg,absN_ofN]

private theorem assoc_cross (p q c d : TreeZ) :
    p*q*c*d = p*(q*c*d) ∧ p*q*c*d = c*(p*q*d) := by
  let P := PE.var TreeN.zero
  let Q := PE.var TreeN.one
  let C := PE.var TreeN.two
  let D := PE.var (TreeN.succ TreeN.two)
  have L : polyCheck (P*Q*C*D) (P*(Q*C*D)) = true := by decide +kernel
  have R : polyCheck (P*Q*C*D) (C*(P*Q*D)) = true := by decide +kernel
  exact ⟨polyCheck_sound (lookup [p,q,c,d]) L, polyCheck_sound (lookup [p,q,c,d]) R⟩

private theorem coefficient_nonnegative_on_successor (n : TreeN) :
    ∃ k : TreeN, coefficient (ofN (TreeN.succ n)) = ofN (TreeN.succ k) := by
  let P := PE.var TreeN.zero
  let I := PE.one
  let X := P+I
  have H : polyCheck (X*X*X + -X + I) (I+P*X*(X+I)) = true := by decide +kernel
  have E : coefficient (ofN n + 𝟙) = 𝟙 + ofN n*(ofN n+𝟙)*((ofN n+𝟙)+𝟙) :=
    polyCheck_sound (lookup [ofN n]) H
  rw [← ofN_one, ← ofN_add, ← ofN_add, ← ofN_mul, ← ofN_mul, ← ofN_add] at E
  refine ⟨n*(TreeN.succ n)*((TreeN.succ n)+TreeN.one),?_⟩
  rw [TreeN.add_comm TreeN.one, TreeN.add_one] at E
  rw [TreeN.add_one] at E
  exact E

private theorem square_root_above_one {a p : TreeN} (hp : TreeN.PathLT TreeN.one p)
    (E : p = a*a) : TreeN.PathLT TreeN.one a := by
  rcases TreeN.lt_or_eq_or_gt TreeN.one a with l | e | l
  · exact l
  · rw [← e,TreeN.one_mul] at E
    rw [E] at hp
    exact False.elim (TreeN.lt_irrefl _ hp)
  · have z : a = TreeN.zero := le_zero_eq (TreeN.le_of_lt_succ l)
    rw [z,TreeN.zero_mul] at E
    rw [E] at hp
    exact False.elim (TreeN.not_lt_zero _ hp)

def product (n : TreeN) : TreeZ :=
  let p := ofN n
  p*(p+ -𝟙)*coefficient p*coefficient (p+𝟙)

theorem successor_product_not_integral_square (n : TreeN) (hn : TreeN.PathLT TreeN.one n)
    (z : TreeZ) : z*z ≠ product n := by
  intro H
  let p := ofN n
  let c := coefficient p
  let d := coefficient (p+𝟙)
  let q := p+ -𝟙
  let r := absN z
  have H0 : z ≠ 𝟘 := by
    intro E
    have hp : p ≠ 𝟘 := ofN_ne_zero (TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) hn)
    have hq : q ≠ 𝟘 := by
      intro G
      have N : p = 𝟙 := by
        calc
          p = (p+ -𝟙)+𝟙 := by rw [add_assoc,add_comm (-𝟙 : TreeZ),add_neg_cancel,add_zero]
          _ = 𝟙 := by
            change q+𝟙 = 𝟙
            rw [G,zero_add]
      have T := ofN_injective N
      rw [T] at hn
      exact TreeN.lt_irrefl _ hn
    obtain ⟨k,Ek⟩ := TreeN.pos_iff_succ (TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) hn)
    obtain ⟨i,Ei⟩ := coefficient_nonnegative_on_successor k
    obtain ⟨j,Ej⟩ := coefficient_nonnegative_on_successor n
    have hc : c ≠ 𝟘 := by
      change coefficient (ofN n) ≠ 𝟘
      rw [Ek,Ei]
      exact ofN_ne_zero (TreeN.zero_lt_succ i)
    have hd : d ≠ 𝟘 := by
      change coefficient (ofN n+𝟙) ≠ 𝟘
      rw [← ofN_one,← ofN_add,TreeN.add_one,Ej]
      exact ofN_ne_zero (TreeN.zero_lt_succ j)
    change z*z = p*q*c*d at H
    rw [E,zero_mul] at H
    exact hd ((TreeZ.mul_eq_zero H.symm).resolve_left
      (fun L => hc ((TreeZ.mul_eq_zero L).resolve_left
        (fun M => hq ((TreeZ.mul_eq_zero M).resolve_left hp)))))
  have hr : TreeN.PathLT TreeN.zero r := absN_pos H0
  have hn0 := TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) hn
  obtain ⟨k,Ek⟩ := TreeN.pos_iff_succ hn0
  obtain ⟨i,Ei⟩ := coefficient_nonnegative_on_successor k
  have Ec : c = ofN (TreeN.succ i) := by
    change coefficient (ofN n) = _
    rw [Ek,Ei]
  have C : absN c = TreeN.succ i := by rw [Ec,absN_ofN]
  have Cp : TreeN.PathLT TreeN.zero (absN c) := by rw [C]; exact TreeN.zero_lt_succ i
  obtain ⟨cpP,cpC⟩ := path_factor_separation_coprime n
  obtain ⟨assocP,assocC⟩ := assoc_cross p q c d
  have L : r*r = absN p * absN (q*c*d) := by
    change z*z = p*q*c*d at H
    rw [assocP] at H
    have E := congrArg absN H
    rw [abs_mul,abs_mul] at E
    exact E
  have M : r*r = absN c * absN (p*q*d) := by
    change z*z = p*q*c*d at H
    rw [assocC] at H
    have E := congrArg absN H
    rw [abs_mul,abs_mul] at E
    exact E
  obtain ⟨a,_,F,_⟩ := coprime_path_factors_of_square (absN p) (absN (q*c*d)) r
    (by change TreeN.PathLT TreeN.zero (absN (ofN n)); rw [absN_ofN]; exact hn0) hr cpP L
  change absN (ofN n) = a*a at F
  rw [absN_ofN] at F
  obtain ⟨b,_,G,_⟩ := coprime_path_factors_of_square (absN c) (absN (p*q*d)) r Cp hr cpC M
  have e : c = (ofN b)*(ofN b) := by
    rw [Ec,← C,G,ofN_mul]
  have s : SuccessorSquareGap.square (TreeQ.ofZ (ofN b) : QStar) =
      SuccessorSquareGap.cube (natCast (K := QStar) (a*a)) +
        -natCast (K := QStar) (a*a) + 𝟙 := by
    rw [← F]
    unfold SuccessorSquareGap.square SuccessorSquareGap.cube
    rw [← TreeQ.ofZ_mul,← e]
    change TreeQ.ofZ (coefficient (ofN n)) = _
    unfold coefficient
    rw [TreeQ.ofZ_add,TreeQ.ofZ_add,TreeQ.ofZ_mul,TreeQ.ofZ_mul]
    rw [TreeQ.ofZ_neg, ← TreeQ.natCast_eq_ofZ]
    rfl
  exact SuccessorSquareGap.square_arity_coefficient_no_integer_square a
    (square_root_above_one hn F) (ofN b) s

theorem successor_product_not_rational_square (n : TreeN) (hn : TreeN.PathLT TreeN.one n)
    (f : Frac) :
    ¬ Frac.Eqv (Frac.mul f f) ⟨product n,TreeN.one,TreeN.zero_lt_succ TreeN.zero⟩ := by
  intro E
  obtain ⟨z,H⟩ := integral_value_with_rational_square_has_integral_square_root f (product n) E
  exact successor_product_not_integral_square n hn z H

theorem successor_product_not_path_rational_square (n : TreeN)
    (hn : TreeN.PathLT TreeN.one n) (x : QStar) :
    x*x ≠ (TreeQ.ofZ (product n) : QStar) := by
  intro E
  let f := canonQ x
  have H : (TreeQ.ofF (Frac.mul f f) : QStar) = TreeQ.ofZ (product n) := by
    rw [← TreeQ.mul_ofF,ofF_canonQ, E]
  exact successor_product_not_rational_square n hn f (TreeQ.ofF_exact H)

private theorem square_clear_scale (w a m : QStar) (ha : a ≠ 𝟘)
    (h : w*w = m*(a*a)) : (w*inv a)*(w*inv a) = m := by
  rw [mul_mul_mul_comm w (inv a) w (inv a),h,mul_assoc,
      mul_mul_mul_comm a a (inv a) (inv a),
      mul_comm a (inv a),inv_mul_cancel' ha,one_mul,mul_one]

private theorem ratio_clear_polynomial (p c d x : QStar)
    (E : x*x*((p*p*p)*(p*p*p)*p*d) =
      (p+ -𝟙)*c*(((p+𝟙)*(p+𝟙)*(p+𝟙))*((p+𝟙)*(p+𝟙)*(p+𝟙)))) :
    let w := x*((p*p)*(p*p))*d
    let a := (p+𝟙)*(p+𝟙)*(p+𝟙)
    w*w = (p*(p+ -𝟙)*c*d)*(a*a) := by
  let P := PE.var TreeN.zero
  let C := PE.var TreeN.one
  let D := PE.var TreeN.two
  let X := PE.var (TreeN.succ TreeN.two)
  let I := PE.one
  let A := (P+I)*(P+I)*(P+I)
  let W := X*((P*P)*(P*P))*D
  have B : polyCheck (W*W) ((X*X*((P*P*P)*(P*P*P)*P*D))*(P*D)) = true := by
    decide +kernel
  have F : polyCheck (((P+ -I)*C*(A*A))*(P*D)) ((P*(P+ -I)*C*D)*(A*A)) = true := by
    decide +kernel
  dsimp only
  calc
    _ = (x*x*((p*p*p)*(p*p*p)*p*d))*(p*d) :=
      polyCheck_sound (lookup [p,c,d,x]) B
    _ = _ := by
      rw [E]
      exact polyCheck_sound (lookup [p,c,d,x]) F

theorem successor_weight_ratio_not_rational_square (n : TreeN)
    (hn : TreeN.PathLT TreeN.one n) (x : QStar) :
    let p : QStar := natCast n
    let c := coefficient p
    let d := coefficient (p+𝟙)
    x*x*((p*p*p)*(p*p*p)*p*d) ≠
      (p+ -𝟙)*c*(((p+𝟙)*(p+𝟙)*(p+𝟙))*((p+𝟙)*(p+𝟙)*(p+𝟙))) := by
  let p : QStar := natCast n
  let c := coefficient p
  let d := coefficient (p+𝟙)
  let w := x*((p*p)*(p*p))*d
  let a := (p+𝟙)*(p+𝟙)*(p+𝟙)
  change x*x*((p*p*p)*(p*p*p)*p*d) ≠ (p+ -𝟙)*c*(a*a)
  intro E
  have S : w*w = (p*(p+ -𝟙)*c*d)*(a*a) := ratio_clear_polynomial p c d x E
  have P : p+𝟙 ≠ 𝟘 := by
    change (natCast n : QStar) + 𝟙 ≠ 𝟘
    rw [← TOField.natCast_one, ← TOField.natCast_add, TreeN.add_one]
    exact TField.natCast_succ_ne_zero n
  have A : a ≠ 𝟘 := TField.mul_ne_zero' (TField.mul_ne_zero' P P) P
  have M := square_clear_scale w a (p*(p+ -𝟙)*c*d) A S
  apply successor_product_not_path_rational_square n hn (w*inv a)
  have co (t : TreeZ) : (TreeQ.ofZ (coefficient t) : QStar) = coefficient (TreeQ.ofZ t) := by
    unfold coefficient
    simp only [TreeQ.ofZ_add,TreeQ.ofZ_mul,TreeQ.ofZ_neg]
    rfl
  have J : (TreeQ.ofZ (product n) : QStar) = p*(p+ -𝟙)*c*d := by
    unfold product
    simp only [TreeQ.ofZ_mul,TreeQ.ofZ_add,TreeQ.ofZ_neg,co,← TreeQ.natCast_eq_ofZ]
    rfl
  rw [J]
  exact M

end LocalStar.Rootless.SuccessorProductObstruction
