import LocalStar.PolyIdentity
import LocalStar.NormalFormCompatibility

open CSR CRing TreeZ LocalStar.RatNF LocalStar.PolyId

namespace LocalStar.Rootless.SuccessorSquareDescent

def UnitCombination (a b : TreeZ) : Prop :=
  ∃ u v : TreeZ, a*u + b*v = 𝟙

private theorem combination_swap {a b : TreeZ} (h : UnitCombination a b) :
    UnitCombination b a := by
  obtain ⟨u,v,E⟩ := h
  exact ⟨v,u,(add_comm _ _).trans E⟩

private theorem combination_add_identity (a r u v : TreeZ) :
    a*(u + -v)+(a+r)*v = a*u+r*v := by
  let A := PE.var TreeN.zero
  let R := PE.var TreeN.one
  let U := PE.var TreeN.two
  let V := PE.var (TreeN.succ TreeN.two)
  have h : polyCheck (A*(U + -V)+(A+R)*V) (A*U+R*V) = true := by decide +kernel
  exact polyCheck_sound (lookup [a,r,u,v]) h

private theorem combination_add {a r : TreeN} (h : UnitCombination (ofN a) (ofN r)) :
    UnitCombination (ofN a) (ofN (a+r)) := by
  obtain ⟨u,v,E⟩ := h
  refine ⟨u + -v,v,?_⟩
  rw [ofN_add, combination_add_identity, E]

private theorem coprime_swap {a b : TreeN} (h : CoprimeN a b) : CoprimeN b a :=
  fun d hb ha => h d ha hb

private theorem coprime_drop {a r : TreeN} (h : CoprimeN a (a+r)) :
    CoprimeN a r := by
  intro d ha hr
  apply h d ha
  obtain ⟨x,ex⟩ := ha
  obtain ⟨y,ey⟩ := hr
  refine ⟨x+y,?_⟩
  rw [ex,ey,TreeN.right_distrib]

private theorem zero_left_combination {b : TreeN} (h : CoprimeN TreeN.zero b) :
    UnitCombination (ofN TreeN.zero) (ofN b) := by
  have E := h b (dvdN_zero b) (dvdN_refl b)
  rw [E]
  refine ⟨𝟘,𝟙,?_⟩
  rw [mul_zero,zero_add,mul_one]
  rfl

private theorem sum_drop {a r : TreeN} (ha : a ≠ TreeN.zero) :
    TreeN.PathLT (a+r) (a+(a+r)) := by
  rw [TreeN.add_comm a (a+r)]
  exact TreeN.lt_add_of_pos (TreeN.pos_of_ne_zero ha)

private theorem bounded_combination (n : TreeN) :
    ∀ a b : TreeN, TreeN.PathLE (a+b) n → CoprimeN a b →
      UnitCombination (ofN a) (ofN b) := by
  induction n with
  | nil =>
      intro a b hab hc
      have E : a = TreeN.zero := le_zero_eq (TreeN.le_trans (TreeN.le_add a b) hab)
      subst a
      exact zero_left_combination hc
  | cons c n ih =>
      intro a b hab hc
      by_cases ha : a = TreeN.zero
      · subst a
        exact zero_left_combination hc
      by_cases hb : b = TreeN.zero
      · subst b
        exact combination_swap (zero_left_combination (coprime_swap hc))
      rw [cons_eq_succ] at hab
      rcases TreeN.lt_or_eq_or_gt a b with h | h | h
      · obtain ⟨r,er⟩ := TreeN.exists_of_lt h
        subst b
        exact combination_add (ih a (TreeN.succ r)
          (TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le (sum_drop ha) hab)) (coprime_drop hc))
      · subst b
        have E := hc a (dvdN_refl a) (dvdN_refl a)
        subst a
        refine ⟨𝟙,𝟘,?_⟩
        rw [mul_zero,add_zero,mul_one]
        rfl
      · obtain ⟨r,er⟩ := TreeN.exists_of_lt h
        subst a
        rw [TreeN.add_comm (b+TreeN.succ r) b] at hab
        exact combination_swap (combination_add (ih b (TreeN.succ r)
          (TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le (sum_drop hb) hab))
          (coprime_drop (coprime_swap hc))))

theorem coprime_path_unit_combination {a b : TreeN} (h : CoprimeN a b) :
    UnitCombination (ofN a) (ofN b) :=
  bounded_combination (a+b) a b (TreeN.le_refl _) h

private theorem signed_unit_combination {a : TreeZ} {b : TreeN}
    (h : CoprimeN (absN a) b) : UnitCombination a (ofN b) := by
  cases sign a with
  | zero E =>
    rw [E] at h ⊢
    exact zero_left_combination h
  | pos n E =>
    rw [E,absN_ofN] at h
    rw [E]
    exact coprime_path_unit_combination h
  | neg n E =>
    rw [E,absN_neg,absN_ofN] at h
    obtain ⟨u,v,F⟩ := coprime_path_unit_combination h
    refine ⟨-u,v,?_⟩
    rw [E, neg_mul, mul_neg, neg_neg, F]

private theorem weighted_square_identity (a b k u v : TreeZ) (h : a*a = k*(b*b)) :
    b*(k*b*(u*u)+a*u*v+a*u*v+b*(v*v)) = (a*u+b*v)*(a*u+b*v) := by
  let A := PE.var TreeN.zero
  let B := PE.var TreeN.one
  let U := PE.var TreeN.two
  let V := PE.var (TreeN.succ TreeN.two)
  have H : polyCheck ((A*A)*(U*U)+B*(A*U*V+A*U*V+B*(V*V)))
    ((A*U+B*V)*(A*U+B*V)) = true := by decide +kernel
  have E : (a*a)*(u*u)+b*(a*u*v+a*u*v+b*(v*v)) = (a*u+b*v)*(a*u+b*v) :=
    polyCheck_sound (lookup [a,b,u,v]) H
  rw [h] at E
  let K := PE.var (TreeN.succ (TreeN.succ TreeN.two))
  have J : polyCheck (B*(K*B*(U*U)+A*U*V+A*U*V+B*(V*V)))
      ((K*(B*B))*(U*U)+B*(A*U*V+A*U*V+B*(V*V))) = true := by decide +kernel
  exact (polyCheck_sound (lookup [a,b,u,v,k]) J).trans E

theorem reduced_integral_square_denominator_one (f : Frac) (k : TreeZ)
    (hf : IsNF f)
    (hs : Frac.Eqv (Frac.mul f f) ⟨k,TreeN.one,TreeN.zero_lt_succ TreeN.zero⟩) :
    f.den = TreeN.one := by
  have S : f.num*f.num = k*(ofN f.den * ofN f.den) := by
    change (f.num*f.num) * ofN TreeN.one = k * ofN (f.den*f.den) at hs
    rw [ofN_mul] at hs
    change (f.num*f.num) * (𝟙 : TreeZ) = _ at hs
    rw [mul_one] at hs
    exact hs
  obtain ⟨u,v,B⟩ := signed_unit_combination (coprime_of_isNF hf)
  let d := ofN f.den
  let w := k*d*(u*u)+f.num*u*v+f.num*u*v+d*(v*v)
  have T : d*w = (𝟙 : TreeZ) := by
    have H := weighted_square_identity f.num d k u v S
    rw [B, one_mul] at H
    exact H
  rw [mul_comm] at T
  have U := congrArg absN T
  rw [absN_mul_ofN] at U
  change absN w * f.den = absN (ofN TreeN.one) at U
  rw [absN_ofN] at U
  have V : absN w ≠ TreeN.zero := by
    intro E
    rw [E, TreeN.zero_mul] at U
    exact TreeN.ne_zero_of_pos (TreeN.zero_lt_succ TreeN.zero) U.symm
  have H := le_mul_pos f.den (TreeN.pos_of_ne_zero V)
  rw [TreeN.mul_comm f.den, U] at H
  exact TreeN.le_antisymm H (TreeN.succ_le_of_lt f.pos)

theorem integral_value_with_rational_square_has_integral_square_root (f : Frac) (k : TreeZ)
    (hs : Frac.Eqv (Frac.mul f f) ⟨k,TreeN.one,TreeN.zero_lt_succ TreeN.zero⟩) :
    ∃ z : TreeZ, z*z = k := by
  have H : Frac.Eqv (Frac.mul (nf f) (nf f)) (Frac.mul f f) :=
    Frac.mul_resp (nf_eqv f) (nf_eqv f)
  have E := Frac.eqv_trans H hs
  have D := reduced_integral_square_denominator_one (nf f) k (nf_idem f) E
  refine ⟨(nf f).num,?_⟩
  change ((nf f).num * (nf f).num) * ofN TreeN.one = k * ofN ((nf f).den * (nf f).den) at E
  rw [D,TreeN.mul_one] at E
  change ((nf f).num * (nf f).num) * (𝟙 : TreeZ) = k * (𝟙 : TreeZ) at E
  rw [mul_one,mul_one] at E
  exact E

private theorem factor_multiple (u v g b : TreeN) (hc : CoprimeN u v)
    (h : g*(v*v) = u*b) : DvdN u g := by
  obtain ⟨x,y,E⟩ := coprime_path_unit_combination hc
  let A := ofN u
  let B := ofN v
  let G := ofN g
  let C := ofN b
  have K : G*(B*B) = A*C := by
    change ofN g * (ofN v * ofN v) = ofN u * ofN b
    rw [← ofN_mul, ← ofN_mul, ← ofN_mul, h]
  let a := PE.var TreeN.zero
  let d := PE.var TreeN.one
  let e := PE.var TreeN.two
  let m := PE.var (TreeN.succ TreeN.two)
  let n := PE.var (TreeN.succ (TreeN.succ TreeN.two))
  let c := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
  have P : polyCheck (e*((a*m+d*n)*(a*m+d*n)))
    (a*(e*a*(m*m)+e*d*m*n+e*d*m*n)+(e*(d*d))*(n*n)) = true := by decide +kernel
  have Q : polyCheck (a*(e*a*(m*m)+e*d*m*n+e*d*m*n)+(a*c)*(n*n))
    (a*(e*a*(m*m)+e*d*m*n+e*d*m*n+c*(n*n))) = true := by decide +kernel
  have J : G*((A*x+B*y)*(A*x+B*y)) =
      A*(G*A*(x*x)+G*B*x*y+G*B*x*y)+(G*(B*B))*(y*y) :=
    polyCheck_sound (lookup [A,B,G,x,y,C]) P
  change A*x+B*y = 𝟙 at E
  rw [E,one_mul,mul_one,K] at J
  have W : A*(G*A*(x*x)+G*B*x*y+G*B*x*y)+A*C*(y*y) =
      A*(G*A*(x*x)+G*B*x*y+G*B*x*y+C*(y*y)) :=
    polyCheck_sound (lookup [A,B,G,x,y,C]) Q
  let s := G*A*(x*x)+G*B*x*y+G*B*x*y+C*(y*y)
  have L : ofN g = s*ofN u := J.trans (W.trans (mul_comm A s))
  have M := congrArg absN L
  rw [absN_ofN,absN_mul_ofN] at M
  exact ⟨absN s,M⟩

theorem coprime_path_factors_of_square (a b r : TreeN)
    (ha : TreeN.PathLT TreeN.zero a) (hr : TreeN.PathLT TreeN.zero r)
    (hc : CoprimeN a b) (hs : r*r = a*b) :
    ∃ u v : TreeN, a = u*u ∧ b = v*v := by
  let f : Frac := ⟨ofN a,r,hr⟩
  let u := absN (nf f).num
  let v := (nf f).den
  obtain ⟨g,E⟩ := nfDen_dvd (adm_den f)
  change r = g*v at E
  have hv : TreeN.PathLT TreeN.zero v := nf_den_pos f
  have hg : TreeN.PathLT TreeN.zero g := by
    apply TreeN.pos_of_ne_zero
    intro e
    rw [e,TreeN.zero_mul] at E
    exact TreeN.ne_zero_of_pos hr E
  have B := nf_eqv f
  change (nf f).num * ofN r = ofN a * ofN v at B
  rw [E,ofN_mul,← mul_assoc] at B
  have A : (nf f).num * ofN g = ofN a :=
    TreeZ.mul_right_cancel (ofN_ne_zero hv) B
  have F : a = u*g := by
    have H := congrArg absN A
    rw [absN_mul_ofN,absN_ofN] at H
    exact H.symm
  have HU : TreeN.PathLT TreeN.zero u := by
    apply TreeN.pos_of_ne_zero
    intro z
    rw [z,TreeN.zero_mul] at F
    exact TreeN.ne_zero_of_pos ha F
  have D : g*(v*v) = u*b := by
    apply TreeN.mul_left_cancel hg
    calc
      g*(g*(v*v)) = (g*v)*(g*v) := by
        rw [TreeN.mul_assoc g v (g*v), ← TreeN.mul_assoc v g v, TreeN.mul_comm v g,
            TreeN.mul_assoc g v v]
      _ = (u*g)*b := by rw [← E, hs, F]
      _ = g*(u*b) := by rw [TreeN.mul_comm u g,TreeN.mul_assoc]
  have C : CoprimeN u v := coprime_of_isNF (nf_idem f)
  obtain ⟨j,J⟩ := factor_multiple u v g b C D
  have FA : a = (u*u)*j := by
    rw [F,J,TreeN.mul_comm j u,← TreeN.mul_assoc]
  have FB : b = (v*v)*j := by
    apply TreeN.mul_left_cancel HU
    calc
      u*b = g*(v*v) := D.symm
      _ = u*((v*v)*j) := by
        rw [J,TreeN.mul_comm j u,TreeN.mul_assoc,TreeN.mul_comm j (v*v)]
  have Hj := hc j ⟨u*u,FA⟩ ⟨v*v,FB⟩
  rw [Hj,TreeN.mul_one] at FA FB
  exact ⟨u,v,FA,FB⟩

end LocalStar.Rootless.SuccessorSquareDescent
