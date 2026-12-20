import LocalStar.PolyIdentity
import TreeNumbers.PathIntegers
import TreeAnalysis.OrderedField
import LocalStar.NormalFormCompatibility

open CSR CRing LocalStar.PolyId
namespace LocalStar.Rootless.SuccessorFactorSeparation

section Ring
variable {K : Type} [CRing K]
local notation "O" => (𝟙 : K)
def three : K := (O+O)+O

def coefficient (x : K) : K := x*x*x + -x + O

def bezout (a b : K) : Prop := ∃ u v : K, a*u + b*v = O

private theorem product_identity_short (a b c u v s t : K) :
    a*(u*(a*s+c*t)+v*b*s)+(b*c)*(v*t) = (a*u+b*v)*(a*s+c*t) := by
    let A := PE.var TreeN.zero
    let B := PE.var TreeN.one
    let C := PE.var TreeN.two
    let U := PE.var (TreeN.succ TreeN.two)
    let V := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    let S := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
    let T := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
    have h : polyCheck (A*(U*(A*S+C*T)+V*B*S)+(B*C)*(V*T))
      ((A*U+B*V)*(A*S+C*T)) = true := by decide +kernel
    exact polyCheck_sound (lookup [a,b,c,u,v,s,t]) h

theorem bezout_symm {a b : K} (h : bezout a b) : bezout b a := by
    obtain ⟨u,v,e⟩ := h
    exact ⟨v,u,(add_comm _ _).trans e⟩

theorem bezout_mul {a b c : K} (h : bezout a b) (g : bezout a c) :
    bezout a (b*c) := by
    obtain ⟨u,v,hu⟩ := h
    obtain ⟨s,t,hs⟩ := g
    refine ⟨u*(a*s+c*t)+v*b*s,v*t,?_⟩
    rw [product_identity_short, hu, hs, one_mul]

private theorem diff_polynomial (p : K) :
    coefficient (p+O) + -coefficient p = three*p*(p+O) := by
    let P : PE := PE.var TreeN.zero
    let I : PE := PE.one
    let Q := P+I
    have H : polyCheck (Q*Q*Q + -Q + I + -(P*P*P + -P + I))
      (((I+I)+I)*P*(P+I)) = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) H

private theorem factor_polynomial (p : K) :
    coefficient p + -O = (p+ -O)*p*(p+O) := by
    let P : PE := PE.var TreeN.zero
    let I : PE := PE.one
    have H : polyCheck (P*P*P + -P + I + -I) ((P+ -I)*P*(P+I)) = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) H

private theorem split_difference (a b : K) : (a + -b) + b = a := by
    rw [add_assoc, neg_add_cancel, add_zero]

private theorem separation_identity (c d u : K) :
    c*((O+O) + -c + -u) + d*u =
      O + ((d + -c)*u + -((c + -O)*(c + -O))) := by
    let C := PE.var TreeN.zero
    let D := PE.var TreeN.one
    let U := PE.var TreeN.two
    let I := PE.one
    have H : polyCheck (C*((I+I) + -C + -U)+D*U)
      (I+((D+ -C)*U + -((C+ -I)*(C+ -I)))) = true := by decide +kernel
    exact polyCheck_sound (lookup [c,d,u]) H

private theorem separation_product (p t : K) :
    (three*p*(p+O))*((p+ -O)*t) = (three*t)*((p+ -O)*p*(p+O)) := by
    simp only [mul_assoc, mul_comm, mul_left_comm]

theorem consecutive_coefficients (p t : K) (h : coefficient p + -O = three*t) :
    bezout (coefficient p) (coefficient (p+O)) := by
    let c := coefficient p
    let d := coefficient (p+O)
    let u := (p+ -O)*t
    have hprod : (d+ -c)*u = (c+ -O)*(c+ -O) := by
        unfold c d u
        calc
            _ = (three*p*(p+O))*((p+ -O)*t) := by rw [diff_polynomial]
            _ = (three*t)*((p+ -O)*p*(p+O)) := separation_product p t
            _ = _ := by rw [← h, ← factor_polynomial]
    refine ⟨(O+O) + -c + -u,u,?_⟩
    rw [separation_identity, hprod, add_neg_cancel, add_zero]

private theorem coefficient_left_factor (p : K) :
    coefficient p * O + (p+ -O)*(-(p*(p+O))) = O := by
    let P : PE := PE.var TreeN.zero
    let I : PE := PE.one
    have h : polyCheck ((P*P*P + -P + I)*I + (P+ -I)*(-(P*(P+I)))) I = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) h

private theorem coefficient_mid_factor (p : K) :
    coefficient p * O + p*(-((p+ -O)*(p+O))) = O := by
    let P : PE := PE.var TreeN.zero
    let I : PE := PE.one
    have h : polyCheck ((P*P*P + -P + I)*I + P*(-((P+ -I)*(P+I)))) I = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) h

private theorem coefficient_next_mid_factor (p : K) :
    coefficient (p+O)*O + p*(-((p+O)*((p+O)+O))) = O := by
    let P : PE := PE.var TreeN.zero
    let I : PE := PE.one
    let Q := P+I
    have h : polyCheck ((Q*Q*Q + -Q + I)*I + P*(-(Q*(Q+I)))) I = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) h

private theorem consecutive_arity_identity (p : K) : p*O+(p+ -O)*(-O) = O := by
    let P : PE := PE.var TreeN.zero
    let I : PE := PE.one
    have h : polyCheck (P*I+(P+ -I)*(-I)) I = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) h

theorem isolate_arity (p : K) :
    bezout p ((p+ -O)*coefficient p*coefficient (p+O)) := by
    have h₀ : bezout p (p+ -O) := ⟨_,_,consecutive_arity_identity p⟩
    have h₁ : bezout p (coefficient p) := bezout_symm ⟨_,_,coefficient_mid_factor p⟩
    have h₂ : bezout p (coefficient (p+O)) := bezout_symm ⟨_,_,coefficient_next_mid_factor p⟩
    exact bezout_mul (bezout_mul h₀ h₁) h₂

theorem isolate_coefficient (p t : K) (h : coefficient p + -O = three*t) :
    bezout (coefficient p) (p*(p+ -O)*coefficient (p+O)) :=
    bezout_mul (bezout_mul ⟨_,_,coefficient_mid_factor p⟩ ⟨_,_,coefficient_left_factor p⟩)
       (consecutive_coefficients p t h)

end Ring

private theorem step_three (p t : TreeZ)
    (h : coefficient p + -𝟙 = three*t) :
    coefficient (p+𝟙) + -𝟙 = three*(t+p*(p+𝟙)) := by
    calc
        _ = (coefficient (p+𝟙) + -coefficient p) + (coefficient p + -𝟙) :=
          (sub_add_sub _ _ _).symm
        _ = _ := by
            rw [diff_polynomial, h, mul_assoc, add_comm (three*(p*(p+𝟙))) (three*t), left_distrib three t (p*(p+𝟙))]

theorem coefficient_mod_three (n : TreeN) :
    ∃ t : TreeZ, coefficient (TreeZ.ofN n) + -𝟙 = three*t := by
    induction n with
    | nil =>
        refine ⟨𝟘, ?_⟩
        change coefficient (𝟘 : TreeZ) + -𝟙 = three*𝟘
        unfold coefficient
        rw [zero_mul, zero_mul, neg_zero, add_zero, zero_add, add_neg_cancel, mul_zero]
    | cons c n ih =>
        cases c
        obtain ⟨t,h⟩ := ih
        refine ⟨t+TreeZ.ofN n*(TreeZ.ofN n+𝟙),?_⟩
        change coefficient (TreeZ.ofN (TreeN.succ n)) + -𝟙 = _
        rw [← TreeN.add_one, TreeZ.ofN_add, TreeZ.ofN_one]
        exact step_three _ _ h

theorem isolate_path_coefficient (n : TreeN) :
    let p := TreeZ.ofN n
    bezout (coefficient p) (p*(p+ -𝟙)*coefficient (p+𝟙)) := by
    obtain ⟨t,h⟩ := coefficient_mod_three n
    exact isolate_coefficient _ t h

theorem coprime_abs_of_bezout {a b : TreeZ} (h : bezout a b) :
    LocalStar.RatNF.CoprimeN (TreeZ.absN a) (TreeZ.absN b) := by
    intro d da db
    obtain ⟨u,v,e⟩ := h
    have dpos : TreeN.PathLT TreeN.zero d := by
        cases d with
        | nil =>
            obtain ⟨k,hk⟩ := da
            obtain ⟨l,hl⟩ := db
            change TreeZ.absN a = k * TreeN.zero at hk
            change TreeZ.absN b = l * TreeN.zero at hl
            rw [TreeN.mul_zero] at hk hl
            have ha : a = 𝟘 := by
                by_cases ne : a = 𝟘
                · exact ne
                · have hp := TreeZ.absN_pos ne
                  rw [hk] at hp
                  exact False.elim (TreeN.lt_irrefl _ hp)
            have hb : b = 𝟘 := by
                by_cases ne : b = 𝟘
                · exact ne
                · have hp := TreeZ.absN_pos ne
                  rw [hl] at hp
                  exact False.elim (TreeN.lt_irrefl _ hp)
            rw [ha,hb,zero_mul,zero_mul,zero_add] at e
            exact False.elim (TreeZ.ofN_ne_zero (TreeN.zero_lt_succ TreeN.zero) e.symm)
        | cons c d =>
            cases c
            exact TreeN.zero_lt_succ d
    let x := LocalStar.RatNF.quotZ a d
    let y := LocalStar.RatNF.quotZ b d
    have hx : x * TreeZ.ofN d = a := LocalStar.RatNF.quotZ_mul_of_dvd dpos da
    have hy : y * TreeZ.ofN d = b := LocalStar.RatNF.quotZ_mul_of_dvd dpos db
    have hu : (x*u+y*v)*TreeZ.ofN d = 𝟙 := by
        rw [right_distrib, mul_right_comm, mul_right_comm y v, hx, hy]
        exact e
    have hh := congrArg TreeZ.absN hu
    rw [LocalStar.RatNF.absN_mul_ofN, ← TreeZ.ofN_one, TreeZ.absN_ofN, TreeN.mul_comm] at hh
    have hn : TreeN.PathLT TreeN.zero (TreeZ.absN (x*u+y*v)) := by
        apply TreeN.pos_of_ne_zero
        intro hz
        rw [hz,TreeN.mul_zero] at hh
        exact TreeN.succ_ne_zero TreeN.zero hh.symm
    have bnd := LocalStar.RatNF.le_mul_pos d hn
    rw [hh] at bnd
    exact TreeN.le_antisymm bnd (TreeN.succ_le_of_lt dpos)

theorem path_factor_separation_coprime (n : TreeN) :
    let p := TreeZ.ofN n
    let c := coefficient p
    let d := coefficient (p+𝟙)
    LocalStar.RatNF.CoprimeN (TreeZ.absN p) (TreeZ.absN ((p+ -𝟙)*c*d)) ∧
    LocalStar.RatNF.CoprimeN (TreeZ.absN c) (TreeZ.absN (p*(p+ -𝟙)*d)) :=
    ⟨coprime_abs_of_bezout (isolate_arity _), coprime_abs_of_bezout (isolate_path_coefficient n)⟩

end LocalStar.Rootless.SuccessorFactorSeparation
