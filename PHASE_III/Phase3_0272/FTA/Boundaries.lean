import Phase3_0272.FTA.Quadratic

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.WordPolar

theorem witnessed (a b c : R) (h : ApartW a) :
        let u := rinv a h
        ∀ z, eval₂ (real a) (real b) (real c) z =
            real a*((z + -first a b c u)*(z + -second a b c u)) :=
    (quadratic a b c _ (TreeR.mul_rinv a h)).2.2.2.2

theorem zero_sqrt : r84C_sqrtR (𝟘:R) = 𝟘 :=
    (r84C_sqrtR_unique 𝟘 𝟘 (TreeR.le_refl _) (TreeR.le_refl _) (zero_mul 𝟘)).symm

theorem positive_of_nonneg {d : R} (h : 𝟘 ≤ d) : positive d = d := by
    rw [positive,SComplex.absR_of_nonneg h,left_distrib,← right_distrib,
        show half+half=𝟙 from r87C_half_add,one_mul]

theorem positive_of_nonpos {d : R} (h : d ≤ 𝟘) : positive d = 𝟘 := by
    have h' := TreeR.neg_le_neg h
    rw [neg_zero] at h'
    rw [positive,← SComplex.absR_neg,SComplex.absR_of_nonneg h',add_neg_cancel,mul_zero]

theorem root_nonneg {d : R} (h : 𝟘 ≤ d) : root d = real (r84C_sqrtR d) := by
    have h' := TreeR.neg_le_neg h
    rw [neg_zero] at h'
    rw [positive_formula,positive_of_nonneg h,positive_of_nonpos h',zero_sqrt]
    rfl

theorem root_nonpos {d : R} (h : d ≤ 𝟘) : root d = (𝟘,r84C_sqrtR (-d)) := by
    have h' := TreeR.neg_le_neg h
    rw [neg_zero] at h'
    rw [positive_formula,positive_of_nonpos h,positive_of_nonneg h',zero_sqrt]

theorem double_iff (a b c u : R) (ha : a*u = 𝟙) :
        first a b c u = second a b c u ↔ disc a b c = 𝟘 := by
    constructor
    · intro he
      let w := root (disc a b c)
      let t := real (u*half)
      let k := real a + real a
      have ht : t*k = 𝟙 := (mul_comm t k).trans (double_inv ha)
      have h : (-real b + w)*t*k = (-real b + -w)*t*k :=
          congrArg (fun z : C => z*k) he
      rw [mul_assoc,mul_assoc,ht,mul_one,mul_one] at h
      have hw : w = -w := add_left_cancel h
      have hz : w = 𝟘 := Prod.ext (r166Real_eq_neg_zero w.1 (congrArg Prod.fst hw))
          (r166Real_eq_neg_zero w.2 (congrArg Prod.snd hw))
      have hs : w*w = real (disc a b c) := real_square _
      rw [hz,zero_mul] at hs
      exact congrArg Prod.fst hs.symm
    · intro he
      unfold first second plusRoot minusRoot
      rw [he,root_nonneg (TreeR.le_refl _),zero_sqrt,show real 𝟘 = 𝟘 from rfl,neg_zero]

theorem root_is_real_iff (d : R) : (root d).2 = 𝟘 ↔ 𝟘 ≤ d := by
    constructor
    · intro he
      have h : (root d).1*(root d).1 + -((root d).2*(root d).2) = d :=
          congrArg Prod.fst (real_square d)
      rw [he,zero_mul,neg_zero,add_zero] at h
      exact h ▸ omegaReal_square_nonneg (root d).1
    · intro h
      rw [root_nonneg h]
      rfl

theorem completed (a b c x : R) :
        ((a+a)*x+b)*((a+a)*x+b) = disc a b c + (a+a)*(eval₂ a b c x + eval₂ a b c x) := by
    unfold disc eval₂
    let A := PE.var TreeN.zero
    let B := PE.var TreeN.one
    let C₀ := PE.var (TreeN.succ TreeN.one)
    let X := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    let P := (A*X+B)*X+C₀
    exact polyCheck_sound (lookup [a,b,c,x]) (show polyCheck
        (((A+A)*X+B)*((A+A)*X+B)) (B*B + -((A+A)*(C₀+C₀)) + (A+A)*(P+P)) = true
        from by decide +kernel)

theorem real_eval (a b c x : R) :
        real (eval₂ a b c x) = eval₂ (real a) (real b) (real c) (real x) := by
    unfold eval₂
    rw [real_add,real_mul,real_add,real_mul]

theorem real_root_iff (a b c u : R) (ha : a*u = 𝟙) :
        (∃ x : R, eval₂ a b c x = 𝟘) ↔ 𝟘 ≤ disc a b c := by
    constructor
    · rintro ⟨x,hx⟩
      have h := completed a b c x
      rw [hx,add_zero,mul_zero,add_zero] at h
      rw [← h]
      exact omegaReal_square_nonneg _
    · intro hd
      let x := (-b + r84C_sqrtR (disc a b c))*(u*half)
      have hh : real x = first a b c u := by
          unfold x first plusRoot
          rw [real_mul,real_add,real_neg,root_nonneg hd]
      have hp := (quadratic a b c u ha).2.2.1
      rw [← hh,← real_eval] at hp
      exact ⟨x,congrArg Prod.fst hp⟩

theorem conj_real (d : R) : r173RotationInv (real d) = real d := by
    change (d,-(𝟘:R)) = (d,(𝟘:R))
    rw [neg_zero]

theorem conj_add (z y : C) :
        r173RotationInv (z+y) = r173RotationInv z + r173RotationInv y := by
    exact Prod.ext rfl (neg_add z.2 y.2)

theorem conj_mul (z y : C) :
        r173RotationInv (z*y) = r173RotationInv z * r173RotationInv y := by
    change (z.1*y.1 + -(z.2*y.2), -(z.2*y.1 + z.1*y.2)) =
        (z.1*y.1 + -((-z.2)*(-y.2)),(-z.2)*y.1+z.1*(-y.2))
    rw [neg_mul_neg,neg_mul,mul_neg,neg_add]

theorem conj_minus (z : C) : r173RotationInv (-z) = -r173RotationInv z := rfl

theorem conj_eval (a b c : R) (z : C) :
        r173RotationInv (eval₂ (real a) (real b) (real c) z) =
        eval₂ (real a) (real b) (real c) (r173RotationInv z) := by
    unfold eval₂
    rw [conj_add,conj_mul,conj_add,conj_mul,conj_real,conj_real,conj_real]

theorem signed_pair (a b c u : R) (hd : disc a b c ≤ 𝟘) :
        r173RotationInv (first a b c u) = second a b c u := by
    unfold first second plusRoot minusRoot
    rw [conj_mul,conj_add,conj_minus,conj_real,conj_real,root_nonpos hd]
    have h (x : R) : r173RotationInv (𝟘,x) = -((𝟘,x) : C) := by
        change ((𝟘:R),-x) = (-(𝟘:R),-x)
        rw [neg_zero]
    rw [h]

theorem fixed_pair (a b c u : R) (hd : 𝟘 ≤ disc a b c) :
        r173RotationInv (first a b c u) = first a b c u ∧
        r173RotationInv (second a b c u) = second a b c u := by
    unfold first second plusRoot minusRoot
    rw [conj_mul,conj_add,conj_minus,conj_real,conj_real,root_nonneg hd,conj_real,
        conj_mul,conj_add,conj_minus,conj_minus,conj_real,conj_real,conj_real]
    exact ⟨rfl,rfl⟩

end CNNA.WordPolar
