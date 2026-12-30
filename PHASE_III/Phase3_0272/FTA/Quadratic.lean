import ConsolidatedR87.MetricComplexRoot
import Phase3_0009.ComplexModule

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.WordPolar

abbrev R := TreeR QStar
abbrev C := r173RotationCoord

def real (a : R) : C := (a,𝟘)
def minus (z : C) : C := (-z.1,-z.2)

@[instance_reducible] def coordRing : CRing C where
    add := p3iComplexAdd
    mul := r173RotationMul
    zero := (𝟘,𝟘)
    one := r173RotationOne
    neg := minus
    add_assoc := by
        intro a b c
        apply Prod.ext
        · exact CSR.add_assoc a.1 b.1 c.1
        · exact CSR.add_assoc a.2 b.2 c.2
    add_comm := by
        intro a b
        apply Prod.ext
        · exact CSR.add_comm a.1 b.1
        · exact CSR.add_comm a.2 b.2
    zero_add := by
        intro a
        exact Prod.ext (CSR.zero_add a.1) (CSR.zero_add a.2)
    neg_add_cancel := by
        intro a
        exact Prod.ext (CRing.neg_add_cancel a.1) (CRing.neg_add_cancel a.2)
    mul_assoc := r173Rotation_mul_assoc
    mul_comm := r173Rotation_mul_comm
    one_mul := by
        intro a
        exact (r173Rotation_mul_comm _ a).trans (r173Rotation_mul_one a)
    zero_mul := by
        intro a
        change ((𝟘:R)*a.1 + -(𝟘*a.2), (𝟘:R)*a.1 + 𝟘*a.2) = ((𝟘:R),(𝟘:R))
        rw [zero_mul,zero_mul,neg_zero,add_zero]
    left_distrib := p3i_complex_mul_add_right

scoped instance coordCRing : CRing C := coordRing

theorem real_add (a b : R) : real (a+b) = real a + real b := by
    change (a+b,(𝟘:R)) = (a+b,(𝟘:R)+𝟘)
    rw [add_zero]

theorem real_neg (a : R) : real (-a) = -real a := by
    change (-a,(𝟘:R)) = (-a,-(𝟘:R))
    rw [neg_zero]

theorem real_mul (a b : R) : real (a*b) = real a * real b := by
    change (a*b,(𝟘:R)) = (a*b + -((𝟘:R)*𝟘),(𝟘:R)*b + a*𝟘)
    rw [zero_mul,neg_zero,add_zero,zero_mul,mul_zero,add_zero]

def half : R := ofQ (eps (K := QStar) TreeN.one)
def positive (d : R) : R := half * (d + SComplex.absR d)
def root (d : R) : C := r86D_upperCandidate (real d)

theorem real_square (d : R) : root d * root d = real d :=
    r87C_upper_root (real d) (TreeR.le_refl 𝟘)

theorem real_modulus (d : R) : r86D_complexModulus (real d) = SComplex.absR d := by
    change r84C_sqrtR (d*d + (𝟘:R)*𝟘) = SComplex.absR d
    rw [zero_mul,add_zero,r85D_sqrt_square_absR]

theorem positive_formula (d : R) :
        root d = (r84C_sqrtR (positive d),r84C_sqrtR (positive (-d))) := by
    unfold root r86D_upperCandidate
    rw [real_modulus]
    change (r84C_sqrtR ((SComplex.absR d + d)*half),
        r84C_sqrtR ((SComplex.absR d + -d)*half)) = _
    unfold positive
    rw [SComplex.absR_neg, mul_comm half, mul_comm half,
        add_comm d (SComplex.absR d),add_comm (-d) (SComplex.absR d)]

section General
variable {A : Type} [CRing A]

def disc (a b c : A) : A := b*b + -((a+a)*(c+c))
def plusRoot (b w t : A) : A := (-b+w)*t
def minusRoot (b w t : A) : A := (-b+ -w)*t
def eval₂ (a b c z : A) : A := (a*z+b)*z+c

theorem vieta (a b c w t : A) (ht : (a+a)*t = 𝟙) (hw : w*w = disc a b c) :
        a*(plusRoot b w t + minusRoot b w t) = -b ∧
        a*(plusRoot b w t * minusRoot b w t) = c := by
    have hu : a*(t+t) = 𝟙 := by rw [left_distrib,← right_distrib,ht]
    have hv : a*(c+c)*t = c := by
        rw [left_distrib,← right_distrib,mul_right_comm,ht,one_mul]
    unfold plusRoot minusRoot
    constructor
    · rw [← right_distrib,add_add_add_comm,add_neg_cancel,add_zero,
          right_distrib,← left_distrib,mul_left_comm,hu,mul_one]
    · rw [mul_mul_mul_comm,r87C_idDiff,neg_mul_neg,hw,disc,neg_add,neg_neg,
          ← add_assoc,add_neg_cancel,zero_add,← mul_assoc,← mul_assoc,
          mul_left_comm a (a+a),mul_right_comm (a+a),ht,one_mul]
      exact hv

theorem expand (r s z : A) :
        (z + -r)*(z + -s) = (z + -(r+s))*z + r*s := by
    exact polyCheck_sound (lookup [r,s,z]) (show polyCheck
        ((r87C_X2 + -r87C_X0)*(r87C_X2 + -r87C_X1))
        ((r87C_X2 + -(r87C_X0+r87C_X1))*r87C_X2 + r87C_X0*r87C_X1) = true
        from by decide +kernel)

theorem factor_core (a b c w t : A) (ht : (a+a)*t = 𝟙) (hw : w*w = disc a b c) (z : A) :
        eval₂ a b c z = a*((z + -plusRoot b w t)*(z + -minusRoot b w t)) := by
    obtain ⟨hs,hp⟩ := vieta a b c w t ht hw
    rw [expand,left_distrib,← mul_assoc,left_distrib,mul_neg,hs,neg_neg,hp]
    rfl

theorem root_pair (a b c w t : A) (ht : (a+a)*t = 𝟙) (hw : w*w = disc a b c) :
        eval₂ a b c (plusRoot b w t) = 𝟘 ∧ eval₂ a b c (minusRoot b w t) = 𝟘 := by
    constructor
    · rw [factor_core a b c w t ht hw,add_neg_cancel,zero_mul,mul_zero]
    · rw [factor_core a b c w t ht hw,add_neg_cancel,mul_zero,mul_zero]
end General

theorem embedded_disc (a b c : R) :
        real (disc a b c) = disc (real a) (real b) (real c) := by
    unfold disc
    rw [real_add,real_mul,real_neg,real_mul,real_add,real_add]

theorem double_inv {a u : R} (ha : a*u = 𝟙) :
        (real a + real a)*real (u*half) = 𝟙 := by
    rw [← real_add,← real_mul,right_distrib,← mul_assoc,ha,one_mul]
    rw [show half+half=𝟙 from r87C_half_add]
    rfl

def first (a b c u : R) : C := plusRoot (real b) (root (disc a b c)) (real (u*half))
def second (a b c u : R) : C := minusRoot (real b) (root (disc a b c)) (real (u*half))

theorem quadratic (a b c u : R) (ha : a*u=𝟙) :
        let r := first a b c u
        let s := second a b c u
        let f := eval₂ (real a) (real b) (real c)
        real a*(r+s) = -real b ∧ real a*(r*s) = real c ∧
        f r = 𝟘 ∧ f s = 𝟘 ∧ ∀ z, f z = real a*((z + -r)*(z + -s)) := by
    have hw := (real_square (disc a b c)).trans (embedded_disc a b c)
    have ht := double_inv ha
    obtain ⟨hs,hp⟩ := vieta _ _ _ _ _ ht hw
    obtain ⟨h₁,h₂⟩ := root_pair _ _ _ _ _ ht hw
    exact ⟨hs,hp,h₁,h₂,factor_core _ _ _ _ _ ht hw⟩

end CNNA.WordPolar
