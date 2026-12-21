import Foundation.Algebra
import TreeAnalysis.Instances
import LocalStar.PolyIdentity

open CSR CRing TField TOField
namespace LocalStar.Rootless.ResponseDynamics.Transfer
open PolyId

variable {F : Type} [TField F]

def cubic (a b c p w : F) : F :=
    p*p*p + -((w*w+a)*(p*p)) + b*(w*w)*p + c*(w*w)*(w*w)

def affine0 (a u : F) := u*u*(u + -a)
def affine1 (a u v : F) := u*v*(u+u+u + -(a+a))
def affine2 (a b u v : F) :=
    (u+u+u + -a)*(v*v) + -(u*u) + b*u
def affine3 (b u v : F) := v*(v*v + -(u+u) + b)
def affine4 (c v : F) := c + -(v*v)

def at4 (a b c d e w : F) := a + w*(b+w*(c+w*(d+w*e)))

private def x0 := PE.var TreeN.zero
private def x1 := PE.var TreeN.one
private def x2 := PE.var TreeN.two
private def x3 := PE.var (TreeN.succ TreeN.two)
private def x4 := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def x5 := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))

private theorem expandCert :
    let t := x3+x4*x5
    polyCheck (t*t*t + -((x5*x5+x0)*(t*t)) + x1*(x5*x5)*t + x2*(x5*x5)*(x5*x5))
        (x3*x3*(x3 + -x0) + x5*(x3*x4*(x3+x3+x3 + -(x0+x0)) +
          x5*((x3+x3+x3 + -x0)*(x4*x4) + -(x3*x3) + x1*x3 +
          x5*(x4*(x4*x4 + -(x3+x3) + x1) + x5*(x2 + -(x4*x4)))))) = true := by
    decide +kernel

theorem affine_expansion (a b c u v w : F) :
    cubic a b c (u+v*w) w = at4 (affine0 a u) (affine1 a u v) (affine2 a b u v)
        (affine3 b u v) (affine4 c v) w :=
    polyCheck_sound (lookup [a,b,c,u,v,w]) expandCert

theorem affine_coefficients_impossible (a b c u v : F) (ha : a ≠ 𝟘) (hc : c ≠ 𝟘)
    (h0 : affine0 a u = 𝟘) (h1 : affine1 a u v = 𝟘)
    (h2 : affine2 a b u v = 𝟘) (h4 : affine4 c v = 𝟘) : False := by
    have hcv : c = v*v := (LocalStar.sub_eq_zero_iff _ _).mp h4
    have hv : v ≠ 𝟘 := by
        intro hz
        rw [hz,zero_mul] at hcv
        exact hc hcv
    have hu : u ≠ 𝟘 := by
        intro hz
        unfold affine2 at h2
        rw [hz,zero_add,zero_add,zero_add,zero_mul,neg_zero,mul_zero,
            add_zero,add_zero,neg_mul,← hcv] at h2
        have h := congrArg (fun x : F => -x) h2
        rw [neg_neg,neg_zero] at h
        exact mul_ne_zero' ha hc h
    have hu' := eq_zero_of_mul_eq_zero_left (mul_ne_zero' hu hu) (show u*u*(u + -a) = 𝟘 from h0)
    have h := eq_zero_of_mul_eq_zero_left (mul_ne_zero' hu hv)
        (show u*v*(u+u+u + -(a+a)) = 𝟘 from h1)
    have he := (LocalStar.sub_eq_zero_iff _ _).mp hu'
    rw [he,add_right_comm (a+a),add_neg_cancel,zero_add] at h
    exact ha h

def Rich (P : F → Prop) : Prop := ∀ xs : List F, ∃ t, P t ∧ t ∉ xs

private theorem strip (a b c d e : F) (P : F → Prop) (hp : Rich P)
    (h : ∀ w, P w → at4 a b c d e w = 𝟘) :
    ∃ t, Rich (fun w => P w ∧ w ≠ t) ∧
        ∀ w, P w ∧ w ≠ t →
            at4 (b+t*(c+t*(d+t*e))) (c+t*(d+t*e)) (d+t*e) e 𝟘 w = 𝟘 := by
    obtain ⟨t,ht,_⟩ := hp []
    refine ⟨t,?_,?_⟩
    · intro xs
      obtain ⟨w,hw,hn⟩ := hp (t::xs)
      exact ⟨w,⟨hw,fun he => hn (List.mem_cons.mpr (.inl he))⟩,
          fun he => hn (List.mem_cons.mpr (.inr he))⟩
    · rintro w ⟨hw,hn⟩
      have hh := (h w hw).trans (h t ht).symm
      unfold at4 at hh
      have hn' : w + -t ≠ 𝟘 := fun he => hn ((LocalStar.sub_eq_zero_iff _ _).mp he)
      apply eq_zero_of_mul_eq_zero_left hn'
      unfold at4
      rw [mul_zero,add_zero]
      have hd := (LocalStar.sub_eq_zero_iff _ _).mpr (CRing.add_left_cancel hh)
      rw [← hd]
      exact polyCheck_sound (lookup [b,c,d,e,w,t])
          (show polyCheck
             ((x4 + -x5)*((x0+x5*(x1+x5*(x2+x5*x3)))+x4*((x1+x5*(x2+x5*x3))+x4*((x2+x5*x3)+x4*x3))))
             (x4*(x0+x4*(x1+x4*(x2+x4*x3))) + -(x5*(x0+x5*(x1+x5*(x2+x5*x3))))) = true
           by decide +kernel)

theorem coefficients_zero (a b c d e : F) (P : F → Prop) (hp : Rich P)
    (h : ∀ w, P w → at4 a b c d e w = 𝟘) :
    a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 ∧ d = 𝟘 ∧ e = 𝟘 := by
    obtain ⟨t₁,r₁,h₁⟩ := strip _ _ _ _ _ _ hp h
    obtain ⟨t₂,r₂,h₂⟩ := strip _ _ _ _ _ _ r₁ h₁
    obtain ⟨t₃,r₃,h₃⟩ := strip _ _ _ _ _ _ r₂ h₂
    obtain ⟨t₄,r₄,h₄⟩ := strip _ _ _ _ _ _ r₃ h₃
    obtain ⟨w,hw,_⟩ := r₄ []
    have he := h₄ w hw
    simp only [at4,mul_zero,add_zero] at he
    have hd := h₃ w hw.1
    simp only [at4,he,mul_zero,add_zero] at hd
    have hc := h₂ w hw.1.1
    simp only [at4,he,hd,mul_zero,add_zero] at hc
    have hb := h₁ w hw.1.1.1
    simp only [at4,he,hd,hc,mul_zero,add_zero] at hb
    have ha := h w hw.1.1.1.1
    simp only [at4,he,hd,hc,hb,mul_zero,add_zero] at ha
    exact ⟨ha,hb,hc,hd,he⟩

theorem no_affine_branch (a b c u v : F) (ha : a ≠ 𝟘) (hc : c ≠ 𝟘)
    (P : F → Prop) (hp : Rich P) :
    ¬ (∀ w, P w → cubic a b c (u+v*w) w = 𝟘) := by
    intro h
    have hz := coefficients_zero (affine0 a u) (affine1 a u v) (affine2 a b u v)
        (affine3 b u v) (affine4 c v) P hp (fun w hw =>
            (affine_expansion a b c u v w).symm.trans (h w hw))
    exact affine_coefficients_impossible a b c u v ha hc hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.2

end LocalStar.Rootless.ResponseDynamics.Transfer
