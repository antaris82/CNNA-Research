import NativeAllEdgeGivens
import Phase3_0028.CircleParameter
import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixPhaseDensity
open NativeMixChord NativeMixAmbientError PrimitiveStrongClosure PolyId
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "cap" => MarkerModulus.precision
local notation "epsQ" => eps (K := QStar)

def circle (x : F) : C := (p3abCircleD x,-p3abCircleA x)
def circleQ (x : Q) : Q × Q := ((𝟙 + -(x*x))*inv (𝟙+x*x),(x+x)*inv (𝟙+x*x))

theorem circle_unit (x : F) : r173RotationUnit (circle x) := by
    unfold r173RotationUnit r173RotationNorm circle
    change p3abCircleD x*p3abCircleD x+(-p3abCircleA x)*(-p3abCircleA x) = 𝟙
    rw [neg_mul,mul_neg,neg_neg,add_comm]
    exact p3ab_circle_unit x

theorem circle_inv_lift (x : Q) : p3abCircleInv (ofQ x) = ofQ (inv (𝟙+x*x)) := by
    apply TreeR.inv_unique (p3ab_circle_inv_law (ofQ x))
    rw [← ofQ_mul,← ofQ_one,← ofQ_add,← ofQ_mul]
    have hn : (𝟘 : Q) < 𝟙+x*x := by
      have hh := TOField.add_le_add_left (𝟙 : Q) (LocalStar.mul_self_nonneg x)
      rw [add_zero] at hh
      exact TOField.lt_of_lt_of_le TOField.zero_lt_one hh
    rw [mul_inv_cancel' (TOField.ne_of_lt hn).symm]

theorem circle_lift (x : Q) : circle (ofQ x) = (ofQ (circleQ x).1,ofQ (circleQ x).2) := by
    unfold circle circleQ p3abCircleD p3abCircleA
    rw [circle_inv_lift,neg_mul,neg_neg]
    apply Prod.ext
    · change (𝟙 + -(ofQ x*ofQ x))*ofQ (inv (𝟙+x*x)) = ofQ ((𝟙 + -(x*x))*inv (𝟙+x*x))
      rw [ofQ_mul,ofQ_add,ofQ_neg,ofQ_mul,ofQ_one]
    · change (ofQ x+ofQ x)*ofQ (inv (𝟙+x*x)) = ofQ ((x+x)*inv (𝟙+x*x))
      rw [ofQ_mul,ofQ_add]

theorem rational_unit (x : Q) : (circleQ x).1*(circleQ x).1+(circleQ x).2*(circleQ x).2 = 𝟙 := by
    have hh := circle_unit (ofQ x)
    rw [circle_lift] at hh
    change ofQ (circleQ x).1*ofQ (circleQ x).1+ofQ (circleQ x).2*ofQ (circleQ x).2=𝟙 at hh
    rw [← ofQ_mul,← ofQ_mul,← ofQ_add,← ofQ_one] at hh
    exact ofQ_injective hh

theorem circle_chord (x y : F) : chord (circle x) (circle y) = p3abCircleChord x y := by
    unfold chord delta circle r173RotationNorm p3abCircleChord
    let X := PE.var o
    let Y := PE.var (s o)
    let U := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    have hh : polyCheck ((U + -V)*(U + -V)+((-X) + -(-Y))*((-X) + -(-Y)))
      ((X + -Y)*(X + -Y)+(U + -V)*(U + -V)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [p3abCircleA x,p3abCircleA y,p3abCircleD x,p3abCircleD y]) hh

theorem exact_parameter (a b : F) (hu : a*a+b*b=𝟙) (ha : -𝟙 < a) :
    ∃ x : F, circle x = (a,b) := by
    have hp := TreeR.add_lt_add_right (𝟙 : F) ha
    rw [neg_add_cancel,add_comm a] at hp
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    let x := b*i
    have hx : (𝟙+a)*x=b := by
      unfold x
      rw [mul_left_comm (𝟙+a) b,hi,mul_one]
    have hh : (𝟙+a)*(x*x*(𝟙+a)) = (𝟙+a)*(𝟙 + -a) := by
      have hh' : (𝟙+a)*(x*x*(𝟙+a)) = ((𝟙+a)*x)*((𝟙+a)*x) := by
        let W := PE.var o
        let T := PE.var (s o)
        have hc : polyCheck (W*(T*T*W)) ((W*T)*(W*T)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [𝟙+a,x]) hc
      rw [hh',hx]
      have hbb : b*b = 𝟙+ -(a*a) := by rw [← hu,add_comm (a*a),add_assoc,add_neg_cancel,add_zero]
      rw [hbb]
      let X := PE.var o
      have hc : polyCheck (PE.one + -(X*X)) ((PE.one+X)*(PE.one + -X)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [a]) hc
    have hcancel := TreeR.mul_left_cancel_of_apart (Or.inr hp) hh
    have hden : (𝟙+a)*(𝟙+x*x) = 𝟙+𝟙 := by
      rw [left_distrib,mul_one,mul_comm (𝟙+a) (x*x),hcancel,add_add_add_comm,add_neg_cancel,add_zero]
    have h2 : (𝟙+𝟙)*p3abCircleInv x = 𝟙+a := by
      rw [← hden,mul_assoc,p3ab_circle_inv_law,mul_one]
    refine ⟨x,?_⟩
    apply Prod.ext
    · change p3abCircleD x=a
      have hD : p3abCircleD x+𝟙 = (𝟙+𝟙)*p3abCircleInv x := by
        unfold p3abCircleD
        calc
          _ = (𝟙 + -(x*x))*p3abCircleInv x + (𝟙+x*x)*p3abCircleInv x :=
            congrArg (fun r : F => (𝟙 + -(x*x))*p3abCircleInv x+r) (p3ab_circle_inv_law x).symm
          _ = _ := by rw [← right_distrib,add_add_add_comm,neg_add_cancel,add_zero]
      rw [h2] at hD
      have hh := congrArg (fun y : F => y + -𝟙) hD
      rw [add_assoc,add_neg_cancel,add_zero,add_right_comm,add_neg_cancel,zero_add] at hh
      exact hh
    · change -p3abCircleA x=b
      unfold p3abCircleA
      rw [neg_mul,neg_neg]
      have hh : (x+x)*p3abCircleInv x = x*((𝟙+𝟙)*p3abCircleInv x) := by
        rw [← mul_assoc,left_distrib,mul_one]
      rw [hh,h2,mul_comm x,hx]

theorem square_close (x y : F) (k : TreeN) (h : RClose x y (epsQ k)) :
    (x + -y)*(x + -y) ≤ cap k*cap k := by
    have h1 := TreeR.add_le_add_right (-y) h.1
    rw [add_right_comm y,add_neg_cancel,zero_add] at h1
    have h2 := TreeR.add_le_add_right (-x) h.2
    rw [add_right_comm x,add_neg_cancel,zero_add] at h2
    have h3 := TreeR.add_le_add_right (-(x + -y)) h1
    rw [add_neg_cancel] at h3
    have h4 : 𝟘 ≤ cap k+(x + -y) := by
      have hh := TreeR.add_le_add_right (x + -y) h2
      have he : (y + -x)+(x + -y) = 𝟘 := by rw [add_add_add_comm,add_comm y x,← neg_add,add_neg_cancel]
      rw [he] at hh
      exact hh
    have hn : (𝟘 : F) ≤ cap k + -(x + -y) := h3
    have hh : (𝟘 : F) ≤ (cap k + -(x + -y))*(cap k+(x + -y)) :=
      r84C_mul_nonneg hn h4
    have he : (cap k + -(x + -y))*(cap k+(x + -y)) = cap k*cap k + -((x + -y)*(x + -y)) := by
      let X := PE.var o
      let Y := PE.var (s o)
      have hc : polyCheck ((X + -Y)*(X+Y)) (X*X + -(Y*Y)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [cap k,x + -y]) hc
    rw [he] at hh
    have hi := TreeR.add_le_add_right ((x + -y)*(x + -y)) hh
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hi
    exact hi

theorem approximate (x : F) (k : TreeN) : ∃ t : Q, chord (circle x) (circle (ofQ t)) ≤ cap k := by
    induction x using TreeR.ind_mkR with
    | h c =>
      let m := s (s k)
      let t := approxAt c m
      refine ⟨t,?_⟩
      have h := square_close (mkR c) (ofQ t) m (approxAt_close c m)
      have hm : cap m ≤ (𝟙 : F) := ofQ_le_ofQ (eps_le_one m)
      have hnon : (𝟘 : F) ≤ cap m := ofQ_le_ofQ (eps_nonneg m)
      have hh := TreeR.mul_le_mul_of_nonneg_left hnon hm
      rw [mul_one] at hh
      rw [circle_chord]
      apply TreeR.le_trans (p3ab_circle_chord_bound _ _)
      have h' := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg omegaRealTwo) (TreeR.le_trans h hh)
      have hfour : omegaRealTwo*omegaRealTwo*cap m = cap k := by
        rw [mul_assoc,omegaRealTwo_mul_eq_add]
        exact omegaRealFourEps_shift k
      rw [hfour] at h'
      exact h'

end LocalStar.Rootless.NativeMixPhaseDensity
