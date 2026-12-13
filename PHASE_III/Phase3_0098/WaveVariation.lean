import Phase3_0092.WaveCore

open CSR CRing TField TOField
namespace LocalStar.Rootless
open PolyId

private def K : PE := PE.var TreeN.zero
private def R : PE := PE.var TreeN.one
private def X : PE := PE.var TreeN.two
private def P : PE := PE.var (TreeN.succ TreeN.two)
private def Y : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def F : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
private def two : PE := PE.one + PE.one
private def S : PE := K*K*R
private def D : PE := PE.one+S
private def AN : PE := PE.one + -S
private def BN : PE := K+K
private theorem leftCert : polyCheck (Y + -X + S*(X+Y)) (D*Y + -(AN*X)) = true := by decide +kernel
private theorem rightCert : polyCheck (D*(Y + -X + -(S*(X+Y)))) (AN*(D*Y) + -(D*(D*X))) = true := by decide +kernel
private theorem rightSubCert : polyCheck (AN*(AN*X+BN*P) + -(D*(D*X))) (BN*(AN*P + -(R*BN*X))) = true := by decide +kernel

private theorem scaleCancel (d a : QStar) (h : d ≠ 𝟘) : d*(a*inv d) = a := by
  rw [mul_left_comm,TField.mul_inv_cancel' h,mul_one]

private theorem endpointScaled (k r x p : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    let d := 𝟙+k*k*r
    let a := 𝟙 + -(k*k*r)
    let b := k+k
    let z := cnnaWaveMode k r x p
    d*z.1 = a*x+b*p ∧ d*z.2 = a*p + -(r*b*x) := by
  dsimp only
  let d := (𝟙 : QStar)+k*k*r
  let a := (𝟙 : QStar)+ -(k*k*r)
  let b := k+k
  have ha : d*cnnaWaveA k r = a := scaleCancel d a h
  have hb : d*cnnaWaveB k r = b := scaleCancel d b h
  constructor
  · change d*(cnnaWaveA k r*x+cnnaWaveB k r*p) = _
    rw [left_distrib,← mul_assoc d,← mul_assoc d,ha,hb]
  · change d*(cnnaWaveA k r*p + -(r*cnnaWaveB k r*x)) = _
    rw [left_distrib,mul_neg,← mul_assoc d (cnnaWaveA k r) p,ha,
      ← mul_assoc d (r*cnnaWaveB k r) x,mul_left_comm d r (cnnaWaveB k r),hb]

theorem p3cv_wave_action_left (k r x p : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    let z := cnnaWaveMode k r x p
    z.1 + -x + k*k*r*(x+z.1) = (k+k)*p := by
  let z := cnnaWaveMode k r x p
  have hy := (endpointScaled k r x p h).1
  change z.1 + -x + k*k*r*(x+z.1) = _
  calc
    _ = (𝟙+k*k*r)*z.1 + -((𝟙 + -(k*k*r))*x) :=
      polyCheck_sound (lookup [k,r,x,p,z.1]) leftCert
    _ = _ := by
      change (𝟙+k*k*r)*z.1 + -((𝟙 + -(k*k*r))*x) = _
      rw [hy,add_comm ((𝟙 + -(k*k*r))*x) ((k+k)*p),add_assoc,add_neg_cancel,add_zero]

theorem p3cv_wave_action_right (k r x p : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    let z := cnnaWaveMode k r x p
    z.1 + -x + -(k*k*r*(x+z.1)) = (k+k)*z.2 := by
  let z := cnnaWaveMode k r x p
  let d := (𝟙 : QStar)+k*k*r
  let a := (𝟙 : QStar)+ -(k*k*r)
  obtain ⟨hy,hp⟩ := endpointScaled k r x p h
  change z.1 + -x + -(k*k*r*(x+z.1)) = (k+k)*z.2
  apply TField.mul_left_cancel' h
  calc
    d*(z.1 + -x + -(k*k*r*(x+z.1))) = a*(d*z.1) + -(d*(d*x)) :=
      polyCheck_sound (lookup [k,r,x,p,z.1]) rightCert
    _ = a*(a*x+(k+k)*p) + -(d*(d*x)) := by rw [hy]
    _ = (k+k)*(a*p + -(r*(k+k)*x)) := polyCheck_sound (lookup [k,r,x,p]) rightSubCert
    _ = d*((k+k)*z.2) := by rw [mul_left_comm d (k+k) z.2,hp]

def p3cvWaveAction (k r x y : QStar) : QStar :=
  (y + -x)*(y + -x) + -(k*k*r*((x+y)*(x+y)))

def p3cvWaveVariation (k r x y e f : QStar) : QStar :=
  (𝟙+𝟙)*((y + -x)*(f + -e) + -(k*k*r*((x+y)*(e+f))))

private theorem expansionCert : polyCheck ((Y+F + -(X+P))*(Y+F + -(X+P)) + -(K*((X+P+(Y+F))*(X+P+(Y+F))))) (((Y + -X)*(Y + -X) + -(K*((X+Y)*(X+Y)))) + two*((Y + -X)*(F + -P) + -(K*((X+Y)*(P+F)))) + ((F + -P)*(F + -P) + -(K*((P+F)*(P+F))))) = true := by decide +kernel
private theorem variationCert : polyCheck (two*((X)*(F + -P) + -(K*(P+F)))) (two*((X + -K)*F + -((X+K)*P))) = true := by decide +kernel

theorem p3cv_wave_action_expansion (k r x y e f : QStar) :
    p3cvWaveAction k r (x+e) (y+f) = p3cvWaveAction k r x y +
      p3cvWaveVariation k r x y e f + p3cvWaveAction k r e f :=
  polyCheck_sound (lookup [k*k*r,𝟘,x,e,y,f]) expansionCert

theorem p3cv_wave_action_boundary (k r x p e f : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    let z := cnnaWaveMode k r x p
    p3cvWaveVariation k r x z.1 e f = (𝟙+𝟙)*(((k+k)*z.2)*f + -(((k+k)*p)*e)) := by
  let z := cnnaWaveMode k r x p
  change p3cvWaveVariation k r x z.1 e f = _
  unfold p3cvWaveVariation
  rw [← mul_assoc (k*k*r) (x+z.1) (e+f)]
  calc
    _ = (𝟙+𝟙)*((z.1 + -x + -(k*k*r*(x+z.1)))*f + -((z.1 + -x + k*k*r*(x+z.1))*e)) :=
      polyCheck_sound (lookup [k*k*r*(x+z.1),𝟘,z.1 + -x,e,𝟘,f]) variationCert
    _ = _ := by rw [p3cv_wave_action_left k r x p h,p3cv_wave_action_right k r x p h]

theorem p3cv_wave_two_step_stationary (k r x p e : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    let y := cnnaWaveMode k r x p
    let z := cnnaWaveMode k r y.1 y.2
    p3cvWaveVariation k r x y.1 𝟘 e + p3cvWaveVariation k r y.1 z.1 e 𝟘 = 𝟘 := by
  let y := cnnaWaveMode k r x p
  let z := cnnaWaveMode k r y.1 y.2
  change p3cvWaveVariation k r x y.1 𝟘 e + p3cvWaveVariation k r y.1 z.1 e 𝟘 = 𝟘
  rw [p3cv_wave_action_boundary k r x p 𝟘 e h,p3cv_wave_action_boundary k r y.1 y.2 e 𝟘 h]
  simp only [mul_zero,neg_zero,add_zero,zero_add,mul_neg]; exact add_neg_cancel _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cv_wave_action_left
#print axioms LocalStar.Rootless.p3cv_wave_action_right
#print axioms LocalStar.Rootless.p3cvWaveAction
#print axioms LocalStar.Rootless.p3cvWaveVariation
#print axioms LocalStar.Rootless.p3cv_wave_action_expansion
#print axioms LocalStar.Rootless.p3cv_wave_action_boundary
#print axioms LocalStar.Rootless.p3cv_wave_two_step_stationary
