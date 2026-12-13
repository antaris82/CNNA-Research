import Phase3_0092.WaveCore
import Phase3_0093.DynamicSchur

open CSR CRing TField TOField
namespace LocalStar.Rootless
open PolyId

private def D : PE := PE.var TreeN.zero
private def Z : PE := PE.var TreeN.one
private def N : PE := PE.one + -(Z*D)
private def T : PE := PE.one+PE.one
private def L : PE := PE.one + -(D*D)

private theorem lagNumeratorCheck :
    polyCheck (D*N + -(Z*L)) (D + -Z) = true := by decide +kernel

theorem cnnaCoherentSchurScalar (d z : QStar) (hn : 𝟙 + -(z*d) ≠ 𝟘) :
    d + -(z*(𝟙 + -(d*d))*inv (𝟙 + -(z*d))) =
      (d + -z)*inv (𝟙 + -(z*d)) := by
    let n := 𝟙 + -(z*d)
    change d + -(z*(𝟙 + -(d*d))*inv n) = (d + -z)*inv n
    apply mul_left_cancel' hn
    rw [left_distrib,mul_neg,← mul_assoc n, mul_right_comm n, mul_inv_cancel' hn,one_mul,
        ← mul_assoc n,mul_right_comm n,mul_inv_cancel' hn,one_mul,mul_comm n d]
    exact polyCheck_sound (lookup [d,z]) lagNumeratorCheck

private theorem poleNumeratorCheck :
    polyCheck (N + -(Z*(D + -Z))) (PE.one + -(T*D*Z) + Z*Z) = true := by decide +kernel

theorem cnnaCoherentSchurPole (d z : QStar) (hn : 𝟙 + -(z*d) ≠ 𝟘) :
    (𝟙 + -(z*d)) *
      (𝟙 + -(z*((d + -z)*inv (𝟙 + -(z*d))))) =
      𝟙 + -((𝟙+𝟙)*d*z) + z*z := by
    let n := 𝟙 + -(z*d)
    change n*(𝟙 + -(z*((d + -z)*inv n))) = _
    rw [left_distrib,mul_one,mul_neg,← mul_assoc z,← mul_assoc n,
        mul_comm n (z*(d + -z)),mul_assoc,mul_inv_cancel' hn,mul_one]
    exact polyCheck_sound (lookup [d,z]) poleNumeratorCheck

theorem cnnaMomentSupportFirstLeak (d : QStar) (h0 : 𝟘 ≤ d)
    (hd : d ≤ eps (K := QStar) (TreeN.succ TreeN.one)) :
    𝟙 + -(eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) ≤ 𝟙 + -(d*d) := by
    have hh := mul_le_mul h0 hd h0 hd
    rw [← eps_add] at hh
    exact add_le_add_left 𝟙 (neg_le_neg hh)

def cnnaCoherentCell (d b c x y : QStar) : QStar × QStar :=
    (d*x + -(b*y), c*x + d*y)

private def B : PE := PE.var TreeN.one
private def C : PE := PE.var TreeN.two
private def X : PE := PE.var (TreeN.succ TreeN.two)
private def Y : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def U : PE := D*X + -(B*Y)
private def V : PE := C*X + D*Y

private theorem positionRecurrenceCheck :
    polyCheck (D*U + -(B*V))
      (T*D*U + -((D*D+B*C)*X)) = true := by decide +kernel

theorem cnnaCoherentPositionRecurrence (d b c x y : QStar) (h : d*d+b*c = 𝟙) :
    let a := cnnaCoherentCell d b c x y
    (cnnaCoherentCell d b c a.1 a.2).1 = (𝟙+𝟙)*d*a.1 + -x := by
    have hh := polyCheck_sound (lookup [d,b,c,x,y]) positionRecurrenceCheck
    change (cnnaCoherentCell d b c (cnnaCoherentCell d b c x y).1 (cnnaCoherentCell d b c x y).2).1 =
      (𝟙+𝟙)*d*(cnnaCoherentCell d b c x y).1 + -((d*d+b*c)*x) at hh
    rw [h,one_mul] at hh
    exact hh

end LocalStar.Rootless
#print axioms LocalStar.Rootless.cnnaCoherentSchurScalar
#print axioms LocalStar.Rootless.cnnaCoherentSchurPole
#print axioms LocalStar.Rootless.cnnaMomentSupportFirstLeak
#print axioms LocalStar.Rootless.cnnaCoherentPositionRecurrence

#print axioms LocalStar.Rootless.cnnaCoherentCell
