import LocalStar.StarSimplex
import LocalStar.PolyIdentity

open CSR CRing TField

namespace LocalStar
open PolyId

private def M : PE := PE.var TreeN.zero
private def S : PE := PE.var TreeN.one
private def B : PE := PE.var TreeN.two
private def D : PE := M+S*B

private theorem starDefectCert :
    polyCheck ((M + -(S*B))*D + S*S*B*B) (M*M) = true := by decide +kernel

theorem cnnaStarDynamicDefectNumerator (m s b : QStar) :
    (m + -(s*b))*(m+s*b) + s*s*b*b = m*m :=
    polyCheck_sound (lookup [m,s,b]) starDefectCert

private def K : PE := PE.var TreeN.zero
private def A : PE := PE.var TreeN.one
private def U : PE := PE.var TreeN.two
private def Z : PE := PE.var (TreeN.succ TreeN.two)

private theorem pivotDefectCert :
    polyCheck ((K + (A*U*Z+A*U*Z) + A*Z*Z) + -(K + -(A*U*U)))
        (A*((Z+U)*(Z+U))) = true := by decide +kernel

theorem cnnaDynamicPivotDefect (k d r z : QStar) (hd : d ≠ 𝟘) :
    (k + (r*z+r*z) + d*z*z) + -(k + -(r*(inv d*r))) =
        d*((z+inv d*r)*(z+inv d*r)) := by
    let u := inv d*r
    have hu : d*u = r := by
        change d*(inv d*r) = r
        rw [← mul_assoc, TField.mul_inv_cancel' hd, one_mul]
    have h : (k + (d*u*z+d*u*z) + d*z*z) + -(k + -(d*u*u)) = d*((z+u)*(z+u)) :=
        polyCheck_sound (lookup [k,d,u,z]) pivotDefectCert
    rw [hu] at h
    exact h

end LocalStar

#print axioms LocalStar.cnnaStarDynamicDefectNumerator
#print axioms LocalStar.cnnaDynamicPivotDefect
