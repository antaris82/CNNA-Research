import LocalStar.WiredClosedForm
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open LocalStar.Wired PolyId

def p3buRadialFactor (a : QStar) : QStar := inv ((a+𝟙)*(𝟙 + -inv a))

def p3buRadialGreen (a : QStar) (d : TreeN) : QStar := p3buRadialFactor a * pw (inv a) d

theorem p3bu_radial_zero (a : QStar) : p3buRadialGreen a TreeN.zero = p3buRadialFactor a := by
  unfold p3buRadialGreen
  rw [pw_zero,mul_one]

theorem p3bu_radial_succ (a : QStar) (d : TreeN) :
    p3buRadialGreen a (TreeN.succ d) = inv a * p3buRadialGreen a d := by
  unfold p3buRadialGreen
  rw [pw_succ,mul_left_comm]

theorem p3bu_radial_laplace_zero (a : QStar) (ha : a ≠ 𝟘) (d : TreeN) :
    (a+𝟙) * p3buRadialGreen a (TreeN.succ d) =
      p3buRadialGreen a d + a * p3buRadialGreen a (TreeN.succ (TreeN.succ d)) := by
  rw [p3bu_radial_succ a (TreeN.succ d),p3bu_radial_succ a d]
  rw [right_distrib,one_mul,← mul_assoc a (inv a) (p3buRadialGreen a d),mul_inv_cancel' ha,one_mul,
    ← mul_assoc a (inv a) (inv a * p3buRadialGreen a d),mul_inv_cancel' ha,one_mul]

private theorem root_cert : polyCheck
    ((PE.var TreeN.zero + PE.one) * (PE.var TreeN.one + -(PE.var TreeN.two * PE.var TreeN.one)))
    (((PE.var TreeN.zero + PE.one) * (PE.one + -PE.var TreeN.two))*PE.var TreeN.one) = true := by decide +kernel

theorem p3bu_radial_root_source (a : QStar) (h : (a+𝟙)*(𝟙 + -inv a) ≠ 𝟘) :
    (a+𝟙)*(p3buRadialGreen a TreeN.zero + -p3buRadialGreen a TreeN.one) = 𝟙 := by
  rw [show TreeN.one = TreeN.succ TreeN.zero from rfl,p3bu_radial_succ,p3bu_radial_zero]
  calc
    _ = ((a+𝟙)*(𝟙 + -inv a))*p3buRadialFactor a := polyCheck_sound (lookup [a,p3buRadialFactor a,inv a]) root_cert
    _ = 𝟙 := mul_inv_cancel' h

def p3buRadialResistance (a : QStar) (d : TreeN) : QStar :=
    (𝟙+𝟙)*(p3buRadialGreen a TreeN.zero + -p3buRadialGreen a d)

theorem p3bu_radial_resistance_zero (a : QStar) : p3buRadialResistance a TreeN.zero = 𝟘 := by
  unfold p3buRadialResistance
  rw [add_neg_cancel,mul_zero]

theorem p3bu_radial_resistance_neighbor (a : QStar) (h : (a+𝟙)*(𝟙 + -inv a) ≠ 𝟘) :
    (a+𝟙)*p3buRadialResistance a TreeN.one = 𝟙+𝟙 := by
  unfold p3buRadialResistance
  rw [mul_left_comm,p3bu_radial_root_source a h,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3buRadialFactor
#print axioms LocalStar.Rootless.p3buRadialGreen
#print axioms LocalStar.Rootless.p3bu_radial_zero
#print axioms LocalStar.Rootless.p3bu_radial_succ
#print axioms LocalStar.Rootless.p3bu_radial_laplace_zero
#print axioms LocalStar.Rootless.p3bu_radial_root_source
#print axioms LocalStar.Rootless.p3buRadialResistance
#print axioms LocalStar.Rootless.p3bu_radial_resistance_zero
#print axioms LocalStar.Rootless.p3bu_radial_resistance_neighbor
