import Rootless_Global.G636HaarBasedMarkingHolonomy
import Rootless_Global.G621HaarFlatFrameConnection
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId

abbrev r173RotationCoord := TreeR QStar × TreeR QStar

def r173RotationNorm (q : r173RotationCoord) : TreeR QStar := q.1*q.1+q.2*q.2

def r173RotationUnit (q : r173RotationCoord) : Prop := r173RotationNorm q=𝟙

def r173RotationMul (q r : r173RotationCoord) : r173RotationCoord :=
  (q.1*r.1 + -(q.2*r.2),q.2*r.1+q.1*r.2)

def r173RotationInv (q : r173RotationCoord) : r173RotationCoord := (q.1,-q.2)

def r173RotationOne : r173RotationCoord := (𝟙,𝟘)

local notation "vₓ0" => (PE.var TreeN.zero)
local notation "vₓ1" => (PE.var TreeN.one)
local notation "vₓ2" => (PE.var (TreeN.succ TreeN.one))
local notation "vₓ3" => (PE.var (TreeN.succ (TreeN.succ TreeN.one)))
local notation "vₓ4" => (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local notation "vₓ5" => (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))

theorem r173Rotation_norm_cert : polyCheck ((vₓ0*vₓ2 + -(vₓ1*vₓ3))*(vₓ0*vₓ2 + -(vₓ1*vₓ3))+(vₓ1*vₓ2+vₓ0*vₓ3)*(vₓ1*vₓ2+vₓ0*vₓ3)) ((vₓ0*vₓ0+vₓ1*vₓ1)*(vₓ2*vₓ2+vₓ3*vₓ3)) = true := by
  decide +kernel

theorem r173Rotation_norm_identity (a b c d : TreeR QStar) : (a*c + -(b*d))*(a*c + -(b*d))+(b*c+a*d)*(b*c+a*d) = (a*a+b*b)*(c*c+d*d) :=
  polyCheck_sound (lookup [a,b,c,d]) r173Rotation_norm_cert

theorem r173Rotation_assocReal_cert : polyCheck ((vₓ0*vₓ2 + -(vₓ1*vₓ3))*vₓ4 + -((vₓ1*vₓ2+vₓ0*vₓ3)*vₓ5)) (vₓ0*(vₓ2*vₓ4 + -(vₓ3*vₓ5)) + -(vₓ1*(vₓ3*vₓ4+vₓ2*vₓ5))) = true := by
  decide +kernel

theorem r173Rotation_assocReal_identity (a b c d e f : TreeR QStar) : (a*c + -(b*d))*e + -((b*c+a*d)*f) = a*(c*e + -(d*f)) + -(b*(d*e+c*f)) :=
  polyCheck_sound (lookup [a,b,c,d,e,f]) r173Rotation_assocReal_cert

theorem r173Rotation_assocImag_cert : polyCheck ((vₓ1*vₓ2+vₓ0*vₓ3)*vₓ4+(vₓ0*vₓ2 + -(vₓ1*vₓ3))*vₓ5) (vₓ1*(vₓ2*vₓ4 + -(vₓ3*vₓ5))+vₓ0*(vₓ3*vₓ4+vₓ2*vₓ5)) = true := by
  decide +kernel

theorem r173Rotation_assocImag_identity (a b c d e f : TreeR QStar) : (b*c+a*d)*e+(a*c + -(b*d))*f = b*(c*e + -(d*f))+a*(d*e+c*f) :=
  polyCheck_sound (lookup [a,b,c,d,e,f]) r173Rotation_assocImag_cert

theorem r173Rotation_dot_cert : polyCheck ((vₓ0*vₓ2 + -(vₓ1*vₓ3))*(vₓ0*vₓ4 + -(vₓ1*vₓ5))+(vₓ1*vₓ2+vₓ0*vₓ3)*(vₓ1*vₓ4+vₓ0*vₓ5)) ((vₓ0*vₓ0+vₓ1*vₓ1)*(vₓ2*vₓ4+vₓ3*vₓ5)) = true := by
  decide +kernel

theorem r173Rotation_dot_identity (a b x y s t : TreeR QStar) : (a*x + -(b*y))*(a*s + -(b*t))+(b*x+a*y)*(b*s+a*t) = (a*a+b*b)*(x*s+y*t) :=
  polyCheck_sound (lookup [a,b,x,y,s,t]) r173Rotation_dot_cert

theorem r173Rotation_norm_mul (q r : r173RotationCoord) :
    r173RotationNorm (r173RotationMul q r)=r173RotationNorm q*r173RotationNorm r :=
  r173Rotation_norm_identity q.1 q.2 r.1 r.2

theorem r173Rotation_mul_unit (q r : r173RotationCoord) (hq : r173RotationUnit q) (hr : r173RotationUnit r) :
    r173RotationUnit (r173RotationMul q r) := by
  change r173RotationNorm (r173RotationMul q r)=𝟙
  rw [r173Rotation_norm_mul,hq,hr,mul_one]

theorem r173Rotation_one_unit : r173RotationUnit r173RotationOne := by
  unfold r173RotationUnit r173RotationNorm r173RotationOne
  simp only [mul_one,mul_zero,add_zero]

theorem r173Rotation_inv_unit (q : r173RotationCoord) (hq : r173RotationUnit q) : r173RotationUnit (r173RotationInv q) := by
  change q.1*q.1+(-q.2)*(-q.2)=𝟙
  rw [neg_mul,mul_neg,neg_neg]
  exact hq

theorem r173Rotation_mul_comm (q r : r173RotationCoord) : r173RotationMul q r=r173RotationMul r q := by
  apply Prod.ext
  · change q.1*r.1 + -(q.2*r.2)=r.1*q.1 + -(r.2*q.2)
    rw [mul_comm q.1 r.1,mul_comm q.2 r.2]
  · change q.2*r.1+q.1*r.2=r.2*q.1+r.1*q.2
    rw [mul_comm q.2 r.1,mul_comm q.1 r.2,add_comm]

theorem r173Rotation_mul_assoc (q r s : r173RotationCoord) :
    r173RotationMul (r173RotationMul q r) s=r173RotationMul q (r173RotationMul r s) := by
  apply Prod.ext
  · exact r173Rotation_assocReal_identity q.1 q.2 r.1 r.2 s.1 s.2
  · exact r173Rotation_assocImag_identity q.1 q.2 r.1 r.2 s.1 s.2

theorem r173Rotation_mul_one (q : r173RotationCoord) : r173RotationMul q r173RotationOne=q := by
  apply Prod.ext
  · change q.1*𝟙 + -(q.2*𝟘)=q.1
    rw [mul_one,mul_zero,neg_zero,add_zero]
  · change q.2*𝟙+q.1*𝟘=q.2
    rw [mul_one,mul_zero,add_zero]

theorem r173Rotation_mul_inv (q : r173RotationCoord) (hq : r173RotationUnit q) :
    r173RotationMul q (r173RotationInv q)=r173RotationOne := by
  apply Prod.ext
  · change q.1*q.1 + -(q.2*(-q.2))=𝟙
    rw [mul_neg,neg_neg]
    exact hq
  · change q.2*q.1+q.1*(-q.2)=𝟘
    rw [mul_neg,mul_comm q.2 q.1,add_neg_cancel]

def r173RotationAction (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (q : r173RotationCoord) (U : OmegaHaarNamedEnergyCompletion p) :=
  let x := omegaHaarCompletion_pair p U A
  let y := omegaHaarCompletion_pair p U B
  r169Frame p A B (q.1*x + -(q.2*y)) (q.2*x+q.1*y)

theorem r173RotationAction_coordinates (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (q : r173RotationCoord) (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r173RotationAction p A B q (r169Frame p A B x y)=r169Frame p A B (q.1*x + -(q.2*y)) (q.2*x+q.1*y) := by
  have ho := (omegaHaarCompletion_pair_comm p A B).trans h.2.2
  unfold r173RotationAction
  simp only [r169Frame_pair_left,h.1,h.2.1,h.2.2,ho,mul_one,mul_zero,add_zero,zero_add]

theorem r173RotationAction_pair (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (q : r173RotationCoord) (hq : r173RotationUnit q) (h : r170OrthonormalFrame p A B) (x y s t : TreeR QStar) :
    omegaHaarCompletion_pair p (r173RotationAction p A B q (r169Frame p A B x y))
      (r173RotationAction p A B q (r169Frame p A B s t))=omegaHaarCompletion_pair p (r169Frame p A B x y) (r169Frame p A B s t) := by
  rw [r173RotationAction_coordinates p A B q h x y,r173RotationAction_coordinates p A B q h s t,
    r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2]
  simp only [one_mul]
  rw [r173Rotation_dot_identity]
  change (r173RotationNorm q)*(x*s+y*t)=x*s+y*t
  rw [hq,one_mul]

theorem r173RotationAction_comp (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (q r : r173RotationCoord) (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r173RotationAction p A B q (r173RotationAction p A B r (r169Frame p A B x y))=
      r173RotationAction p A B (r173RotationMul q r) (r169Frame p A B x y) := by
  rw [r173RotationAction_coordinates p A B r h,r173RotationAction_coordinates p A B q h,
    r173RotationAction_coordinates p A B (r173RotationMul q r) h]
  change r169Frame p A B (q.1*(r.1*x + -(r.2*y)) + -(q.2*(r.2*x+r.1*y)))
    (q.2*(r.1*x + -(r.2*y))+q.1*(r.2*x+r.1*y)) =
    r169Frame p A B ((q.1*r.1 + -(q.2*r.2))*x + -((q.2*r.1+q.1*r.2)*y))
      ((q.2*r.1+q.1*r.2)*x+(q.1*r.1 + -(q.2*r.2))*y)
  rw [r173Rotation_assocReal_identity q.1 q.2 r.1 r.2 x y,
    r173Rotation_assocImag_identity q.1 q.2 r.1 r.2 x y]

theorem r173RotationAction_comm (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (q r : r173RotationCoord) (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r173RotationAction p A B q (r173RotationAction p A B r (r169Frame p A B x y))=
      r173RotationAction p A B r (r173RotationAction p A B q (r169Frame p A B x y)) := by
  rw [r173RotationAction_comp p A B q r h,r173RotationAction_comp p A B r q h,r173Rotation_mul_comm q r]

theorem r173RotationAction_one (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r173RotationAction p A B r173RotationOne (r169Frame p A B x y)=r169Frame p A B x y := by
  rw [r173RotationAction_coordinates p A B r173RotationOne h]
  unfold r173RotationOne
  simp only [one_mul,zero_mul,neg_zero,add_zero,zero_add]

theorem r173RotationAction_inverse (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (q : r173RotationCoord) (hq : r173RotationUnit q) (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r173RotationAction p A B (r173RotationInv q) (r173RotationAction p A B q (r169Frame p A B x y))=
      r169Frame p A B x y := by
  rw [r173RotationAction_comp p A B (r173RotationInv q) q h,r173Rotation_mul_comm (r173RotationInv q) q,
    r173Rotation_mul_inv q hq,r173RotationAction_one p A B h]

theorem r173RotationAction_faithful (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (q r : r173RotationCoord) (h : r170OrthonormalFrame p A B)
    (he : r173RotationAction p A B q A=r173RotationAction p A B r A) : q=r := by
  have hq := r173RotationAction_coordinates p A B q h 𝟙 𝟘
  have hr := r173RotationAction_coordinates p A B r h 𝟙 𝟘
  rw [r169Frame_first] at hq hr
  rw [hq,hr] at he
  simp only [mul_one,mul_zero,neg_zero,add_zero] at he
  have hn : (𝟙 : TreeR QStar) ≠ 𝟘 := r171Positive_ne_zero _ (TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar)))
  obtain ⟨h1,h2⟩ := r169Frame_injective p A B 𝟙 𝟙 hn hn h.1 h.2.1 h.2.2 _ _ _ _ he
  exact Prod.ext h1 h2

end Rootless
end LocalStar
