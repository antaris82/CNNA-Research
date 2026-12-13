import Phase3_0047.ResponseGeometryBridge
import Phase3_0036.OrbitGeometry
import LocalStar.ZornCoord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

private theorem p3bk_line_cert : polyCheck
  (((vv i0)*(vv i0)+(vv i0*(vv i1*vv i2))*(vv i0*(vv i1*vv i2)))+(vv i0*vv i0)*(vv i1*vv i1)*(vv i3+ -(vv i2*vv i2)))
  ((vv i0*vv i0)*(PE.one+(vv i1*vv i1)*vv i3)) = true := by decide +kernel

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "D" => p3atLineDistance o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ

def p3bkLineCurve (A X : V) (r s : TreeR QStar) : V := Aₛ r (A₊ A (Aₛ s X))

theorem p3bk_curve_energy (A X : V) (r s : TreeR QStar) (hu : E A A = 𝟙) (hx : E A X = 𝟘) :
    E (p3bkLineCurve o b x ρ A X r s) (p3bkLineCurve o b x ρ A X r s) = (r*r)*(𝟙+(s*s)*E X X) := by
  have hz : E A (Aₛ s X) = 𝟘 := by rw [p3h_pair_E_scale_right,hx,mul_zero]
  unfold p3bkLineCurve
  rw [p3m_pair_scale_left,p3h_pair_E_scale_right,← mul_assoc,p3ak_orthogonal_energy_add o b x ρ A (Aₛ s X) hz,
    hu,p3m_pair_scale_left,p3h_pair_E_scale_right,← mul_assoc]

theorem p3bk_line_curve_square (A X : V) (r s : TreeR QStar) (hu : E A A = 𝟙) (hx : E A X = 𝟘) :
    D A (p3bkLineCurve o b x ρ A X r s)*D A (p3bkLineCurve o b x ρ A X r s) =
      (r*r)*(s*s)*(E X X + -(E (J A) X*E (J A) X)) := by
  let B := p3bkLineCurve o b x ρ A X r s
  have ha : E A B = r := by
    change E A (Aₛ r (A₊ A (Aₛ s X))) = r
    rw [p3h_pair_E_scale_right,p3h_pair_E_add_right,p3h_pair_E_scale_right,hu,hx,mul_zero,add_zero,mul_one]
  have hj : E (J A) B = r*(s*E (J A) X) := by
    change E (J A) (Aₛ r (A₊ A (Aₛ s X))) = _
    rw [p3h_pair_E_scale_right,p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_J_diagonal_zero,zero_add]
  have he := p3at_line_distance_square o b x ρ A B hu
  change (E A B*E A B+E (J A) B*E (J A) B)+D A B*D A B=E B B at he
  rw [ha,hj,show E B B = (r*r)*(𝟙+(s*s)*E X X) from p3bk_curve_energy o b x ρ A X r s hu hx] at he
  exact CRing.add_left_cancel (he.trans (polyCheck_sound (ρ := lookup [r,s,E (J A) X,E X X]) p3bk_line_cert).symm)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bkLineCurve
#print axioms LocalStar.Rootless.p3bk_curve_energy
#print axioms LocalStar.Rootless.p3bk_line_curve_square
