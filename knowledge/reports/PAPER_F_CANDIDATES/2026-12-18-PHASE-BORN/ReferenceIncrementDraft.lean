import Phase3_0212.CL104TwoTick
import Phase3_0212.C109Feeder

open CSR CRing TField TreeR
namespace LocalStar.PaperFReference
open PolyId LocalStar.Rootless

private theorem undo_second {K : Type} [CRing K] (a b x y : K)
    (hu : a*a+b*b = 𝟙) :
    a*(b*x+a*y) + -(b*(a*x + -(b*y))) = y := by
  let A := PE.var TreeN.zero
  let B := PE.var TreeN.one
  let X := PE.var (TreeN.succ TreeN.one)
  let Y := PE.var (TreeN.succ (TreeN.succ TreeN.one))
  have hc : polyCheck (A*(B*X+A*Y) + -(B*(A*X + -(B*Y)))) ((A*A+B*B)*Y) = true := by
    decide +kernel
  have he := polyCheck_sound (ρ := lookup [a,b,x,y]) hc
  change a*(b*x+a*y) + -(b*(a*x + -(b*y))) = (a*a+b*b)*y at he
  rw [hu, one_mul] at he
  exact he

private theorem square_gap {K : Type} [CRing K] (a b r t : K) :
    (b*r+a*t)*(b*r+a*t) + -((a*t + -(b*r))*(a*t + -(b*r))) =
      -((b*a+a*b) * -((𝟙+𝟙)*(r*t))) := by
  let A := PE.var TreeN.zero
  let B := PE.var TreeN.one
  let R := PE.var (TreeN.succ TreeN.one)
  let T := PE.var (TreeN.succ (TreeN.succ TreeN.one))
  have hc : polyCheck ((B*R+A*T)*(B*R+A*T) + -((A*T + -(B*R))*(A*T + -(B*R))))
      (-((B*A+A*B) * -((PE.one+PE.one)*(R*T)))) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b,r,t]) hc

theorem midpoint_increment {K : Type} [CRing K] (a b x y : K)
    (hu : a*a+b*b = 𝟙) :
    let r := a*x + -(b*y)
    let t := b*x+a*y
    let w := b*r+a*t
    w*w + -(y*y) = -((b*a+a*b) * -((𝟙+𝟙)*(r*t))) := by
  let r := a*x + -(b*y)
  let t := b*x+a*y
  have hb : a*t + -(b*r) = y := undo_second a b x y hu
  have hg := square_gap a b r t
  rw [hb] at hg
  exact hg

theorem cl104_reference_midpoint_increment (d : TreeN) (x y : TreeR QStar) :
    let q := ffFoilAdjacentCoord d
    let mid := r173RotationMul q (x,y)
    let endpoint := r173RotationMul q mid
    endpoint.2*endpoint.2 + -(y*y) = -(cl104Beta d * -((𝟙+𝟙)*(mid.1*mid.2))) :=
  midpoint_increment (cl104C d) (cl104S d) x y (cl104_unit d)

private theorem split_contrast {K : Type} [CRing K] (x y h : K)
    (hh : h + h = 𝟙) :
    (x + -y)*(x + -y)*h + -((x+y)*(x+y)*h) = -((𝟙+𝟙)*(x*y)) := by
  let X := PE.var TreeN.zero
  let Y := PE.var TreeN.one
  let H := PE.var (TreeN.succ TreeN.one)
  have hc : polyCheck ((X + -Y)*(X + -Y)*H + -((X+Y)*(X+Y)*H))
      (-(((PE.one+PE.one)*(X*Y))*(H+H))) = true := by
    decide +kernel
  have he := polyCheck_sound (ρ := lookup [x,y,h]) hc
  change (x + -y)*(x + -y)*h + -((x+y)*(x+y)*h) =
    -(((𝟙+𝟙)*(x*y))*(h+h)) at he
  rw [hh, mul_one] at he
  exact he

theorem reference_increment_from_registers (g : FFLateralSite) (hg : g.arity = TreeN.zero)
    (d f n : TreeN) (c : Child (r248Arity d)) (x y : TreeR QStar) :
    let q := ffFoilAdjacentCoord d
    let mid := r173RotationMul q (x,y)
    let endpoint := r173RotationMul q mid
    let p := ffFoilFeederAnchor g
    let reg := fun side => omegaHaarCompletion_energy p
      (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g side)
        (c109State g d f n c mid.1 mid.2))
    endpoint.2*endpoint.2 + -(y*y) = -(cl104Beta d * (reg true + -(reg false))) := by
  let mid := r173RotationMul (ffFoilAdjacentCoord d) (x,y)
  obtain ⟨hl,hr⟩ := c109_feeder_register_energies g hg d f n c mid.1 mid.2
  dsimp only
  rw [hr,hl,split_contrast _ _ _ c109_half_double]
  exact cl104_reference_midpoint_increment d x y

#print axioms midpoint_increment
#print axioms cl104_reference_midpoint_increment
#print axioms reference_increment_from_registers

end LocalStar.PaperFReference
