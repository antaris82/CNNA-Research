import Phase3_0212.CL104TwoTick

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.EFBridge
open PolyId

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "su" => TreeN.succ

def squaredRead (z : r173RotationCoord) : F := z.1*z.1 + z.2*z.2

theorem readScheduleFactors (a beta x : F) :
    squaredRead ((a*a + -(beta*beta))*x,𝟘) +
      -(squaredRead ((a*a)*x,𝟘)) =
      (beta*beta)*((beta*beta + -((a*a)+(a*a)))*(x*x)) := by
  let pa := PE.var o
  let pb := PE.var (su o)
  let px := PE.var (su (su o))
  let late := (pa*pa + -(pb*pb))*px
  let frequent := (pa*pa)*px
  have hc : polyCheck (late*late+PE.zero*PE.zero + -(frequent*frequent+PE.zero*PE.zero))
      ((pb*pb)*((pb*pb + -((pa*pa)+(pa*pa)))*(px*px))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,beta,x]) hc

local notation "N" => OmegaNode o
local notation "C" => fun (p : N) (b : TreeN) =>
  omegaHaarCompletion_reminimize p (r249Base p b)
local notation "V" => fun (p : N) (b : TreeN) (c : Child (r248Arity b)) =>
  omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (su b) [c]) cl104Two

theorem actualReadScheduleFactors (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    let z := ffFoilAdjacentChart p b c x y
    let a := cl104A b
    let beta := cl104Beta b
    squaredRead (ffFoilAdjacentRead p b c (C p b (V p b c (V p b c (C p b z))))) +
      -(squaredRead (ffFoilAdjacentRead p b c (UnaryPath.iterate (cl104Compressed p b c) cl104Two z))) =
      (beta*beta)*((beta*beta + -((a*a)+(a*a)))*(x*x)) := by
  dsimp only
  rw [cl104_final_read,cl104_projected_powers,ff_foil_adjacent_read_chart,ff_foil_adjacent_read_chart]
  simp only [cl104_pow_succ,cl104_pow_zero,mul_one]
  exact readScheduleFactors _ _ _

theorem actualEnergyScheduleFactors (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    let z := ffFoilAdjacentChart p b c x y
    let late := C p b (V p b c (V p b c (C p b z)))
    let frequent := UnaryPath.iterate (cl104Compressed p b c) cl104Two z
    let a := cl104A b
    let beta := cl104Beta b
    omegaHaarCompletion_energy p late + -(omegaHaarCompletion_energy p frequent) =
      (beta*beta)*((beta*beta + -((a*a)+(a*a)))*(x*x)) := by
  dsimp only
  rw [cl104_final_read,cl104_projected_powers]
  simp only [← omegaHaarCompletion_pair_self,ff_foil_adjacent_chart_pair]
  simp only [cl104_pow_succ,cl104_pow_zero,mul_one]
  exact readScheduleFactors _ _ _

theorem nativeUnitScheduleFactor (b : TreeN) :
    let a := cl104A b
    let beta := cl104Beta b
    beta*beta + -((a*a)+(a*a)) =
      𝟙 + -((a*a)+(a*a)+(a*a)) := by
  dsimp only
  rw [← cl104_beta_sq b]
  let d := PE.var o
  let e := PE.var (su o)
  have hc : polyCheck (d + -(e+e)) ((d+e) + -(e+e+e)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [cl104Beta b*cl104Beta b,cl104A b*cl104A b]) hc

#print axioms readScheduleFactors
#print axioms actualReadScheduleFactors
#print axioms actualEnergyScheduleFactors
#print axioms nativeUnitScheduleFactor
end LocalStar.Rootless.EFBridge
