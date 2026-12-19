import Phase3_0212.C109Trace
import Phase3_0212.CL104TwoTick

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.EFBridge
open PolyId

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "su" => TreeN.succ
local notation "v₀" => PE.var o
local notation "v₁" => PE.var (su o)
local notation "v₂" => PE.var (su (su o))
local notation "v₃" => PE.var (su (su (su o)))

set_option maxHeartbeats 6000000

def phaseImbalance (z : r173RotationCoord) : F :=
  z.1*z.2 + z.1*z.2

def phaseBoundary (q z : r173RotationCoord) : F :=
  q.1*(z.1*z.1 + -(z.2*z.2)) + q.2*phaseImbalance z

theorem phaseBoundary_step (q z : r173RotationCoord) (hq : r173RotationUnit q) :
    phaseBoundary q (r173RotationMul q z) =
      phaseBoundary q z + -((q.2+q.2)*phaseImbalance z) := by
  change q.1*q.1 + q.2*q.2 = 𝟙 at hq
  let c := v₀
  let s := v₁
  let x := v₂
  let y := v₃
  let u := c*x + -(s*y)
  let v := s*x + c*y
  let a := x*x + -(y*y)
  let d := x*y + x*y
  have hc : polyCheck (c*(u*u + -(v*v)) + s*(u*v+u*v))
      ((c*c+s*s)*(c*a+s*d + -((s+s)*d))) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [q.1,q.2,z.1,z.2]) hc
  change phaseBoundary q (r173RotationMul q z) =
    (q.1*q.1+q.2*q.2)*(phaseBoundary q z + -((q.2+q.2)*phaseImbalance z)) at h
  rw [hq,one_mul] at h
  exact h

theorem feederEnergyDifference (x y : F) :
    ((x+y)*(x+y))*c109Half + -(((x+ -y)*(x+ -y))*c109Half) =
      phaseImbalance (x,y) := by
  have hc : polyCheck (((v₀+v₁)*(v₀+v₁))*v₂ + -(((v₀+ -v₁)*(v₀+ -v₁))*v₂))
      ((v₀*v₁+v₀*v₁)*(v₂+v₂)) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [x,y,c109Half]) hc
  change _ = phaseImbalance (x,y)*(c109Half+c109Half) at h
  rw [c109_half_double,mul_one] at h
  exact h

theorem actualRegisterImbalance (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    let p := ffFoilFeederAnchor g
    let z := c109State g b f n c x y
    omegaHaarCompletion_energy p
      (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false) z) +
      -(omegaHaarCompletion_energy p
        (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g true) z)) =
      phaseImbalance (x,y) := by
  dsimp only
  obtain ⟨hl,hr⟩ := c109_feeder_register_energies g h b f n c x y
  rw [hl,hr]
  exact feederEnergyDifference x y

theorem phaseBoundary_pythagoras (q z : r173RotationCoord)
    (hq : r173RotationUnit q) (hz : r173RotationUnit z) :
    let t := phaseBoundary q z
    let k := q.1*phaseImbalance z + -(q.2*(z.1*z.1 + -(z.2*z.2)))
    t*t+k*k = 𝟙 := by
  change q.1*q.1 + q.2*q.2 = 𝟙 at hq
  change z.1*z.1 + z.2*z.2 = 𝟙 at hz
  let c := v₀
  let s := v₁
  let x := v₂
  let y := v₃
  let a := x*x + -(y*y)
  let d := x*y + x*y
  let t := c*a+s*d
  let k := c*d+ -(s*a)
  have hc : polyCheck (t*t+k*k) ((c*c+s*s)*((x*x+y*y)*(x*x+y*y))) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [q.1,q.2,z.1,z.2]) hc
  change _ = (q.1*q.1+q.2*q.2)*((z.1*z.1+z.2*z.2)*(z.1*z.1+z.2*z.2)) at h
  simp only [hq,hz,mul_one] at h
  exact h

def phaseImbalanceSum (q : r173RotationCoord) : TreeN → F
  | .nil => 𝟘
  | .cons _ n => phaseImbalanceSum q n + phaseImbalance (r240Powers q n)

theorem phaseFlux_telescope (q : r173RotationCoord) (hq : r173RotationUnit q) (n : TreeN) :
    (q.2+q.2)*phaseImbalanceSum q n =
      phaseBoundary q (r240Powers q o) + -(phaseBoundary q (r240Powers q n)) := by
  induction n with
  | nil =>
    change (q.2+q.2)*𝟘 = phaseBoundary q (r240Powers q o) + -(phaseBoundary q (r240Powers q o))
    rw [mul_zero,add_neg_cancel]
  | cons u n ih =>
    cases u
    change (q.2+q.2)*(phaseImbalanceSum q n + phaseImbalance (r240Powers q n)) =
      phaseBoundary q (r240Powers q o) +
        -(phaseBoundary q (r173RotationMul q (r240Powers q n)))
    rw [left_distrib,ih,phaseBoundary_step q _ hq]
    have hc : polyCheck ((v₀ + -v₁) + v₂) (v₀ + -(v₁ + -v₂)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [phaseBoundary q (r240Powers q o),
      phaseBoundary q (r240Powers q n), (q.2+q.2)*phaseImbalance (r240Powers q n)]) hc

theorem actualPhaseFlux_telescope (b n : TreeN) :
    (cl104S b+cl104S b)*phaseImbalanceSum (ffFoilAdjacentCoord b) n =
      phaseBoundary (ffFoilAdjacentCoord b) (r240Powers (ffFoilAdjacentCoord b) o) +
        -(phaseBoundary (ffFoilAdjacentCoord b) (r240Powers (ffFoilAdjacentCoord b) n)) :=
  phaseFlux_telescope _ (cl104_unit b) n

def weightedPhaseImbalanceSum (q : r173RotationCoord) (mass : TreeN → F) : TreeN → F
  | .nil => 𝟘
  | .cons _ n => weightedPhaseImbalanceSum q mass n +
      mass n * phaseImbalance (r240Powers q n)

def phaseMassVariation (q : r173RotationCoord) (mass : TreeN → F) : TreeN → F
  | .nil => 𝟘
  | .cons _ n => phaseMassVariation q mass n +
      (mass (su n) + -mass n) * phaseBoundary q (r240Powers q (su n))

theorem weightedPhaseFlux_telescope (q : r173RotationCoord) (hq : r173RotationUnit q)
    (mass : TreeN → F) (n : TreeN) :
    (q.2+q.2)*weightedPhaseImbalanceSum q mass n =
      (mass o * phaseBoundary q (r240Powers q o) +
        -(mass n * phaseBoundary q (r240Powers q n))) + phaseMassVariation q mass n := by
  induction n with
  | nil =>
    change (q.2+q.2)*𝟘 =
      (mass o * phaseBoundary q (r240Powers q o) +
        -(mass o * phaseBoundary q (r240Powers q o))) + 𝟘
    rw [mul_zero,add_neg_cancel,add_zero]
  | cons u n ih =>
    cases u
    let a := mass o * phaseBoundary q (r240Powers q o)
    let t := phaseBoundary q (r240Powers q n)
    let t' := phaseBoundary q (r240Powers q (su n))
    let g := phaseMassVariation q mass n
    let y := phaseImbalance (r240Powers q n)
    change (q.2+q.2)*(weightedPhaseImbalanceSum q mass n + mass n*y) =
      (a + -(mass (su n)*t')) + (g + (mass (su n) + -mass n)*t')
    rw [left_distrib,ih]
    change ((a + -(mass n*t)) + g) + (q.2+q.2)*(mass n*y) =
      (a + -(mass (su n)*t')) + (g + (mass (su n) + -mass n)*t')
    have ht : t' = t + -((q.2+q.2)*y) := phaseBoundary_step q _ hq
    have hu : (q.2+q.2)*(mass n*y) = mass n*(t + -t') := by
      rw [ht]
      let m := v₀
      let z := v₁
      let f := v₂
      let r := v₃
      have hc : polyCheck (f*(m*z)) (m*(r + -(r + -(f*z)))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [mass n,y,q.2+q.2,t]) hc
    rw [hu]
    let aa := v₀
    let tt := v₁
    let uu := v₂
    let gg := v₃
    let mm := PE.var (su (su (su (su o))))
    let nn := PE.var (su (su (su (su (su o)))))
    have hc : polyCheck (((aa + -(mm*tt)) + gg) + mm*(tt+ -uu))
      ((aa + -(nn*uu)) + (gg + (nn+ -mm)*uu)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,t,t',g,mass n,mass (su n)]) hc

#print axioms phaseBoundary_step
#print axioms actualRegisterImbalance
#print axioms phaseBoundary_pythagoras
#print axioms phaseFlux_telescope
#print axioms actualPhaseFlux_telescope
#print axioms weightedPhaseFlux_telescope
end LocalStar.Rootless.EFBridge
