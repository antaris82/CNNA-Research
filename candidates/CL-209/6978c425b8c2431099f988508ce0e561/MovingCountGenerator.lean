import CountGeneratorBank
import MovingR249Generator
import SuccessorSpareFrame

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MovingCountGenerator
open Energy ChordGenerator PolyId MovingR249Generator

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffFoilAdjacentChart
local notation "d" => r86C_haarDist
local notation "SD" => r73HaarSqDist
local notation "R" => doubleResponse
local notation "Cut" => OmegaHaarAnchorIndex
local notation "twoF" => ((𝟙 : F)+𝟙)
local notation "v₀" => PE.var o
local notation "v₁" => PE.var (s o)
local notation "v₂" => PE.var (s (s o))
local notation "v₃" => PE.var (s (s (s o)))

private theorem chart_euler (p : N) (k : TreeN) (port : Child (r248Arity k)) (x y h e : F) :
    X p k port (x+(h*e)*y) (y + -((h*e)*x)) =
      A p (X p k port x y) (S p h (X p k port (e*y) (-(e*x)))) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [SuccessorSpareFrame.chart_form,SuccessorSpareFrame.chart_form p k port x y,
    SuccessorSpareFrame.chart_form p k port (e*y) (-(e*x))]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  let u := PE.var (s (s (s (s o))))
  let v := PE.var (s (s (s (s (s o)))))
  exact polyCheck_sound (ρ := lookup [x,y,h,e,B p z (SuccessorSpareFrame.base p k port),
    B p z (SuccessorSpareFrame.detail p k port)]) (show
    polyCheck ((v₀+(v₂*v₃)*v₁)*u+(v₁ + -((v₂*v₃)*v₀))*v)
      ((v₀*u+v₁*v)+v₂*((v₃*v₁)*u+(-(v₃*v₀))*v)) = true by decide +kernel)

private theorem quotient_euler (p : N) (k : TreeN) (port : Child (r248Arity k))
    (r h : F) (hr : r*h = 𝟙) (u v : H p) :
    D p (quotient p k port r u) v =
      S p r (D p (R p k port u) (A p u (S p h v))) := by
  unfold quotient
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right]
  let a := B p z (R p k port u)
  let b := B p z u
  let c := B p z v
  let w := PE.var (s (s (s (s o))))
  have he : r*(a + -(b+h*c)) = r*(a + -b) + -((r*h)*c) :=
    polyCheck_sound (ρ := lookup [r,a,b,h,c]) (show
      polyCheck (v₀*(v₁ + -(v₂+v₃*w))) (v₀*(v₁ + -v₂) + -((v₀*v₃)*w)) = true by decide +kernel)
  change r*(a + -b) + -c = r*(a + -(b+h*c))
  rw [he,hr,one_mul]

theorem matched_count_transport (p : N) (ref k : TreeN) (rp : Child (r248Arity ref))
    (kp : Child (r248Arity k)) (x y η : F) (n : Q) (j : TreeN)
    (hn : 𝟘 < n) (hr : r249P ref = n*n) (hk : n*n*n ≤ r249P k*r249P k)
    (h₁ : ChordRateMatching.rate ref k + -CountGeneratorBank.countRate n j ≤ CountGeneratorBank.countCap n)
    (h₂ : CountGeneratorBank.countRate n j + -ChordRateMatching.rate ref k ≤ CountGeneratorBank.countCap n)
    (z : H p) (hz : d p z (X p k kp x y) ≤ η) :
    SD p (quotient p k kp (reciprocalTick ref) z)
      (X p k kp (CountGeneratorBank.countRate n j*y) (-(CountGeneratorBank.countRate n j*x))) ≤
      omegaRealTwo*perturbCap (reciprocalTick ref) η+
      omegaRealTwo*(CountGeneratorBank.totalCap n*(x*x+y*y)) := by
  apply transported_target p k kp (reciprocalTick ref) η _ z (X p k kp x y) _ hz
  unfold r73HaarSqDist
  rw [quotient_euler p k kp (reciprocalTick ref) (tick ref) (reciprocal_tick ref rp),
    ← chart_euler p k kp x y (tick ref) (CountGeneratorBank.countRate n j)]
  exact CountGeneratorBank.local_count_generator p ref k rp kp x y n j hn hr hk h₁ h₂

end LocalStar.Rootless.MovingCountGenerator
