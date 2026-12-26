import Phase3_0263.FixedCarrierChordScale
import Phase3_0263.NativePhaseMetric

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NativePhaseMetric
namespace LocalStar.Rootless.FixedPhaseRotor
open EdgeReturn FixedEdgePhase FixedEdgePhaseLimit StarCompression VisibleStride

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "P" => r240Powers
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "half" => ofQ (eps (K := QStar) TreeN.one)

def base (u : F) : C := (𝟙 + -(t*u),t*r84C_sqrtR (u*(𝟙 + -u)))
def rotor (u : F) : C := M (base u) (base u)

theorem base_unit (u : F) (hu : 𝟘 ≤ u) (hu' : u ≤ 𝟙) : r173RotationUnit (base u) := by
  have h := r84C_sqrtR_square (u*(𝟙 + -u)) (c109_mul_nonneg hu (c109_sub_nonneg_of_le hu'))
  unfold r173RotationUnit r173RotationNorm base
  rw [← r84C_idP,h]
  change (𝟙 + -((𝟙+𝟙)*u))*(𝟙 + -((𝟙+𝟙)*u)) + ((𝟙+𝟙)*(𝟙+𝟙))*(u*(𝟙 + -u)) = 𝟙
  let x := PE.var o
  let v := PE.one+PE.one
  exact polyCheck_sound (lookup [u]) (show polyCheck ((PE.one + -(v*x))*(PE.one + -(v*x))+(v*v)*(x*(PE.one + -x))) PE.one = true from by decide +kernel)

theorem rotor_unit (u : F) (hu : 𝟘 ≤ u) (hu' : u ≤ 𝟙) : r173RotationUnit (rotor u) :=
  r173Rotation_mul_unit _ _ (base_unit u hu hu') (base_unit u hu hu')

theorem rotor_real (u : F) (hu : 𝟘 ≤ u) (hu' : u ≤ 𝟙) : (rotor u).1 = 𝟙 + -((t*t*t)*(u*(𝟙 + -u))) := by
  have h := r84C_sqrtR_square (u*(𝟙 + -u)) (c109_mul_nonneg hu (c109_sub_nonneg_of_le hu'))
  change (𝟙 + -(t*u))*(𝟙 + -(t*u)) + -((t*r84C_sqrtR (u*(𝟙 + -u)))*(t*r84C_sqrtR (u*(𝟙 + -u)))) = _
  rw [← r84C_idP,h]
  change (𝟙 + -((𝟙+𝟙)*u))*(𝟙 + -((𝟙+𝟙)*u)) + -(((𝟙+𝟙)*(𝟙+𝟙))*(u*(𝟙 + -u))) = 𝟙 + -(((𝟙+𝟙)*(𝟙+𝟙)*(𝟙+𝟙))*(u*(𝟙 + -u)))
  let x := PE.var o
  let v := PE.one+PE.one
  exact polyCheck_sound (lookup [u]) (show polyCheck ((PE.one + -(v*x))*(PE.one + -(v*x)) + -((v*v)*(x*(PE.one + -x)))) (PE.one + -((v*v*v)*(x*(PE.one + -x)))) = true from by decide +kernel)

theorem trace_match (k m : TreeN) (hu : 𝟘 ≤ ofQ (gain k m)) (hu' : ofQ (gain k m) ≤ 𝟙) :
    stride (trace k m) = (rotor (ofQ (gain k m))).1+(rotor (ofQ (gain k m))).1 := by
  rw [rotor_real _ hu hu']
  unfold stride trace slope
  let x := PE.var o
  let v := PE.one+PE.one
  let r := v*(v*x + -PE.one)
  let z := PE.one + -((v*v*v)*(x*(PE.one + -x)))
  exact polyCheck_sound (lookup [ofQ (gain k m)]) (show polyCheck (r*r + -v) (z+z) = true from by decide +kernel)

theorem recurrence_match (k m : TreeN) (hu : 𝟘 ≤ ofQ (gain k m)) (hu' : ofQ (gain k m) ≤ 𝟙) (n : TreeN) :
    doubledCos (trace k m) n = (P (rotor (ofQ (gain k m))) n).1+(P (rotor (ofQ (gain k m))) n).1 := by
  let z := rotor (ofQ (gain k m))
  have hz : r173RotationUnit z := rotor_unit _ hu hu'
  have h := trace_match k m hu hu'
  have he (j : TreeN) : doubledCos (trace k m) j = (P z j).1+(P z j).1 ∧
      doubledCos (trace k m) (s j) = (P z (s j)).1+(P z (s j)).1 := by
    induction j with
    | nil =>
      constructor
      · exact doubled_zero _
      · rw [show s ([] : TreeN) = TreeN.one from rfl,doubled_one,r240_power_one]
        exact h
    | cons d j ih =>
      cases d
      change doubledCos (trace k m) (s j) = (P z (s j)).1+(P z (s j)).1 ∧ doubledCos (trace k m) (s (s j)) = (P z (s (s j))).1+(P z (s (s j))).1
      refine ⟨ih.2,?_⟩
      rw [doubled_recurrence,ih.2,ih.1,r240_trace_recurrence z hz,h]
  exact (he n).1

theorem cosine_power (k m : TreeN) (hu : 𝟘 ≤ ofQ (gain k m)) (hu' : ofQ (gain k m) ≤ 𝟙) (n : TreeN) :
    cosineRead k m n = (P (rotor (ofQ (gain k m))) n).1 := by
  unfold cosineRead
  rw [recurrence_match k m hu hu']
  let x := (P (rotor (ofQ (gain k m))) n).1
  change half*(x+x) = x
  rw [left_distrib,← right_distrib]
  rw [show half+half = (𝟙 : F) from c109_half_double,one_mul]

end LocalStar.Rootless.FixedPhaseRotor
