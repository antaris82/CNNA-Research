import Rot13Port
import Pilot12Emitter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype CNNA.PaperETemporal CNNA.PaperEScreen CNNA.NullScreen
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperERotor

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "V" => R175Coordinates
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => omegaHaarCompletion_pair
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => omegaHaarCompletion_responseIterate
local notation "R" => ffFoilAdjacentNormalizer o

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open CNNA.PaperEPilot

/-- Swap the two actual reflection factors. The mirror is exact on all Ω states. -/
theorem reverse_axis (p : N) (v : H p) (k : TreeN) :
    W p B A k (axis p v) = axis p (W p A B k v) := by
  induction k with
  | nil => rfl
  | cons i k ih =>
    cases i
    change W p B A (s k) _ = axis p (W p A B (s k) v)
    rw [omegaHaarCompletion_responseIterate_succ,omegaHaarCompletion_responseIterate_succ,ih]
    unfold axis omegaHaarCompletion_responseStep
    rw [omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution]

def oriented (p : N) (x y : H p) := P p (J p x) y

theorem measure (p : N) (v w : C) :
    oriented p (plane p v) (plane p w) = -v.2*w.1 + v.1*w.2 := by
  rw [oriented,J_plane]
  exact port_inner p (-v.2) v.1 w.1 w.2

theorem flipped (p : N) (v w : C) :
    oriented p (axis p (plane p v)) (axis p (plane p w)) =
    -(oriented p (plane p v) (plane p w)) := by
  rw [axis_plane,axis_plane,measure,measure]
  simp only [r173RotationInv,neg_mul,mul_neg,neg_neg,neg_add]

theorem signed_step (p : N) (v : C) :
    oriented p (plane p v) (U p A B (plane p v)) = O.2*D v := by
  rw [on_plane,measure]
  let a := PE.var o
  let b := PE.var u
  let x := PE.var TreeN.two
  let y := PE.var (s TreeN.two)
  exact polyCheck_sound (lookup [O.1,O.2,v.1,v.2]) (show polyCheck
    (-y*(a*x + -(b*y)) + x*(b*x+a*y)) (b*(x*x+y*y)) = true from by decide +kernel)

def reversePilot (p : N) (k : TreeN) := W p B A k (startPort p)

theorem view (p : N) (k : TreeN) : pilot p k = plane p (z k) := by
  rw [port_run,free,turn,r173Rotation_mul_one]
  rfl

theorem opposite_view (p : N) (k : TreeN) : reversePilot p k = axis p (pilot p k) := by
  have hh : axis p (startPort p) = startPort p := by
    change axis p (plane p (𝟙,𝟘)) = plane p (𝟙,𝟘)
    rw [axis_plane]
    simp only [r173RotationInv,neg_zero]
  rw [port_run]
  exact (congrArg (W p B A k) hh.symm).trans (reverse_axis p (startPort p) k)

theorem identical_tests (p : N) (k : TreeN) (arm : Bool) :
    (extract p (reversePilot p k)).2*(extract p (reversePilot p (s k))).2 =
      bias p (pilot p k) ∧
    deposit arm (extract p (reversePilot p k)) = deposit arm (extract p (pilot p k)) := by
  rw [law,opposite_view,opposite_view,view,view,axis_plane,axis_plane,
    read_plane,read_plane,read_plane]
  cases arm <;> simp only [r173RotationInv,deposit,sample,Bool.false_eq_true,ite_true,
    ite_false,neg_mul,mul_neg,neg_neg,eq_self, and_self]

theorem distinct_sense (p : N) (k : TreeN) :
    oriented p (pilot p k) (pilot p (s k)) = O.2 ∧
    oriented p (reversePilot p k) (reversePilot p (s k)) = -O.2 ∧
    𝟘 < O.2 := by
  have hh : oriented p (plane p (z k)) (plane p (z (s k))) = O.2 := by
    have hu : D (z k) = 𝟙 := CNNA.PaperFNativeBinary.phase_unit apparatus.out k
    rw [CNNA.PaperETemporal.advance apparatus.out,← on_plane,signed_step,hu,mul_one]
  rw [opposite_view,opposite_view,view,view,flipped,hh]
  exact ⟨rfl,rfl,sine_pos⟩

end CNNA.PaperERotor
