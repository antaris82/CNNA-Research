import Unit16AComplex
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

def stage (f : Bank p u → Bank p u) (x : State p) : State p := (x.1,f x.2)
def chain (f : Bank p u → Bank p u) := stage f ∘ transfer r g
def unchain (h : Bank p u → Bank p u) := transfer r g ∘ stage h

theorem extended {f h : Bank p u → Bank p u} (hf : Iso p u f h) :
    Unitary (stage f) (stage h) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
  · exact Prod.ext rfl (hf.back _)
  · exact Prod.ext rfl (hf.forth _)
  · exact Prod.ext rfl (hf.sum _ _)
  · exact Prod.ext rfl (hf.scalar _ _)
  · dsimp only [herm,stage]
    rw [hf.inner]

theorem composed {f j h k : State p → State p}
    (hf : Unitary f h) (hj : Unitary j k) : Unitary (j ∘ f) (h ∘ k) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
  · rw [Function.comp_apply,Function.comp_apply,hj.back,hf.back]
  · rw [Function.comp_apply,Function.comp_apply,hf.forth,hj.forth]
  · rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,hf.sum,hj.sum]
  · rw [Function.comp_apply,Function.comp_apply,hf.scalarLaw,hj.scalarLaw]
  · rw [Function.comp_apply,Function.comp_apply,hj.inner,hf.inner]

theorem chained {f h : Bank p u → Bank p u} (hf : Iso p u f h) :
    Unitary (chain r g f) (unchain r g h) :=
  composed (unitary r g) (extended hf)

end CNNA.PaperEUnit.Arrival
