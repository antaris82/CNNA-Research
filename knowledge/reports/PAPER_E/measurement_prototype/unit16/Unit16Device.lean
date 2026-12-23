import Unit16Paid
import Unit16FFold
import Unit16Ages
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.DotActiveDetector CNNA.PaperFNativeBinary CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEUnit.Exchange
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
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "O" => ffFoilAdjacentCoord o
local notation "W" => ofQ quarterQ
local notation "Y" => ofQ threeQuarterQ
variable (p : N) (g : FFLateralSite)

def device (d t : TreeN) := Cascade.copyRun p d ∘ Cascade.fold p d (select p g t)
def inverse (d t : TreeN) := Cascade.fold p d (deselect p g t) ∘ Cascade.copyUndo p d

theorem unitary_device (d t : TreeN) : Iso p (s (s d)) (device p g d t) (inverse p g d t) :=
  Transport.cascade_iso (Cascade.copy_iso p d) (Cascade.fold_iso p d (select_iso p g t))

theorem prepare (d t : TreeN) (x : Bank p u) :
    device p g d t (initial p d x) = amplify p g d (run p g t x) := by
  have he := (Cascade.fold_pad p d (select_iso p g t) (x,Cascade.vac p u)).trans
    (congrArg (Cascade.pad p d) (selected p g t x))
  exact congrArg (Cascade.copyRun p d) he

theorem returned (d t : TreeN) (x : Bank p u) :
    inverse p g d t (amplify p g d (run p g t x)) = initial p d x := by
  rw [← prepare,(unitary_device p g d t).back]

theorem account_device (d t : TreeN) (a b : F) :
    let x := initial p d (packet p g a b)
    let y := device p g d t x
    Cascade.tally p d x = 𝟘 ∧
    Cascade.tally p d y = TreeR.natR (s d)*light p g a b t ∧
    Cascade.tally p d y + Cascade.fuel p g d y = Cascade.fuel p g d x ∧
    kernel p (s (s d)) y y = a*a + b*b := by
  dsimp only
  rw [prepare]
  refine ⟨cold p d _,level_gain p g a b t d,paid p g d t _,?_⟩
  unfold kernel
  rw [faithful]
  exact whole p g a b t

theorem untriggered (d : TreeN) (a b : F) :
    Cascade.tally p d (device p g d o (initial p d (packet p g a b))) = 𝟘 := by
  rw [(account_device p g d o a b).2.1,weight,show stored p g o = 𝟘 from lamp_ready p g,
       mul_zero,mul_zero]

end CNNA.PaperEUnit.Exchange
