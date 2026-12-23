import Unit16LProject
import Unit16Cell
import Unit16FCopy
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

def labelled (x : Bank p u) := Tag.flip p g (x,Cascade.vac p u)
def amplify (d : TreeN) (x : Bank p u) := Cascade.spread p d (labelled p g x)

theorem faithful (d : TreeN) (x y : Bank p u) :
    form p (s (s d)) (amplify p g d x) (amplify p g d y) = form p u x y := by
  rw [amplify,amplify,Cascade.spread_pair,labelled,labelled]
  refine ((Tag.reversible p g).inner (x,Cascade.vac p u) (y,Cascade.vac p u)).trans ?_
  change join (form p u x y) (form p u (Cascade.vac p u) (Cascade.vac p u)) = _
  rw [Cascade.vac_inner]
  exact Prod.ext (add_zero _) (add_zero _)

theorem calibrated {v w : H p} (hv : Span p g True v) (hw : Span p g True w) (a b : F) :
    Cascade.weight p u (labelled p g (arm p v a,arm p w b)).2 =
      meter p g u (arm p v a,arm p w b) := by
  refine (congrArg (Cascade.weight p u) (Tag.second p g v w a b)).trans ?_
  change J*((form p o (arm p (orth p g v) a) (arm p (orth p g v) a)).1 +
    (form p o (arm p (orth p g w) b) (arm p (orth p g w) b)).1) =
      meter p g o (arm p v a) + meter p g o (arm p w b)
  rw [left_distrib,arm_meter,arm_meter]
  exact congr (congrArg (fun z : F => (z + ·)) (arm_snapshot p g hv a)) (arm_snapshot p g hw b)

theorem signal (a b : F) (t : TreeN) :
    Cascade.weight p u (labelled p g (outputState p g a b t)).2 = light p g a b t := by
  rw [light,branches]
  exact calibrated p g (.ready trivial) (driven_live p g t).1 a b

theorem level_gain (a b : F) (t d : TreeN) :
    Cascade.tally p d (amplify p g d (outputState p g a b t)) =
      TreeR.natR (s d)*light p g a b t := by
  rw [amplify,Cascade.copy_gain,signal]

end CNNA.PaperEUnit.Exchange
