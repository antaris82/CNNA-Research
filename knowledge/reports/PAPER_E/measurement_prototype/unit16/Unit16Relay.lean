import Unit16Fringe
import Unit16FCoherence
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

open Cascade (path keep drive extend finished single_path markers repeated reservesTotal pure_debit)

def readout (m : TreeN) (x : Bank p u) := drive p g m (extend p m x)
def marked (m : TreeN) (x : Bank p u) := path p true (s m) (wire p g 𝟙 𝟙 x.2)

theorem line {m j : TreeN} (h : TreeN.PathLT j (s m)) (x : Bank p u) :
    keep p (s m) j (readout p g m x) = marked p g m x := by
  have he : readout p g m x = finished p m (wire p g 𝟙 𝟘 x.1) (wire p g 𝟙 𝟙 x.2) := Cascade.drive_route p g m x.1 x.2
  rw [he]
  cases j with
  | nil => rfl
  | cons i j =>
    cases i
    have hi := TreeN.lt_of_succ_le (TreeN.le_of_lt_succ h)
    exact Prod.ext (single_path p m j hi _).1 (single_path p m j hi _).2

theorem single (m : TreeN) (x : Bank p u) :
    Cascade.weight p (s m) (marked p g m x) = kernel p o x.2 x.2 := by
  rw [Cascade.weight,marked,Cascade.path_pair]
  exact congrArg (fun z : C => J*z.1) (wire_pair p g 𝟙 𝟙 x.2 x.2)

theorem paired {m j k : TreeN} (h : TreeN.PathLT j (s m)) (l : TreeN.PathLT k (s m))
    (x : Bank p u) :
    Cascade.weight p (s m) (keep p (s m) k (keep p (s m) j (readout p g m x))) = kernel p o x.2 x.2 := by
  have e : keep p (s m) k (marked p g m x) = marked p g m x := (single_path p _ _ l _).2
  rw [line p g h,e,single]

theorem amplified (m : TreeN) (x : Bank p u) :
    markers p m (readout p g m x) = TreeR.natR m * kernel p o x.2 x.2 := by
  refine repeated _ _ _ (fun j h => ?_)
  rw [Cascade.onWeight,line p g (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt h)),single]

def processed (m n : TreeN) (x : Bank p u) := readout p g m (Transport.pre p u (run p g n x))

theorem interferometer (m n : TreeN) :
    let x := packet p g O.1 O.2
    let y := processed p g m n x
    markers p m y = TreeR.natR m * (contrast * ((𝟙 + -residual n)+(𝟙 + -residual n))) ∧
    markers p m y + reservesTotal p g m y =
      reservesTotal p g m (extend p m (Transport.pre p u (run p g n x))) ∧
    form p (s m) y y = form p u x x := by
  refine ⟨?_,pure_debit p g m _,?_⟩
  · rw [processed,amplified]
    exact congrArg (fun z : F => TreeR.natR m*z) (fringe p g n)
  · rw [processed,readout,(Cascade.reversible p g m).inner,(Cascade.linear_extension p m).2.2,
       (Transport.pre_iso p u).inner,(reversible p g n).inner]

end CNNA.PaperEUnit.Exchange
