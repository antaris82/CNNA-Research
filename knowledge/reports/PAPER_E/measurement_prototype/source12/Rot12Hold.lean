import Rot12Gap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
open CNNA.PaperFNativeSampling CNNA.PaperEPrototype
namespace CNNA.PaperESource

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "X" => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => ffPairedLateralStep p c.g
local notation "Fwd" => ffLateralLimit
local notation "Y" => ffLateralIn

def reverseHold (x : V p) : V p := Fwd p g true (Fwd p h true x)

theorem hold_inverse (x : V p) :
    reverseHold p c (U x) = x ∧ U (reverseHold p c x) = x := by
    unfold reverseHold ffPairedLateralStep
    constructor
    · rw [show Fwd p h true (Fwd p h false _) = _ from ff_lateral_limit_inverse p h false _]
      exact ff_lateral_limit_inverse p g false x
    · rw [show Fwd p g false (Fwd p g true _) = _ from ff_lateral_limit_inverse p g true _]
      exact ff_lateral_limit_inverse p h true x

theorem hold_pair (x y : V p) : B p (U x) (U y) = B p x y := by
    unfold ffPairedLateralStep
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair]

theorem hold_read (x y z : V p) (e : U y = z) : B p z (U x) = B p y x := by
    rw [← e,hold_pair]

theorem free_mode (f : FFLateralSite) (k : Child (r248Arity f.arity))
    (ho : k.idx ≠ f.out.idx) (hi : k.idx ≠ f.inlet.idx) (j : TreeN) :
    Fwd p f false (mode p f k j) = mode p f k j := by
    have e := ff_lateral_other_cut_fixed p f false k ho hi (mode p f k j)
    have hq : omegaHaarCompletion_reminimize p (ffBufferRead f.node f.arity k) (mode p f k j) =
       mode p f k j := ff_buffer_read_same p f.node f.arity k j
    rw [hq] at e
    exact e

theorem hold_bank (x : V p) : bank p c (U x) = bank p c x := by
    refine Prod.ext (hold_read p c _ _ _ ?_) (hold_read p c _ _ _ ?_)
    · exact (congrArg (Fwd p h false) (free_mode p g _ c.ko c.ki o)).trans
        (free_mode p h _ c.lo c.li o)
    · exact (congrArg (Fwd p h false) (free_mode p g _ c.fo c.fi o)).trans
        (free_mode p h _ c.so c.si o)

theorem hold_inlet (x : V p) (j : TreeN) : inlet p c (U x) j = inlet p c x (s j) := by
    cases j with
    | nil =>
      have e := ff_paired_step_synchronous p c.g o
      exact Prod.ext (hold_read p c x _ _ e.1) (hold_read p c x _ _ e.2.1)
    | cons d j =>
      cases d
      have l : U (Y p g (s j)) = Y p g j :=
        (congrArg (Fwd p h false) (ff_lateral_limit_arrows p g j).2.2.1).trans
           (free_mode p h _ c.g.inOut c.g.inIn j)
      have t : U (Y p h (s j)) = Y p h j :=
        (congrArg (Fwd p h false) (free_mode p g _ (Ne.symm c.g.outIn) (Ne.symm c.g.inIn) (s j))).trans
           (ff_lateral_limit_arrows p h j).2.2.1
      exact Prod.ext (hold_read p c x _ _ l) (hold_read p c x _ _ t)

theorem hold_fresh (x : V p) : tape p c (U x) o = inlet p c x o := by
    have e := ff_paired_step_synchronous p c.g o
    exact Prod.ext (hold_read p c x _ _ e.2.2.1) (hold_read p c x _ _ e.2.2.2)

theorem hold_kept (x : V p) (j : TreeN) : tape p c (U x) (s j) = tape p c x j := by
    have e := ff_paired_step_synchronous p c.g (s j)
    exact Prod.ext (hold_read p c x _ _ e.2.2.1) (hold_read p c x _ _ e.2.2.2)

end CNNA.PaperESource
