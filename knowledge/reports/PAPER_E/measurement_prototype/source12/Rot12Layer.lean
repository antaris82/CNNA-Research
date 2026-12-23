import SixArmInput
import CellLinear
import Trajectory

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

def waiting (c : Site) : Site where
    g := {
        first := { c.g.first with inlet := c.k, separate := Ne.symm c.ko }
        secondOut := c.g.secondOut
        secondIn := c.l
        secondSeparate := Ne.symm c.so
        outOut := c.g.outOut
        outIn := Ne.symm c.fo
        inOut := c.lo
        inIn := c.sep
    }
    k := c.g.first.inlet
    ko := Ne.symm c.g.first.separate
    ki := Ne.symm c.ki
    lo := c.g.inOut
    li := Ne.symm c.fi
    l := c.g.secondIn
    fo := Ne.symm c.g.outIn
    fi := Ne.symm c.li
    so := Ne.symm c.g.secondSeparate
    si := Ne.symm c.si
    sep := c.g.inIn

variable (p : N) (c : Site)
local notation "Y" => ffLateralIn

theorem finite_add (z : C) (h : r173RotationUnit z) (n : TreeN) (x y : V p) :
    layer p c 𝟘 z (window n) (A p x y) =
      A p (layer p c 𝟘 z (window n) x) (layer p c 𝟘 z (window n) y) := by
    apply omegaHaarCompletion_pair_ext p
    intro k
    have hh := layer_inverse p c 𝟘 _ (r173Rotation_inv_unit z h) (window n) (nodup n) k
    have he : r173RotationInv (r173RotationInv z) = z := Prod.ext rfl (neg_neg _)
    rw [he] at hh
    rw [← hh,omegaHaarCompletion_pair_add_right,layer_pair p c 𝟘 z h,
        layer_pair p c 𝟘 z h,layer_pair p c 𝟘 z h,omegaHaarCompletion_pair_add_right]

section
variable (a b : CSeq QStar) (hz : r173RotationUnit (coord a b))
local notation "T" => limitLayer p c false a b hz

theorem layer_add (x y : V p) : T (A p x y) = A p (T x) (T y) :=
  p3h_limit_add p _ _ _ _ _ _ (layer_limit p c false a b hz x)
    (layer_limit p c false a b hz y) (layer_limit p c false a b hz (A p x y))
    (fun n => finite_add p c _ hz n x y)

theorem layer_zero : T (Z p) = Z p := by
    apply omegaHaarCompletion_limit_unique p _ _ _ (layer_limit p c false a b hz (Z p))
    apply p3c_eventual_constant_converges p _ _ o
    intro n _
    exact layer_fixed p c _ _ _ _ (read_zero p c)

theorem layer_energy (x : V p) : E p (T x) = E p x := by
    have h := limit_distance p c false a b hz x (Z p)
    rw [layer_zero p c a b hz,r73HaarSqDist,r73HaarSqDist,
      p3gp_difference_zero_right,p3gp_difference_zero_right] at h
    exact h

theorem plane_pair (x y : V p) : B p (T x) (T y) = B p x y := by
    unfold omegaHaarCompletion_pair
    rw [← layer_add,layer_energy,layer_energy,layer_energy]

local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => limitLayer p (waiting c) false a b hz

theorem off (x w : V p) (e : ∀ i, B p w (Y p g i) = 𝟘 ∧ B p w (Y p h i) = 𝟘) :
    B p w (U x) = B p w x := by
    apply p3g_pair_eventually_constant p _ _ _ (layer_limit p (waiting c) false a b hz x) _ o
    intro n _
    have hf : layer p (waiting c) 𝟘 (coord a b) (window n) w = w := by
        apply layer_fixed
        intro j
        unfold cell probe
        rw [add_zero]
        exact Prod.ext (e (address j)).1 (e (address j)).2
    have hp := layer_pair p (waiting c) 𝟘 _ hz (window n) w x
    rw [hf] at hp
    exact hp

theorem layer_inlet (x : V p) (j : TreeN) :
    inlet p c (U x) (s j) = M (coord a b) (inlet p c x (s j)) := by
    have t := layer_read p (waiting c) false a b hz x (decode j)
    change probe p (waiting c) 𝟘 _ _ = M _ (probe p (waiting c) 𝟘 _ _) at t
    unfold probe right left at t
    rw [add_zero,address_decode] at t
    rw [omegaHaarCompletion_pair_comm _ (U x),omegaHaarCompletion_pair_comm _ (U x),
        omegaHaarCompletion_pair_comm _ x,omegaHaarCompletion_pair_comm _ x] at t
    exact t

theorem spectators (x : V p) :
    bank p c (U x) = bank p c x ∧ tape p c (U x) = tape p c x ∧
    inlet p c (U x) o = inlet p c x o := by
    refine ⟨Prod.ext ?_ ?_,?_,Prod.ext ?_ ?_⟩
    · exact off p c a b hz _ _ (fun j => ⟨cl104_gUW p g c.k c.ki j,cl104_gUW p h c.k c.li j⟩)
    · exact off p c a b hz _ _ (fun j => ⟨cl104_gUW p g c.l c.fi j,cl104_gUW p h c.l c.si j⟩)
    · funext i
      exact Prod.ext
        (off p c a b hz _ _ (fun j => ⟨disjoint_tape p g i (s j),(other_tape p c i (s j)).1⟩))
        (off p c a b hz _ _ (fun j => ⟨(other_tape p c i (s j)).2,disjoint_tape p h i (s j)⟩))
    · exact off p c a b hz _ _ (fun j => ⟨cl104_gVW p g o j,apart p c o (s j)⟩)
    · exact off p c a b hz _ _ (fun j =>
        ⟨(omegaHaarCompletion_pair_comm _ _ _).trans (apart p c (s j) o),cl104_gVW p h o j⟩)

end
end CNNA.PaperESource
