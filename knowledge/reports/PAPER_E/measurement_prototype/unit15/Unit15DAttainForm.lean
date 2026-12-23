import Unit15Optimal
import Unit15Observable
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Detector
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
variable (p : N) (g : FFLateralSite)
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "K" => kernel
theorem nonnegative (n : TreeN) (x : Bank p n) : 𝟘 ≤ K p n x x := by
  apply r84C_mul_nonneg (TreeR.le_of_lt c109_half_pos)
  induction n with
  | nil =>
    change V p at x
    change 𝟘 ≤ (externalHermitian p x x).1
    rw [externalHermitian_coordinates]
    dsimp only
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    have h := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p x.1)
      (omegaHaarCompletion_energy_nonneg p x.2)
    rwa [add_zero] at h
  | cons h n ih =>
    have hu := TreeR.add_le_add (ih x.1) (ih x.2)
    rw [add_zero] at hu
    exact hu

theorem symmetry (n : TreeN) (x y : Bank p n) :
    form p n x y = r173RotationInv (form p n y x) := by
  induction n with
  | nil => exact externalHermitian_symmetry p y x
  | cons h n ih =>
    change join (form p n x.1 y.1) (form p n x.2 y.2) =
      r173RotationInv (join (form p n y.1 x.1) (form p n y.2 x.2))
    rw [ih x.1,ih x.2]
    simp only [join,r173RotationInv,neg_add]

theorem symmetric (n : TreeN) (x y : Bank p n) : K p n x y = K p n y x := by
  rw [kernel,kernel,symmetry p n x y]
  rfl

theorem linear (n : TreeN) (x y z : Bank p n) :
    K p n x (addBank p n y z) = K p n x y + K p n x z := by
  rw [kernel,kernel,kernel,← left_distrib]
  apply congrArg (J * ·)
  induction n with
  | nil =>
    change V p at x y z
    change (externalHermitian p x (plus p y z)).1 =
       (externalHermitian p x y).1 + (externalHermitian p x z).1
    simp only [externalHermitian_coordinates,plus,omegaHaarCompletion_pair_add_right]
    exact add_add_add_comm _ _ _ _
  | cons h n ih =>
    change (form p n x.1 (addBank p n y.1 z.1)).1 + (form p n x.2 (addBank p n y.2 z.2)).1 =
       ((form p n x.1 y.1).1 + (form p n x.2 y.2).1) + ((form p n x.1 z.1).1 + (form p n x.2 z.2).1)
    rw [ih,ih,add_add_add_comm]

theorem complex_scale (n : TreeN) (a : C) (x y : Bank p n) :
    form p n x (scale p a n y) = r173RotationMul a (form p n x y) := by
  induction n with
  | nil => exact externalHermitian_scalar_right p a x y
  | cons h n ih =>
    change join (form p n x.1 (scale p a n y.1)) (form p n x.2 (scale p a n y.2)) =
      r173RotationMul a (join (form p n x.1 y.1) (form p n x.2 y.2))
    rw [ih,ih]
    simp only [r173RotationMul,join,left_distrib,neg_add]
    exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

theorem weighted (n : TreeN) (a : F) (x y : Bank p n) :
    K p n x (scale p (a,𝟘) n y) = a * K p n x y := by
  rw [kernel,kernel,complex_scale]
  simp only [r173RotationMul,zero_mul,neg_zero,add_zero]
  exact mul_left_comm _ _ _
end CNNA.PaperEUnit.Detector
