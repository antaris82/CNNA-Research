import Phase3_0268.CellGlobalOrbit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
namespace CNNA.CellLinear

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "D" => r73HaarSqDist
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable (p : N) (c : Site)
section Finite

variable (w : TreeN) (z v : C) (hz : G z) (hv : G v)
local notation "W" => word p c w z v
local notation "V" => backWord p c w z v
include hz hv

theorem word_adjoint (x y : H p) : B p x (W y) = B p (V x) y := by
    have h := word_pair p c w z v hz hv (V x) y
    rw [(word_inverse p c w z v hz hv x).2] at h
    exact h

theorem word_add (x y : H p) : W (A p x y) = A p (W x) (W y) := by
    apply omegaHaarCompletion_pair_ext p
    intro k
    rw [word_adjoint p c w z v hz hv,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        word_adjoint p c w z v hz hv,word_adjoint p c w z v hz hv]

theorem word_scale (r : F) (x : H p) : W (S p r x) = S p r (W x) := by
    apply omegaHaarCompletion_pair_ext p
    intro k
    rw [word_adjoint p c w z v hz hv,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        word_adjoint p c w z v hz hv]

theorem word_zero : W (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro k
    rw [word_adjoint p c w z v hz hv,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]

end Finite

variable (a b u v : CSeq QStar) (hz : G (coord a b)) (hv : G (coord u v))
local notation "T" => step p c a b u v hz hv

theorem linear_add (x y : H p) : T (A p x y) = A p (T x) (T y) :=
    p3h_limit_add p _ _ _ _ _ _ (word_limit p c a b u v hz hv x)
        (word_limit p c a b u v hz hv y) (word_limit p c a b u v hz hv (A p x y))
        (fun w => word_add p c w _ _ hz hv x y)

theorem linear_scale (r : F) (x : H p) : T (S p r x) = S p r (T x) :=
    p3h_limit_scale p r _ _ _ _ (word_limit p c a b u v hz hv x)
        (word_limit p c a b u v hz hv (S p r x)) (fun w => word_scale p c w _ _ hz hv r x)

theorem zero : T (Z p) = Z p := by
    have h := word_limit p c a b u v hz hv (Z p)
    exact omegaHaarCompletion_limit_unique p _ _ _ h
        (p3c_eventual_constant_converges p _ _ TreeN.zero (fun w _ => word_zero p c w _ _ hz hv))

theorem energy (x : H p) : E p (T x) = E p x := by
    have h := isometry p c a b u v hz hv x (Z p)
    rw [zero p c a b u v hz hv,r73HaarSqDist,r73HaarSqDist,p3gp_difference_zero_right,p3gp_difference_zero_right] at h
    exact h

theorem pair (x y : H p) : B p (T x) (T y) = B p x y := by
    unfold omegaHaarCompletion_pair
    rw [← linear_add p c a b u v hz hv,energy p c a b u v hz hv,energy p c a b u v hz hv,energy p c a b u v hz hv]

end CNNA.CellLinear
