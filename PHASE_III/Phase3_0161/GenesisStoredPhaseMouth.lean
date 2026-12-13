import Phase3_0161.GenesisStoredPhaseWitness

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "W" => R248Word TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "G" => omegaHaarCompletion_neg
local notation "J" => omegaHaarCompletion_add
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "F" => TreeR.ofQ
local notation "s" => TreeN.succ
local notation "n0" => TreeN.zero
local notation "n1" => TreeN.one
local notation "n2" => TreeN.two
local notation "n3" => s n2
local notation "n4" => s n3
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "e" => p3daBinaryMode
local notation "M" => ffAutoDualMark
local notation "Y" => (fun w : W => c₁::w)
local notation "R" => omegaHaarCompletion_reflection

set_option maxRecDepth 8000
set_option maxHeartbeats 600000


def ffStoredMouthRoot : W := [c₀,c₀,c₀]

def ffStoredMouthReflect (z : TreeZ) (x : H (O z)) : H (O z) :=
    R (O z) (ffStoredPhaseCut (O z) ffStoredMouthRoot) x

theorem ff_stored_mouth_left (z : TreeZ) :
    M z false n0 = e (O z) (Y ffStoredMouthRoot) := by
    unfold ffAutoDualMark ffDualMark
    rw [ite_eq_right (by decide : false ≠ true)]
    rfl

theorem ff_stored_mouth_right (z : TreeZ) :
    M z true n0 = p3cvT (O z) ffStoredMouthRoot (e (O z) ffStoredMouthRoot) := by
    unfold ffAutoDualMark ffDualMark
    rw [ite_eq_left rfl]
    rfl

theorem ff_stored_mouth_read (z : TreeZ) :
    B (O z) (M z false n0) (ffStoredMouthReflect z (M z false n0)) = ffStoredOwnReadScalar ∧
    B (O z) (M z false n0) (ffStoredMouthReflect z (M z true n0)) = ffStoredCrossReadScalar := by
    rw [ff_stored_mouth_left z,ff_stored_mouth_right z]
    unfold ffStoredMouthReflect
    exact ff_stored_phase_named_reads (O z) ffStoredMouthRoot

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ff_stored_mouth_left
#print axioms LocalStar.Rootless.ff_stored_mouth_right
#print axioms LocalStar.Rootless.ff_stored_mouth_read
