import Phase3_0267.TwoScales

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def world (k n : TreeN) : H :=
    PortBridge.run p g u (lobe k) (otherLobe k) (four+n)

def mark (x : H) (b : Bool) (j : TreeN) : Prop :=
    D x b j ≠ 𝟘 ∧ D x b (s j) ≠ 𝟘

def strip (x : H) (j : TreeN) :=
    [(D x false j, D x true j), (D x false (s j), D x true (s j))]

def localPart (x : H) (j : TreeN) : H :=
    ffDRPStoredTrain p g (ffDRPBurstAge j) (strip p x j)

theorem shift_read (x : H) (b : Bool) (j : TreeN) :
    D (T x) b (s j) = D x b j := by
    rw [ff_drp_exact_regional_update p g rfl]
    rfl

theorem shift_mark (x : H) (b : Bool) (j : TreeN) :
    mark p (T x) b (s j) ↔ mark p x b j := by
    rw [mark,mark,shift_read,shift_read]

theorem new_mark (x : H) (b : Bool) :
    mark p (T x) b o ↔ ffDRPSourceCoordinate p g x b ≠ 𝟘 ∧ D x b o ≠ 𝟘 := by
    rw [mark,shift_read,ff_drp_exact_regional_update p g rfl]
    rfl

theorem shift_strip (x : H) (j : TreeN) :
    strip p (T x) (s j) = strip p x j := by
    simp only [strip,shift_read]

theorem shift_part (x : H) (j : TreeN) :
    localPart p (T x) (s j) = T (localPart p x j) := by
    rw [localPart,localPart,shift_strip]
    cases j with
    | nil => exact (ff_drp_protected_train_advance p g rfl u o _).symm
    | cons h j => exact (ff_drp_protected_train_advance p g rfl u (ffDRPBurstAge j) _).symm

theorem old_read (x : H) (b : Bool) (j t : TreeN) :
    D (W x t) b (t+j) = D x b j := by
    induction t with
    | nil => rfl
    | cons h t ih =>
        cases h
        exact (shift_read p (W x t) b (t+j)).trans ih

theorem old_mark (x : H) (b : Bool) (j t : TreeN) :
    mark p (W x t) b (t+j) ↔ mark p x b j := by
    induction t with
    | nil => exact Iff.rfl
    | cons h t ih =>
        cases h
        exact (shift_mark p (W x t) b (t+j)).trans ih

theorem old_part (x : H) (j t : TreeN) :
    localPart p (W x t) (t+j) = W (localPart p x j) t := by
    induction t with
    | nil => rfl
    | cons h t ih =>
        cases h
        exact (shift_part p (W x t) (t+j)).trans (congrArg T ih)

theorem step_world (k n : TreeN) : T (world p k n) = world p k (s n) := rfl

theorem full_strip (k n : TreeN) :
    strip p (world p k n) n = packets g u (lobe k) (otherLobe k) :=
    (PacketTime.read_rows p g u rfl (TreeN.zero_le u) _ _ n).1

theorem full_part (k n : TreeN) : localPart p (world p k n) n = world p k n := by
    rw [localPart,full_strip]
    exact (finished p g u rfl (TreeN.zero_le u) _ _ n).symm

end CNNA.JointTransport
