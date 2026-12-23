import Unit15TRotate
import Rot13Port
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Transport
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
local notation "M" => r169Frame

namespace Orbit
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype CNNA.PaperETemporal
open CNNA.PaperFNativeBinary
local notation "O" => ffFoilAdjacentCoord o
local notation "U" => r173RotationOne

def power (n k : TreeN) := UnaryPath.iterate (pre p n) k
def rewind (n k : TreeN) := UnaryPath.iterate (unpre p n) k

theorem commute_iterate {α : Type} (f : α → α) (k : TreeN) (x : α) :
    UnaryPath.iterate f k (f x) = f (UnaryPath.iterate f k x) := by
    induction k with
    | nil => rfl
    | cons h n ih => exact congrArg f ih

theorem iso (n k : TreeN) : Iso p n (power p n k) (rewind p n k) := by
    induction k with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    | cons h k ih =>
        have e := cascade_iso (pre_iso p n) ih
        have hi : rewind p n k ∘ unpre p n = rewind p n (h::k) :=
          funext (commute_iterate (unpre p n) k)
        rw [hi] at e
        exact e

theorem scan_iso (n k : TreeN) :
    Iso p n (scan p g n id ∘ power p n k) (rewind p n k ∘ recover p g n id) :=
    cascade_iso (unitary p g n) (iso p n k)

theorem rotates (v : H p) (q : C) (n k : TreeN) (d : F) :
    power p n k (supply p v q.1 (-q.2) n d) =
      supply p v (turn q k).1 (-(turn q k).2) n d := by
    induction k with
    | nil =>
        change supply p v q.1 (-q.2) n d = supply p v (turn q o).1 (-(turn q o).2) n d
        rw [turn_zero]
    | cons h k ih =>
        cases h
        change pre p n (power p n k _) = supply _ _ (turn q (s k)).1 (-(turn q (s k)).2) n d
        rw [ih,pre_supply,turn_succ]
        dsimp only [r173RotationMul]
        rw [mul_neg,mul_neg,neg_add,add_comm (-(O.2*_))]

theorem from_axis (v : H p) (n k : TreeN) (d : F) :
    power p n k (supply p v 𝟙 𝟘 n d) = supply p v (z k).1 (-(z k).2) n d := by
    have e := rotates p v U n k d
    rw [turn,r173Rotation_mul_one] at e
    change power p n k (supply p v 𝟙 (-𝟘) n d) = _ at e
    rwa [neg_zero] at e

theorem rotated_meter (v : H p) (hv : Live p g v) (q : C) (hq : r173RotationUnit q)
    (n k : TreeN) :
    meter p g n ((scan p g n id ∘ power p n k) (supply p v q.1 (-q.2) n 𝟙)) +
      repeatProduct ((turn q k).1*(turn q k).1) n * (𝟙 + -lamp p g v) = 𝟙 := by
    have hu : r173RotationUnit (turn q k) := (turn_norm q k).trans hq
    rw [Function.comp_apply,rotates]
    exact actual_yield p g v hv _ _ (r173Rotation_inv_unit (turn q k) hu) n

theorem ready_meter (n k : TreeN) :
    meter p g n ((scan p g n id ∘ power p n k) (supply p (R p g) 𝟙 𝟘 n 𝟙)) +
      repeatProduct ((z k).1*(z k).1) n = 𝟙 := by
    have e := rotated_meter p g _ (ready_live p g) U r173Rotation_one_unit n k
    rw [turn,r173Rotation_mul_one,lamp_ready,neg_zero,add_zero,mul_one] at e
    simp only [r173RotationOne,neg_zero] at e
    exact e

end Orbit
end CNNA.PaperEUnit.Transport
