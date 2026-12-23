import Unit16FSlot
import Unit15TRotateLayer
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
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

open CNNA.PaperEUnit.Transport (both both_iso cascade_iso)

def edge (n : TreeN) (x : Bank p (s (s n))) : Bank p (s (s n)) := (x.1,(x.2.2,x.2.1))

theorem edge_iso (n : TreeN) : Iso p (s (s n)) (edge p n) (edge p n) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun x y => ?_⟩
  have hc : ∀ a b : C, join a b = join b a :=
    fun a b => Prod.ext (add_comm a.1 b.1) (add_comm a.2 b.2)
  exact congrArg (join (form p (s n) x.1 y.1)) (hc (form p n x.2.2 y.2.2) (form p n x.2.1 y.2.1))

theorem local_edge (n : TreeN) (x : Bank p (s (s n))) (f : Bank p n → F) :
    localCell p g (f (edge p n x).2.1) (f (edge p n x).2.2) =
      pulse p g (localCell p g (f x.2.1) (f x.2.2)) :=
  (slot_flip p g _ _).symm

def drive : (n : TreeN) → Bank p (s n) → Bank p (s n)
  | [] => scan p g u id
  | _::n => both p (s n) (drive n) ∘ edge p n

def rewind : (n : TreeN) → Bank p (s n) → Bank p (s n)
  | [] => recover p g u id
  | _::n => edge p n ∘ both p (s n) (rewind n)

theorem reversible (n : TreeN) : Iso p (s n) (drive p g n) (rewind p g n) := by
  induction n with
  | nil => exact unitary p g u
  | cons i n ih =>
    cases i
    exact cascade_iso (both_iso p ih) (edge_iso p n)

theorem restored (n : TreeN) (x : Bank p (s n)) :
    rewind p g n (drive p g n x) = x := (reversible p g n).back x

end CNNA.PaperEUnit.Cascade
