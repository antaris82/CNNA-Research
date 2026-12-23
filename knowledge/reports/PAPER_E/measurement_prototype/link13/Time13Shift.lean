import Time13Input

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
namespace CNNA.PaperERadar

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)


open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration
local notation "P" => CNNA.PaperEActivation.price
local notation "T" => CNNA.PaperERegeneration.tape
local notation "Ready" => ffDRPPhaseReady
local notation "inp" => CNNA.PaperEClock.inlet
local notation "duration₀" => CNNA.PaperEPadding.clock
local notation "shots" => CNNA.PaperETrain.tick

variable (n : TreeN) (d : TreeN → TreeN) (i : Bool)


def localTape (t : TreeN) := T p r.g r.κ P r.K (fluence r n d i) t

theorem unused (xs : List (H p)) (a : TreeN) :
    mass p r.g (xs ++ emptySlots r a) = mass p r.g xs := by
  induction xs with
  | nil => exact empty_mass r a
  | cons x xs ih => exact congrArg (fun w => lamp p r.g x+w) ih

theorem recoat_empty (xs : List (H p)) (a : TreeN) :
    recoat p r.g r.κ (xs ++ emptySlots r a) = recoat p r.g r.κ xs ++ emptySlots r a := by
  induction xs with
  | nil => exact empty_fixed r a
  | cons x xs ih => exact congrArg (List.cons (renew p r.g r.κ x)) ih

theorem tape_shift (hk : 𝟘 ≤ r.K) (t : TreeN) :
    T p r.g r.κ P r.K (inp r n d i) (distance r i + t) =
      localTape r n d i t ++ emptySlots r (distance r i) := by
  induction t with
  | nil =>
    rw [show distance r i+[] = distance r i from TreeN.add_zero _]
    exact startup r n d i hk (TreeN.le_refl _)
  | cons c t ih =>
    cases c
    change T p r.g r.κ P r.K (inp r n d i) (distance r i+s t) = _
    rw [TreeN.add_succ]
    change PaperEActivation.fresh p r.g P r.K (inp r n d i (s (distance r i+t)))
      (T p r.g r.κ P r.K (inp r n d i) (distance r i+t)) ::
      recoat p r.g r.κ (T p r.g r.κ P r.K (inp r n d i) (distance r i+t)) = _
    rw [ih,← TreeN.add_succ,deposited,PaperEActivation.fresh,unused,recoat_empty]
    rfl

theorem receiver (hk : 𝟘 ≤ r.K) {t : TreeN}
    (ht : L (distance r i+t) (variableBudget r.a r.b n d)) :
    (runAt r n d (distance r i+t)).used i =
       localTape r n d i t ++ emptySlots r (distance r i) ∧
    mass p r.g ((runAt r n d (distance r i+t)).used i) = mass p r.g (localTape r n d i t) := by
  rw [used_tape r n d i ht,tape_shift r n d i hk,unused]
  exact ⟨rfl,rfl⟩

def born (v : TreeN) :=
  seed p r.g r.κ P r.K (fluence r n d i) v

theorem seed_shift (hk : 𝟘 ≤ r.K) (v : TreeN) :
    seed p r.g r.κ P r.K (inp r n d i) (distance r i + v) = born r n d i v := by
  rw [seed,← TreeN.add_succ,deposited,tape_shift r n d i hk,PaperEActivation.fresh,unused]
  rfl

def storedAt (v a : TreeN) :=
  slot p r.g a ((runAt r n d (distance r i + (s v + a))).used i)

theorem history (hk : 𝟘 ≤ r.K) {v a : TreeN}
    (ht : L (distance r i + (s v+a)) (variableBudget r.a r.b n d)) :
    storedAt r n d i v a = PaperERegeneration.orbit p r.g r.κ (born r n d i v) a := by
  rw [storedAt,used_tape r n d i ht,← TreeN.add_assoc,TreeN.add_succ,
    PaperERegeneration.retained,seed_shift r n d i hk]

def FirstStored (x : TreeN → H p) (a : TreeN) : Prop :=
  Stored p r.g (x a) ∧ ∀ j, lt j a → ¬ Stored p r.g (x j)

theorem first_stored_iff (hk : 𝟘 ≤ r.K) {v a : TreeN}
    (ht : L (distance r i + (s v+a)) (variableBudget r.a r.b n d)) :
    FirstStored r (storedAt r n d i v) a ↔
    FirstStored r (PaperERegeneration.orbit p r.g r.κ (born r n d i v)) a := by
  have he (j : TreeN) (hj : lt j a) := history r n d i hk (v:=v) (a:=j)
    (TreeN.le_trans (TreeN.add_le_add_left _ (TreeN.add_le_add_left _ (TreeN.le_of_lt hj))) ht)
  rw [FirstStored,FirstStored,history r n d i hk ht]
  constructor
  · exact fun h => ⟨h.1,fun j hj => by rw [← he j hj];exact h.2 j hj⟩
  · exact fun h => ⟨h.1,fun j hj => by rw [he j hj];exact h.2 j hj⟩

theorem unique_age {x : TreeN → H p} {a b : TreeN} (ha : FirstStored r x a) (hb : FirstStored r x b) :
    a = b := by
  rcases TreeN.lt_or_eq_or_gt a b with h|h|h
  · exact False.elim (hb.2 a h ha.1)
  · exact h
  · exact False.elim (ha.2 b h hb.1)

end CNNA.PaperERadar
