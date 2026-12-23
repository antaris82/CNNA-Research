import Det14Replay
import Clock11Pair
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
namespace CNNA.PaperELive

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
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "S" => ffPairedLateralStep
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "Y" => CNNA.PaperEClock.inlet
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode

open CNNA.PaperEService CNNA.PaperECompletion CNNA.IntrinsicCounter
local notation "ideal" => CNNA.PaperEPrototype.ideal

variable (n : TreeN) (d : TreeN → TreeN) (δ : TreeN) (v : TreeN → Bench p)

def Tracks : Prop :=
  ∀ t, L t (variableBudget r.a r.b n d) → ∀ i,
    let b := v (δ+t)
    ticks b i = δ+t ∧ inputAt r b i = Y r n d i t ∧
    b.used i = (runAt r n d t).used i ++ emptySlots r δ

theorem tracks (hk : 𝟘 ≤ r.K) (f : TreeN → C)
    (n : TreeN) (d : TreeN → TreeN) (δ : TreeN)
    (h0 : ∀ t, lt t δ → f t = (𝟘,𝟘))
    (h : ∀ t, lt t (variableBudget r.a r.b n d) →
         ∀ i, side (f (δ+t)) i = emitted r n d i (s t))
    (l : TreeN) (hl : L (δ+variableBudget r.a r.b n d) l) :
    Tracks r n d δ (observe r f l) := by
  intro t ht i
  have he (k : TreeN) (ha : lt k t) : side (f (δ+k)) i = emitted r n d i (s k) :=
    h k (TreeN.lt_of_succ_le (TreeN.le_trans (TreeN.succ_le_of_lt ha) ht)) i
  obtain ⟨a,rfl⟩ := TreeN.exists_of_le (TreeN.le_trans (TreeN.add_le_add_left δ ht) hl)
  refine ⟨?_,?_,?_⟩
  · rw [actual_receiver]
    exact depth_tape p r.g r.κ P r.K _ _
  · rw [actual_receiver]
    simp only [PaperEClock.inputAt,PaperEClock.ticks,depth_tape]
    exact live_input r f n d i δ h0 t he
  · rw [replay_prefix r hk f n d δ h0 i t a he,used_tape r n d i ht]

theorem cold_tail {xs : List (H p)} {j : TreeN} (h : Rest p r.g xs j) :
    Rest p r.g (xs ++ emptySlots r δ) j := by
  induction h with
  | empty =>
    induction δ with
    | nil => exact .empty
    | cons h t ih => exact .cold ih
  | cold _ ih => exact .cold ih
  | hot _ h₁ h₂ ih => exact .hot ih h₁ h₂

def atRow (i : Bool) (k : TreeN) := v (δ+rowEnd r d i k)

def Settled : Prop :=
  ∀ k, L (s k) n → ∀ i,
    let xs := (atRow r d δ v i (s k)).used i
    Rest p r.g xs (pick i (s k)) ∧ mass p r.g xs = num (pick i (s k)) ∧
    FullSlots p r.g xs (pick i (s k))

def rise (i : Bool) (k : TreeN) : Prop :=
  mass p r.g ((atRow r d δ v i (s (s k))).used i) =
  mass p r.g ((atRow r d δ v i (s k)).used i) + 𝟙

variable (ht : Tracks r n d δ v)
include ht

theorem live_schedule (hs : Scheduled r n d) : Settled r n d δ v := by
  intro k hk i
  have hr : Rest p r.g ((atRow r d δ v i (s k)).used i) (pick i (s k)) := by
    rw [atRow,(ht _ (saved r n d hk i) i).2.2]
    exact cold_tail r δ (hs k hk i).1
  exact ⟨hr,exact_mass p r.g hr⟩

theorem rise_eq (i : Bool) {k : TreeN} (hk : L (s (s k)) n) :
    rise r d δ v i k ↔ fullRise r n d i k := by
  have hu := TreeN.le_trans (TreeN.le_succ _) hk
  rw [rise,atRow,atRow,(ht _ (saved r n d hk i) i).2.2,
     (ht _ (saved r n d hu i) i).2.2,unused,unused]
  exact Iff.rfl

theorem rise_iff (hs : Scheduled r n d) (i : Bool) {k : TreeN} (hk : L (s (s k)) n) :
    rise r d δ v i k ↔ PaperEPrototype.fires p ideal i (s k) :=
  (rise_eq r n d δ v ht i hk).trans (fullRise_iff r n d hs i hk)

end CNNA.PaperELive
