import Det14Clock
import Herald12Pairs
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
open CNNA.NullScreen CNNA.PaperELag CNNA.PaperELag.Long CNNA.PaperEHerald
open CNNA.PaperETemporal.GateLedger
local notation "scale" => MemoryDuration.elapsed
local notation "tick" => CNNA.PaperETrain.tick
variable (n : TreeN) (d : TreeN → TreeN) (δ : TreeN) (v : TreeN → Bench p)
variable (tag : TreeN → Prop) (τ ρ : F) (y : Bool → TreeN → F)

def reset (i : Bool) (k : TreeN) : F := y i k + -(τ*num δ)

def LiveBounded (Λ : Lorentz) (z : V) (x : Bool → F) : Prop :=
  ∀ i j, L (s (s j)) n → rise r d δ v i j →
    Near (y i j) (τ * correctedTime r Λ z (x i) i (atRow r d δ v i (s (s j)))) ρ

def liveTagged (i : Bool) (k : TreeN) :=
  ∃ t, ordinal tag (s k) t ∧
  ∃ j, L (s (s j)) n ∧ rise r d δ v i j ∧
    Near (y i j) (scale τ (δ+(s t + hold d (s k)))) ρ

theorem near_moved (a b c : F) (h : Near a b ρ) : Near (a+c) (b+c) ρ := by
  constructor
  · have hh := TreeR.add_le_add_right c h.1
    rwa [add_assoc,add_comm ρ,← add_assoc] at hh
  · have hh := TreeR.add_le_add_right c h.2
    rwa [add_assoc,add_comm ρ,← add_assoc] at hh

theorem near_delay (a b c : F) : Near a (c+b) ρ ↔ Near (a+ -c) b ρ := by
  constructor
  · intro h
    have hh := near_moved ρ a _ (-c) h
    rwa [add_comm c b,add_assoc,add_neg_cancel,add_zero] at hh
  · intro h
    have hh := near_moved ρ _ b c h
    rwa [add_assoc,neg_add_cancel,add_zero,add_comm b c] at hh

variable (ht : Tracks r n d δ v)
include ht

theorem bounds_eq (Λ : Lorentz) (z : V) (x : Bool → F) :
    LiveBounded r n d δ v τ ρ y Λ z x ↔ bounded r n d τ ρ (reset δ τ y) Λ z x := by
  have he (i : Bool) (j : TreeN) (hj : L (s (s j)) n) :
      Near (y i j) (τ * correctedTime r Λ z (x i) i (atRow r d δ v i (s (s j)))) ρ ↔
      Near (reset δ τ y i j) (τ * correctedTime r Λ z (x i) i (snapshot r n d i (s (s j)))) ρ := by
    rw [corrected r n d δ v ht Λ z (x i) i hj,left_distrib,near_delay]
    exact Iff.rfl
  constructor
  · intro h i j hj hr
    exact (he i j hj).mp (h i j hj ((rise_eq r n d δ v ht i hj).mpr hr))
  · intro h i j hj hr
    exact (he i j hj).mpr (h i j hj ((rise_eq r n d δ v ht i hj).mp hr))

theorem tags_eq (i : Bool) (k : TreeN) :
    liveTagged r n d δ v tag τ ρ y i k ↔ tagged r n d tag τ ρ (reset δ τ y) i k := by
  have he (j t : TreeN) :
      Near (y i j) (scale τ (δ+(s t + hold d (s k)))) ρ ↔
      Near (reset δ τ y i j) (scale τ (s t + hold d (s k))) ρ := by
    rw [units,units,natR_add,left_distrib,near_delay]
    exact Iff.rfl
  constructor
  · rintro ⟨t,ho,j,hj,hr,hn⟩
    exact ⟨t,ho,j,hj,(rise_eq r n d δ v ht i hj).mp hr,(he j t).mp hn⟩
  · rintro ⟨t,ho,j,hj,hr,hn⟩
    exact ⟨t,ho,j,hj,(rise_eq r n d δ v ht i hj).mpr hr,(he j t).mpr hn⟩

end CNNA.PaperELive
