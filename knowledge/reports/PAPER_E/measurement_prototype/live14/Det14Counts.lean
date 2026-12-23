import Det14Gates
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

def liveObserved (l : TreeN) (f : TreeN → Bool) : Prop :=
  ∀ i, lt i n → (f i = true ↔
    liveTagged r (coverage n reach) d δ v tag τ ρ y true i ∧
    liveTagged r (coverage n reach) d δ v tag τ ρ y false (i+l))

def LiveCounts (k : TreeN) : Prop :=
  ∀ τ ρ, 𝟘 < τ → ρ+ρ < τ * num (tick u) →
    ∀ (readout : Bool → TreeN → F) (Λ : Lorentz) (z : V) (x : Bool → F),
    LiveBounded r (coverage n reach) d δ v τ ρ readout Λ z x →
    ∀ l a, Request l a →
    liveObserved r n d δ v tag τ ρ readout l (mark l) ∧
    ∀ f, liveObserved r n d δ v tag τ ρ readout l f → closeCount f n a k

variable (ht : Tracks r (coverage n reach) d δ v)
include ht

theorem observations_eq (l : TreeN) (f : TreeN → Bool) :
    liveObserved r n d δ v tag τ ρ y l f ↔
      observed r n d tag τ ρ (reset δ τ y) l f := by
  have he (i : TreeN) :=
    and_congr (tags_eq r (coverage n reach) d δ v tag τ ρ y ht true i)
      (tags_eq r (coverage n reach) d δ v tag τ ρ y ht false (i+l))
  exact ⟨fun h i hi => (h i hi).trans (he i),fun h i hi => (h i hi).trans (he i).symm⟩

theorem live_counts {k : TreeN} (hc : PaperEHerald.Counts r n d tag k) :
    LiveCounts r n d δ v tag k := by
  intro τ' ρ' hp hr readout Λ z x hb l a hl
  have hh := (bounds_eq r _ d δ v τ' ρ' readout ht Λ z x).mp hb
  obtain ⟨hm,hc'⟩ := hc τ' ρ' hp hr _ Λ z x hh l a hl
  exact ⟨(observations_eq r n d δ v tag τ' ρ' readout ht l _).mpr hm,
    fun f hf => hc' f ((observations_eq r n d δ v tag τ' ρ' readout ht l f).mp hf)⟩

theorem live_from_test {k : TreeN} (hc : Test r n d k) (ha : aligned (coverage n reach) d tag) :
    LiveCounts r n d δ v tag k :=
  live_counts r n d δ v tag ht (from_test r n d tag hc ha)

end CNNA.PaperELive
