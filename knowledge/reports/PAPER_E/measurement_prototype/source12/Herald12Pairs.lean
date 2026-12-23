import Herald12Digital
import Long11Test

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.PaperEClock
namespace CNNA.PaperEHerald

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "P" => CNNA.PaperEActivation.price
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "zN" => TreeZ.ofN
local notation "w" => CNNA.PaperESpace.stream
local notation "G" => ffDRPRecordGain apparatus u
local notation "D" => ffDRPRecordCoordinates

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

open CNNA.PaperETemporal.GateLedger CNNA.PaperELag CNNA.PaperELag.Long CNNA.NullScreen
local notation "V" => R175Coordinates
local notation "num" => (TreeR.natR : TreeN → F)
local notation "scale" => MemoryDuration.elapsed

variable (E : TreeN → Prop) (τ ρ : F) (read : Bool → TreeN → F)

def tagged (i : Bool) (k : TreeN) :=
  ∃ t, ordinal E (s k) t ∧
  ∃ j, L (s (s j)) n ∧ fullRise r n d i j ∧
    Near (read i j) (scale τ (s t + hold d (s k))) ρ

theorem tagged_iff (he : aligned n d E) (i : Bool) {k : TreeN} (hk : L (s (s k)) n) :
    tagged r n d E τ ρ read i k ↔ hit r n d τ ρ read i k := by
  constructor
  · rintro ⟨t,ht,j,hj,hv,hy⟩
    obtain ⟨_,rfl⟩ := (indexed n d he _ _).mp ht
    rw [to_end] at hy
    exact ⟨j,hj,hv,hy⟩
  · rintro ⟨j,hj,hv,hy⟩
    refine ⟨lead d (s k),(indexed n d he _ _).mpr ⟨hk,rfl⟩,j,hj,hv,?_⟩
    rw [to_end]
    exact hy

def observed (l : TreeN) (f : TreeN → Bool) :=
  ∀ i, TreeN.PathLT i n → (f i = true ↔
    tagged r (coverage n reach) d E τ ρ read true i ∧
    tagged r (coverage n reach) d E τ ρ read false (i+l))

theorem equivalent (he : aligned (coverage n reach) d E)
    {l : TreeN} {a : F} (hl : Request l a) (f : TreeN → Bool) :
    observed r n d E τ ρ read l f ↔ Gated r n d τ ρ read l f := by
  have onRow (i : TreeN) (hi : TreeN.PathLT i n) :
      (f i = true ↔ tagged r (coverage n reach) d E τ ρ read true i ∧
        tagged r (coverage n reach) d E τ ρ read false (i+l)) ↔
      (f i = true ↔ hit r (coverage n reach) d τ ρ read true i ∧
        hit r (coverage n reach) d τ ρ read false (i+l)) := by
    have hu : L (i+l) (n+reach) := TreeN.le_trans (TreeN.add_le_add_right l (TreeN.le_of_lt hi))
      (TreeN.add_le_add_left n (fits hl))
    have hj : L i (n+reach) := TreeN.le_trans (TreeN.le_add i l) hu
    rw [tagged_iff r _ d E τ ρ read he true
        (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hj)),
      tagged_iff r _ d E τ ρ read he false
        (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hu))]
  exact ⟨fun h i hi => (onRow i hi).mp (h i hi),fun h i hi => (onRow i hi).mpr (h i hi)⟩

def Counts (k : TreeN) :=
  ∀ τ ρ, 𝟘 < τ → ρ+ρ < τ * num (tick u) →
    ∀ (read : Bool → TreeN → F) (Λ : Lorentz) (z : V) (x : Bool → F),
    bounded r (coverage n reach) d τ ρ read Λ z x →
    ∀ l a, Request l a →
    observed r n d E τ ρ read l (mark l) ∧
    ∀ f, observed r n d E τ ρ read l f → closeCount f n a k

theorem from_test {k : TreeN} (ht : Test r n d k) (he : aligned (coverage n reach) d E) :
    Counts r n d E k := by
  intro τ' ρ' hp hr y Λ z x hb l a hl
  obtain ⟨hm,hc⟩ := ht.2 τ' ρ' hp hr y Λ z x hb l a hl
  exact ⟨(equivalent r n d E τ' ρ' y he hl _).mpr hm,
    fun f hf => hc f ((equivalent r n d E τ' ρ' y he hl _).mp hf)⟩

theorem heralded (hg : gain r) (hκ : 𝟙 < r.κ) (k : TreeN) :
    ∃ B, ∀ m, L B m → ∃ D₀, ∀ goal,
      let a := paced (gaps D₀) goal
      let b := coverage m reach
      Scheduled r b a ∧
      Counts r m a (sourceTag r b a) k ∧
      (∀ e y, margin e →
        (∀ t, L t (variableBudget r.a r.b b a) → Near (y t) (level r (runAt r b a t)) e) →
        Counts r m a (labels r b a y) k) ∧
      (∀ j, span a j u = TreeN.maxN (period D₀) (goal j)) := by
  obtain ⟨B,hB⟩ := paced_checkpoints r hg hκ k
  refine ⟨B,fun m hm => ?_⟩
  obtain ⟨D₀,hD⟩ := hB m hm
  refine ⟨D₀,fun goal => ?_⟩
  obtain ⟨ht,hh⟩ := hD goal
  exact ⟨ht.1,from_test r m _ _ ht (no_clock r _ _),
    fun _ _ he hy => from_test r m _ _ ht (decoder r _ _ he hy),hh⟩

end CNNA.PaperEHerald
