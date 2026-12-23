import Clock11Scale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.NullScreen CNNA.PaperEScreen

namespace CNNA.PaperEClock
open CNNA.IntrinsicCounter
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "num" => (TreeR.natR : TreeN → F)
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "V" => R175Coordinates
local notation "W" => CNNA.PaperEScreen.total q

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open CNNA.PaperETemporal.GateLedger CNNA.PaperELag CNNA.PaperELagCoding
variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

local notation "scale" => MemoryDuration.elapsed

def target (τ : F) (k : TreeN) := scale τ (elapsed d (tick k))

theorem tracked (τ : F) (Λ : Lorentz) (z : V) (x : F) (i : Bool)
    {k : TreeN} (hk : L k n) :
    τ * correctedTime r Λ z x i (snapshot r n d i k) = target d τ k := by
    rw [timestamp r n d Λ z x i hk,target,units]

theorem separated {τ radius : F} (hτ : 𝟘 < τ) {B : TreeN}
    (hB : ∀ k, L B (span d k u)) (hr : radius < τ * num B) :
    Separated (target d τ) radius := by
    intro i k h
    have hu := TreeN.add_le_add_left (elapsed d (tick i)) (hB i)
    rw [← span_eq,TreeN.add_one] at hu
    have hv := TreeN.le_trans hu
       (clock_mono d (CNNA.DotActiveDetector.tick_mono (TreeN.succ_le_of_lt h)))
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hτ) ((natR_le_iff _ _).1 hv)
    rw [natR_add,left_distrib] at hh
    rw [target,target,units,units]
    have hl := TreeR.add_lt_add_right (τ * num (elapsed d (tick i))) hr
    rw [add_comm,add_comm (τ * num B)] at hl
    exact TreeR.lt_of_lt_of_le hl hh

theorem always_separated {τ radius : F} (hτ : 𝟘 < τ)
    (hr : radius < τ * num (tick u)) : Separated (target d τ) radius :=
    separated d hτ (fun _ => TreeN.le_add _ _) hr

theorem single {f : TreeN → F} {y ρ : F} {a b : TreeN}
    (hf : Separated f (ρ+ρ)) (ha : Near y (f a) ρ) (hb : Near y (f b) ρ) : a = b := by
    have up (x z : F) (h : Near y x ρ) (g : Near y z ρ) : z ≤ x + (ρ+ρ) := by
        have hh := TreeR.le_trans g.2 (TreeR.add_le_add_right ρ h.1)
        rwa [add_assoc] at hh
    rcases TreeN.lt_or_eq_or_gt a b with h|h|h
    · exact False.elim (TreeR.not_lt_of_le (up _ _ ha hb) (hf a b h))
    · exact h
    · exact False.elim (TreeR.not_lt_of_le (up _ _ hb ha) (hf b a h))

/-- The gap to a target checkpoint can be one-sided. Centering reduces the error budget. -/
theorem center {x y t ρ h : F} (ht : t ≤ x) (hb : x ≤ t + (h+h)) (hy : Near y t ρ) :
    Near (y+h) x (ρ+h) := by
    constructor
    · have h₁ := TreeR.le_trans hy.1 (TreeR.add_le_add_right ρ ht)
      have hh := TreeR.add_le_add_right h h₁
      rwa [add_assoc] at hh
    · have hh := TreeR.le_trans hb (TreeR.add_le_add_right (h+h) hy.2)
      rwa [add_add_add_comm] at hh

def hit (τ ρ : F) (read : Bool → TreeN → F) (i : Bool) (k : TreeN) : Prop :=
    ∃ j, L (s (s j)) n ∧ fullRise r n d i j ∧ Near (read i j) (target d τ (s (s k))) ρ

/-- This assumption bounds the error for each actual rise. It makes no demand on empty rows. -/
def bounded (τ ρ : F) (read : Bool → TreeN → F) (Λ : Lorentz) (z : V) (x : Bool → F) : Prop :=
    ∀ i j, L (s (s j)) n → fullRise r n d i j →
        Near (read i j)
          (τ * correctedTime r Λ z (x i) i (snapshot r n d i (s (s j)))) ρ

theorem hit_iff {τ ρ : F} {read : Bool → TreeN → F} {Λ : Lorentz} {z : V} {x : Bool → F}
    (h : bounded r n d τ ρ read Λ z x) (hf : Separated (target d τ) (ρ+ρ))
    (i : Bool) {k : TreeN} (hk : L (s (s k)) n) :
    hit r n d τ ρ read i k ↔ fullRise r n d i k := by
    have at_event (j : TreeN) (hj : L (s (s j)) n) (hr : fullRise r n d i j) :
        Near (read i j) (target d τ (s (s j))) ρ := by
        rw [← tracked r n d τ Λ z (x i) i hj]
        exact h i j hj hr
    constructor
    · rintro ⟨j,hj,hr,ht⟩
      have hh := single hf (at_event j hj hr) ht
      have he : j = k := congrArg (fun w : TreeN => w.tail.tail) hh
      rwa [← he]
    · exact fun hr => ⟨k,hk,hr,at_event k hk hr⟩

theorem jitter_pair (hs : Scheduled r n d)
    {τ ρ : F} {read : Bool → TreeN → F} {Λ : Lorentz} {z : V} {x : Bool → F}
    (h : bounded r n d τ ρ read Λ z x) (hf : Separated (target d τ) (ρ+ρ))
    {k l : TreeN} (hk : L (s (s (k+l))) n) :
    (hit r n d τ ρ read true k ∧ hit r n d τ ρ read false (k+l)) ↔ event l k = 𝟙 := by
    have hu : L (s (s k)) n :=
        TreeN.le_trans (TreeN.PathLE.succ_le _ _
            (TreeN.PathLE.succ_le _ _ (TreeN.le_add k l))) hk
    rw [hit_iff r n d h hf true hu,hit_iff r n d h hf false hk,
        fullRise_iff r n d hs true hu,fullRise_iff r n d hs false hk,event_iff p]
    exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

end CNNA.PaperEClock
