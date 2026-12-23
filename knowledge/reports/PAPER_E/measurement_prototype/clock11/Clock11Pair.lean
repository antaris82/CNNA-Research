import Clock11Duration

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

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

open CNNA.PaperELag CNNA.PaperELagCoding CNNA.IntrinsicCounter
local notation "P" => CNNA.PaperEActivation.price

def gain (r : Setup p) := 𝟘 ≤ r.K ∧ 𝟙 ≤ r.K * P

def Scheduled : Prop :=
    ∀ k, L (s k) n → ∀ i,
        let xs := (snapshot r n d i (s k)).used i
        Rest p r.g xs (pick i (s k)) ∧ mass p r.g xs = num (pick i (s k)) ∧
        FullSlots p r.g xs (pick i (s k))

theorem sufficient (h : gain r) (hκ : 𝟙 < r.κ) :
    ∃ D, ∀ E, L D E → Scheduled r n (gaps E) := by
    obtain ⟨D,hD⟩ := one_run r.g r.hh r.z r.a r.b n h.1 h.2 hκ
    refine ⟨D,fun E hE k hk i => ?_⟩
    dsimp only [snapshot]
    rw [← row_epoch,pick_run]
    exact (hD E hE k hk).1 i false

theorem sufficient_variable (h : gain r)
    (ht : ∀ i, rowTests p r.g r.κ r.K
        (received p r.c (routed p r.c r.T r.z r.a r.b) n r.z i)
        (lag (path r.a r.b i) d) (station (path r.a r.b i) n)) :
    Scheduled r n d := by
    intro k hk i
    dsimp only [snapshot]
    rw [← row_epoch,pick_run]
    exact (fast_one_run r.g r.hh r.z r.a r.b n h.1 h.2 d ht k hk).1 i false

def value (i : Bool) (k : TreeN) :=
    mass p r.g ((snapshot r n d i (s k)).used i)

def fullRise (i : Bool) (k : TreeN) : Prop :=
    value r n d i (s k) = value r n d i k + 𝟙

theorem fullRise_iff (hs : Scheduled r n d) (i : Bool) {k : TreeN} (hk : L (s (s k)) n) :
    fullRise r n d i k ↔ fires p q i (s k) := by
    have hu := TreeN.le_trans (TreeN.le_succ _) hk
    have ht := limit_prototype p k
    have hr := ((ht.2.2 k (TreeN.le_refl k)).2 i).2
    rw [fullRise,value,value,(hs (s k) hk i).2.1,(hs k hu i).2.1,
        CNNA.PaperEPrototype.signal_iff p q i (s k) ht.1 hr.1 hr.2.1,
        ← (TreeR.natR_one (K := QStar)),← natR_add]
    exact ⟨TreeR.natR_injective,congrArg num⟩

def timedPair (Λ : Lorentz) (z : V) (x y : F) (k : TreeN) (dt : F) : Prop :=
    fullRise r n d true k ∧ ∃ j, L (s (s (k+j))) n ∧
      fullRise r n d false (k+j) ∧ delayFrom r n d Λ z x y (s (s k)) j = dt

theorem pair_iff (hs : Scheduled r n d) (Λ : Lorentz) (z : V) (x y : F)
    {k l : TreeN} (hk : L (s (s (k+l))) n) :
    timedPair r n d Λ z x y k (num (span d (s (s k)) l)) ↔ event l k = 𝟙 := by
    have hu : L (s (s k)) n :=
        TreeN.le_trans (TreeN.PathLE.succ_le _ _
            (TreeN.PathLE.succ_le _ _ (TreeN.le_add k l))) hk
    rw [event_iff p,timedPair,fullRise_iff r n d hs true hu]
    constructor
    · rintro ⟨hb,j,hj,ha,hc⟩
      have hh := (unique_lag r n d Λ z x y (k:=s (s k)) (l:=j) hj l).mp hc
      rw [hh] at ha
      exact ⟨(fullRise_iff r n d hs false hk).mp ha,hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨hb,l,hk,(fullRise_iff r n d hs false hk).mpr ha,
        delayed r n d Λ z x y (k:=s (s k)) (l:=l) hk⟩

def coverage (M J : TreeN) := s (s (M+J))

def Selected (M J : TreeN) (Λ : Lorentz) (z : V) (x y : F) (l : TreeN) (m : TreeN → Bool) :=
    ∀ k, TreeN.PathLT k M → (m k = true ↔
      timedPair r (coverage M J) d Λ z x y k (num (span d (s (s k)) l)))

theorem select (M J : TreeN) (hs : Scheduled r (coverage M J) d)
    (Λ : Lorentz) (z : V) (x y : F) {l : TreeN} (hl : L l J) :
    Selected r d M J Λ z x y l (CNNA.PaperELag.mark l) ∧
    ∀ m, Selected r d M J Λ z x y l m →
      CNNA.PaperELag.measured m M = average (event l) M := by
    have he (k : TreeN) (hk : TreeN.PathLT k M) :=
        pair_iff r (coverage M J) d hs Λ z x y (k:=k) (l:=l)
          (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _
            (TreeN.le_trans (TreeN.add_le_add_right l (TreeN.le_of_lt hk))
              (TreeN.add_le_add_left M hl))))
    refine ⟨fun k hk => (event_mark l k).symm.trans (he k hk).symm,?_⟩
    intro m hm
    have ha := total_marks l M m (fun k hk => (he k hk).symm.trans (hm k hk).symm)
    rw [CNNA.PaperELag.measured,average,ha]

theorem timedLimit (h : gain r) (hκ : 𝟙 < r.κ) {l J : TreeN} (hl : L l J) {a : F}
    (hm : Mean (event l) a) (precision : TreeN) :
    ∃ N₀, ∀ M, L N₀ M → ∃ D, ∀ E, L D E →
      Scheduled r (coverage M J) (gaps E) ∧
      ∀ (Λ : Lorentz) (z : V) (x y : F),
        Selected r (gaps E) M J Λ z x y l (CNNA.PaperELag.mark l) ∧
        ∀ m, Selected r (gaps E) M J Λ z x y l m → closeCount m M a precision := by
    obtain ⟨N₀,h₀⟩ := hm.converges precision
    refine ⟨N₀,fun M hM => ?_⟩
    obtain ⟨D,hD⟩ := sufficient r (coverage M J) h hκ
    refine ⟨D,fun E hE => ⟨hD E hE,fun Λ z x y => ?_⟩⟩
    obtain ⟨hr,ht⟩ := select r (gaps E) M J (hD E hE) Λ z x y hl
    refine ⟨hr,fun m hs => ?_⟩
    rw [closeCount,ht m hs]
    exact h₀ M hM

end CNNA.PaperEClock
