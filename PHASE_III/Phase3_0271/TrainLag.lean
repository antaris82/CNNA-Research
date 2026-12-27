import Phase3_0271.TrainReader
import Phase3_0271.LagFrame

/-!
Comparison of two fixed register stations with the Paper E counting
protocol. The station is read at its own retarded clock. Coincidence
compares block labels after correcting the two writer delays.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperEScreen CNNA.IntrinsicCounter
open CNNA.PaperFOutletLimit CNNA.PaperELimit

namespace CNNA.PaperETrain

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "G" => ffDRPRecordGain g u
local notation "L" => TreeN.PathLE
local notation "Price" => CNNA.PaperEScreen.total

variable (p : N) (q : C)

theorem meter {n k : TreeN} (hk : L k n) (i : Bool) (j : TreeN)
    (Λ : CNNA.NullScreen.Lorentz) (age : TreeN → TreeN) :
    integrate p q n i j (tick k + j) = arm Λ i (Λ.run (window p q age k)) := by
  rw [delay,settled p q hk,arm_meter]

/-- Fixed unit calibration in the laboratory of the model, for both
    contacts and all addresses, in the original protected energy units. -/
theorem calibrated_station (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ b, L K b → let z := launch p w b
      Instrument p z n ∧ ∀ k, L k (s n) → ∀ i e j,
        LocalGate.Spec (G+G) (integrate p z (s (s n)) i j (contact k e + j))
          (book i e k).1 ((G+G)*balance z i e k) := by
  obtain ⟨K,hK⟩ := fixed_threshold p w hw n
  refine ⟨K,fun b hb => ⟨(hK b hb).1,fun k hk i e j => ?_⟩⟩
  have he := scaled_gate ((hK b hb).2 k hk i e)
  rw [read_crossing p _ (k := k) (n := s (s n)) (TreeN.PathLE.succ_le _ _ hk)]
  rwa [mul_one] at he

/-- This predicate imposes the maximal affordable count convention. -/
def payable (n j : TreeN) (i : Bool) (k m : TreeN) : Prop :=
  ∃ r, LocalGate.Spec (Price q) (integrate p q n i j (tick k+j)) m r

def signal (n j : TreeN) (i : Bool) (k : TreeN) : Prop :=
  ∃ m, payable p q n j i k m ∧ payable p q n j i (s k) (m+u)

theorem payable_iff {k n : TreeN} (hk : L k n) (j : TreeN) (i : Bool) (m : TreeN)
    (hp : 𝟘 < capacity q) (hs : Stable q i k) :
    payable p q n j i k m ↔ m = pick i k := by
  rw [payable,delay,settled p q hk]
  constructor
  · rintro ⟨r,hr⟩
    exact (LocalGate.unique (total_pos q hp) hr (scaled_gate hs)).1
  · intro hm
    rw [hm]
    exact ⟨_,scaled_gate hs⟩

theorem signal_iff {k n : TreeN} (hk : L (s k) n) (j : TreeN) (i : Bool)
    (hp : 𝟘 < capacity q) (ha : Stable q i k) (hb : Stable q i (s k)) :
    signal p q n j i k ↔ fires p q i k := by
  rw [CNNA.PaperEPrototype.signal_iff p q i k hp ha hb]
  have h := payable_iff p q (TreeN.le_trans (TreeN.le_succ k) hk) j i (pick i k) hp ha
  constructor
  · rintro ⟨m,hm,hu⟩
    rw [← (payable_iff p q hk j i _ hp hb).mp hu,(payable_iff p q
      (TreeN.le_trans (TreeN.le_succ k) hk) j i _ hp ha).mp hm]
  · intro he
    exact ⟨_,h.mpr rfl,(payable_iff p q hk j i _ hp hb).mpr he.symm⟩

theorem read_event {k n : TreeN} (ht : Trace p q n) (hk : L k n) (j : TreeN) (i : Bool) :
    signal p q (s (s n)) j i (s k) ↔ fires p q i (s k) := by
  have hh := ((ht.2.2 k hk).2 i).2
  exact signal_iff p q (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hk))
    j i ht.1 hh.1 hh.2.1

def double (n a b l k : TreeN) : Prop :=
  signal p q n a false (s (k+l)) ∧ signal p q n b true (s k)

theorem coincidence {n : TreeN} (ht : Trace p q n) (a b l k : TreeN) (hk : L (k+l) n) :
    double p q (s (s n)) a b l k ↔ mark l k = true := by
  rw [double,read_event p q ht hk,read_event p q ht (TreeN.le_trans (TreeN.le_add k l) hk),
    ← trace_event p q n l k ht hk,event_mark]

/-- A single finite initial vector covers all lags up to the requested bound.
    The two fixed addresses may be chosen independently after preparation. -/
theorem all_lags (n maxLag : TreeN) :
    ∀ a b l k, L k n → L l maxLag →
      (double p ideal (s (s (n+maxLag))) a b l k ↔ mark l k = true) := by
  intro a b l k hk hl
  exact coincidence p ideal (limit_prototype p (n+maxLag)) a b l k
    (TreeN.le_trans (TreeN.add_le_add_right l hk) (TreeN.add_le_add_left n hl))

/-- The diagonal family uses a longer initial vector for a longer record. -/
def record (n a b l : TreeN) (m : TreeN → Bool) : Prop :=
  ∀ k, TreeN.PathLT k n →
    (m k = true ↔ double p q (s (s (n+two))) a b l k)

theorem bridge {n : TreeN} (ht : Trace p q (n+two)) (a b l : TreeN) (hl : L l two)
    (m : TreeN → Bool) :
    record p q n a b l m ↔ Observed p q l n m := by
  have h (k : TreeN) (hk : TreeN.PathLT k n) :
      double p q (s (s (n+two))) a b l k ↔
        fires p q false (s (k+l)) ∧ fires p q true (s k) := by
    have le := TreeN.le_trans (TreeN.add_le_add_right l (TreeN.le_of_lt hk))
      (TreeN.add_le_add_left n hl)
    rw [double,read_event p q ht le,
      read_event p q ht (TreeN.le_trans (TreeN.le_add k l) le)]
  exact ⟨fun hm k hk => (hm k hk).trans (h k hk),fun hm k hk => (hm k hk).trans (h k hk).symm⟩

/-- Exact limiting values for station counts, with a common finite train
    per observation window and no infinite finite-energy source claim. -/
theorem limit_at_stations (a b : TreeN) :
    (∀ n l, L l two → record p ideal n a b l (mark l)) ∧
    TreeR.ConvergesTo (CNNA.PaperELag.measured (mark o)) 𝟘 ∧
    TreeR.ConvergesTo (CNNA.PaperELag.measured (mark u)) C1 ∧
    TreeR.ConvergesTo (CNNA.PaperELag.measured (mark two)) C2 := by
  have h (n l : TreeN) (hl : L l two) : record p ideal n a b l (mark l) :=
    fun k hk => (all_lags p n two a b l k (TreeN.le_of_lt hk) hl).symm
  have t (l : TreeN) (hl : L l two) (n : TreeN) : Observed p ideal l n (mark l) :=
    (bridge p ideal (limit_prototype p (n+two)) a b l hl _).mp (h n l hl)
  exact ⟨h,on_ideal p o _ mean_zero _ (t o (TreeN.zero_le _)),
    on_ideal p u _ mean_one _ (t u (TreeN.le_succ u)),
    on_ideal p two _ mean_two _ (t two (TreeN.le_refl _))⟩

theorem finite_at_stations (k : TreeN) :
    ∃ n₀, ∀ n, L n₀ n → ∃ j₀, ∀ j, L j₀ j →
      let z := launch p cubicWindow j
      ∀ a b, (∀ l, L l two → record p z n a b l (mark l)) ∧
      (∀ m, record p z n a b o m → closeCount m n 𝟘 k) ∧
      (∀ m, record p z n a b u m → closeCount m n C1 k) ∧
      (∀ m, record p z n a b two m → closeCount m n C2 k) := by
  obtain ⟨n₀,h₀⟩ := finite_realization p k
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨J,hJ⟩ := h₀ n hn
  obtain ⟨K,hK⟩ := cubic_prototype p (n+two)
  refine ⟨TreeN.maxN J K,fun j hj a b => ?_⟩
  obtain ⟨ht,hz,hu,hd⟩ := hJ j (TreeN.le_trans (TreeN.le_maxN_left J K) hj)
  have he := bridge p _ (hK j (TreeN.le_trans (TreeN.le_maxN_right J K) hj)) a b
  exact ⟨fun l hl => (he l hl _).mpr (ht l hl),
    fun m hm => hz m ((he o (TreeN.zero_le _) m).mp hm),
    fun m hm => hu m ((he u (TreeN.le_succ u) m).mp hm),
    fun m hm => hd m ((he two (TreeN.le_refl _) m).mp hm)⟩

end CNNA.PaperETrain
