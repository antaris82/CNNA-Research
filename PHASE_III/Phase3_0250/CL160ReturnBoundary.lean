import Phase3_0250.CL160ReturnDecay
import Phase3_0250.CL160TwoStepFloor
import Phase3_0250.CL160NativeSourceRecordBirth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.PersistentRecordFeedback CNNA.SourceRecordBirth
namespace CNNA.ClosedReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion

variable (p : N) (c : Ports) (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "T" => round p c b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c
local notation "e" => outputEnergy p c b

theorem lifetime (z : V p) (hz : clean p c z) (hp : 𝟘 < X z) :
    (∀ n, 𝟘 < e z n ∨ 𝟘 < e z (s n)) ∧
    (∀ t : F, 𝟘 < t → ∃ m, ∀ n, TreeN.PathLE m n → e z n < t) ∧
    ConvergesTo (fun n => X (U n z)) 𝟘 ∧ ConvergesTo (emitted p c b z) (X z) :=
    ⟨orbit_two_step_signal p c b z hz hp,below_threshold p c b z hz,
        drains p c b z hz,total_emitted p c b z hz⟩

theorem dark_criterion (z : V p) (hz : clean p c z) :
    (∃ n, e z n = 𝟘 ∧ e z (s n) = 𝟘) ↔ X z = 𝟘 := by
    constructor
    · rintro ⟨n,h₀,h₁⟩
      refine TreeR.le_antisymm (TreeR.le_of_not_lt ?_) (active_nonnegative p c z)
      intro hp
      have hh := (lifetime p c b z hz hp).1 n
      rw [h₀,h₁] at hh
      exact hh.elim (TreeR.lt_irrefl _) (TreeR.lt_irrefl _)
    · intro he
      have hh (n : TreeN) : e z n = 𝟘 := by
          have h := TreeR.le_trans (signal_bound p c b z hz n)
              (active_later p c b z hz (TreeN.zero_le n))
          change e z n ≤ X z at h
          rw [he] at h
          exact TreeR.le_antisymm h (c109_mul_self_nonneg _)
      exact ⟨o,hh o,hh (s o)⟩

theorem always_dark (z : V p) (hz : clean p c z) :
    (∀ n, e z n = 𝟘) ↔ X z = 𝟘 := by
    constructor
    · intro h
      exact (dark_criterion p c b z hz).mp ⟨o,h o,h (s o)⟩
    · intro h n
      have hh := TreeR.le_trans (signal_bound p c b z hz n)
          (active_later p c b z hz (TreeN.zero_le n))
      change e z n ≤ X z at hh
      rw [h] at hh
      exact TreeR.le_antisymm hh (c109_mul_self_nonneg _)

theorem capture_clean (x y t : F) : clean p c (capture p c b x y t) :=
    ⟨capture_right_slot p c b x y t,capture_right_inlet p c b x y t⟩

theorem capture_active (x y t : F) :
    X (capture p c b x y t) = midBank b x y*midBank b x y + t*t := by
    obtain ⟨hb,hr,_,_⟩ := capture_reads p c b x y t
    rw [activeEnergy,hb,hr,phase_energy]

theorem tuned_ledger :
    X (tuned p c b) = (a*a)*(a*a) := by
    obtain ⟨hb,hr⟩ := tuned_reads p c b
    rw [activeEnergy,hb,hr,mul_mul_mul_comm (a*a) q (a*a) q,
        mul_mul_mul_comm (a*a) a (a*a) a,← left_distrib,cl104_beta_sq,mul_one]

theorem initial_output (z : V p) (h : fresh p c (T z) = 𝟘) : e z o = 𝟘 := by
    change fresh p c (T z) * fresh p c (T z) = 𝟘
    rw [h,zero_mul]


theorem tuned_lifetime :
    (∀ n, phaseLabel p c (orbit p c b (tuned p c b) n) ≠ 𝟘) ∧
    e (tuned p c b) o = 𝟘 ∧ (∀ n, 𝟘 < e (tuned p c b) n ∨ 𝟘 < e (tuned p c b) (s n)) ∧
    (∀ t : F, 𝟘 < t → ∃ m, ∀ n, TreeN.PathLE m n → e (tuned p c b) n < t) ∧
    ConvergesTo (emitted p c b (tuned p c b)) ((a*a)*(a*a)) := by
    have ha := native_outlet_amplitude_pos b
    have hq := TreeR.mul_pos ha ha
    have hp : 𝟘 < X (tuned p c b) := by rw [tuned_ledger]; exact TreeR.mul_pos hq hq
    have hz : clean p c (tuned p c b) := capture_clean p c b (tunedInput b) 𝟘 (tunedLast b)
    obtain ⟨hl,hh,_,ht⟩ := lifetime p c b _ hz hp
    rw [tuned_ledger] at ht
    exact ⟨tuned_label_nonzero p c b,
        initial_output p c b (tuned p c b) (tuned_dark_then_regeneration p c b).1,hl,hh,ht⟩

theorem matched_run :
    let z := prep p c q a
    T z = ffLateralOut p c.g.first (s o) ∧
    fresh p c (T z) = 𝟘 ∧ fresh p c (T (T z)) = -(q*q) ∧
    (∀ n, 𝟘 < e z n ∨ 𝟘 < e z (s n)) ∧
    (∀ n, X (U n z) + emitted p c b z n = 𝟙) ∧
    ConvergesTo (emitted p c b z) 𝟙 := by
    obtain ⟨hu,hr,hs,hi⟩ := prep_reads p c q a
    have hz : clean p c (prep p c q a) := ⟨hs,hi⟩
    have hx : X (prep p c q a) = 𝟙 := by rw [activeEnergy,hu,hr,cl104_beta_sq]
    have hp : 𝟘 < X (prep p c q a) := by rw [hx];exact TreeR.zero_lt_one
    obtain ⟨_,_,h₁,_,_,h₂,_⟩ := unit_dark_then_return p c b
    obtain ⟨hl,_,_,ht⟩ := lifetime p c b _ hz hp
    rw [hx] at ht
    exact ⟨CNNA.RetentionFeedback.full_return_state p c b,h₁,h₂,hl,
        fun n => (orbit_ledger p c b _ hz n).trans hx,ht⟩

end CNNA.ClosedReturn
