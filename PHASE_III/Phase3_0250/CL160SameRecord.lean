import Phase3_0250.CL160QuietControl
import Phase3_0250.CL160ReturnBoundary

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.PersistentRecordFeedback CNNA.SourceRecordBirth CNNA.ClosedReturn
namespace CNNA.SameRecord

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair

variable (p : N) (c : Ports) (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "H" => ewBridgeOutletStep p c.g.first c.k b
local notation "T" => CNNA.ClosedReturn.round p c b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c
local notation "e" => outputEnergy p c b
local notation "C" => ffBufferRead c.g.first.node c.g.first.arity c.g.first.out
local notation "D" => ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut

def prepare (w : V p) : V p := H (H (H w))
def offSource := silentSource p c q (a*a)
def onSource := source p c q (a*a) 𝟙
def quiet := prepare p c b (offSource p c b)
def live := prepare p c b (onSource p c b)

theorem initial :
    P p C (offSource p c b) = Z p ∧ P p D (offSource p c b) = Z p ∧
    P p C (onSource p c b) = Z p ∧ P p D (onSource p c b) = Z p ∧
    B p (offSource p c b) (offSource p c b) = B p (onSource p c b) (onSource p c b) :=
    ⟨(silent_empty p c q (a*a)).1,(silent_empty p c q (a*a)).2,
        (source_empty p c q (a*a) 𝟙).1,(source_empty p c q (a*a) 𝟙).2,silent_energy p c q (a*a)⟩

theorem prep_pair (w : V p) (n : TreeN) :
    B p (U n (prepare p c b w)) (U n (prepare p c b w)) = B p w w := by
    induction n with
    | nil =>
        change B p (H (H (H w))) (H (H (H w))) = _
        rw [cl104_step_pair p c.g.first c.k c.ko,cl104_step_pair p c.g.first c.k c.ko,
            cl104_step_pair p c.g.first c.k c.ko]
    | cons h n ih =>
        cases h
        change B p (T _) (T _) = _
        rw [round_pair]
        exact ih

theorem equal_energy (n : TreeN) :
    B p (U n (quiet p c b)) (U n (quiet p c b)) = B p (U n (live p c b)) (U n (live p c b)) :=
    (prep_pair p c b _ n).trans ((silent_energy p c q (a*a)).trans (prep_pair p c b _ n).symm)

theorem middle : midBank b q (a*a) = 𝟘 := by
    rw [midBank,← mul_assoc,mul_comm q,add_neg_cancel]

theorem stored_value (t : F) (n : TreeN) :
    phaseLabel p c (orbit p c b (capture p c b q (a*a) t) n) = a*(q*q) := by
    rw [capture_label,← mul_assoc q,mul_comm q a,mul_assoc,← left_distrib,cl104_beta_sq,mul_one]

theorem phase_match (n : TreeN) :
    phaseLabel p c (orbit p c b (quiet p c b) n) = a*(q*q) ∧
    phaseLabel p c (orbit p c b (live p c b) n) = a*(q*q) ∧ 𝟘 < a*(q*q) := by
    refine ⟨?_,stored_value p c b 𝟙 n,?_⟩
    · rw [label_orbit,quiet,prepare,offSource,silent_capture,quiet_label]
      exact stored_value p c b 𝟘 o
    · rw [cl104_beta_sq_rational]
      apply TreeR.mul_pos (native_outlet_amplitude_pos b)
      rw [← ofQ_zero]
      exact ofQ_lt_ofQ (cl104_beta_sq_pos b)

theorem all_later_slots (x y t : F) (j : TreeN) :
    tailRead p c (s (s j)) (capture p c b x y t) = 𝟘 := by
    rw [tailRead,capture,open_older,open_older,open_older,source_left_read]

theorem same_tail (n j : TreeN) :
    tailRead p c j (orbit p c b (quiet p c b) n) =
    tailRead p c j (orbit p c b (live p c b) n) := by
    rw [orbit_tail_read,orbit_tail_read,quiet,prepare,offSource,silent_capture,quiet_tail]
    change _ = tailRead p c j (capture p c b q (a*a) 𝟙)
    cases j with
    | nil =>
        exact (capture_reads p c b q (a*a) 𝟘).2.2.1.trans (capture_reads p c b q (a*a) 𝟙).2.2.1.symm
    | cons d j =>
        cases d
        cases j with
        | nil =>
            exact (capture_reads p c b q (a*a) 𝟘).2.2.2.trans (capture_reads p c b q (a*a) 𝟙).2.2.2.symm
        | cons d j =>
            cases d
            exact (all_later_slots p c b q (a*a) 𝟘 j).trans (all_later_slots p c b q (a*a) 𝟙 j).symm

theorem off_budget : CNNA.ClosedReturn.clean p c (quiet p c b) ∧ X (quiet p c b) = 𝟘 := by
    rw [quiet,prepare,offSource,silent_capture,quiet_active,capture_active,middle,zero_mul,zero_add]
    exact ⟨quiet_clean p c _ (capture_clean p c b q (a*a) 𝟘),rfl⟩

theorem on_budget : CNNA.ClosedReturn.clean p c (live p c b) ∧ X (live p c b) = 𝟙 := by
    refine ⟨capture_clean p c b q (a*a) 𝟙,?_⟩
    change X (capture p c b q (a*a) 𝟙) = 𝟙
    rw [capture_active,middle,zero_mul,zero_add,one_mul]

theorem incompatible_outputs :
    (∀ n, e (quiet p c b) n = 𝟘) ∧
    (∀ n, 𝟘 < e (live p c b) n ∨ 𝟘 < e (live p c b) (s n)) ∧
    (∀ t : F, 𝟘 < t → ∃ m, ∀ n, TreeN.PathLE m n → e (live p c b) n < t) ∧
    ConvergesTo (emitted p c b (live p c b)) 𝟙 := by
    obtain ⟨hq,h₀⟩ := off_budget p c b
    obtain ⟨hl,h₁⟩ := on_budget p c b
    have hp : 𝟘 < X (live p c b) := by rw [h₁];exact TreeR.zero_lt_one
    obtain ⟨hm,ht,_,he⟩ := lifetime p c b _ hl hp
    rw [h₁] at he
    exact ⟨(always_dark p c b _ hq).mpr h₀,hm,ht,he⟩

end CNNA.SameRecord
