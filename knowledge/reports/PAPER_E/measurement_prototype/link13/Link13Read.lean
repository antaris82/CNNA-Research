import Pilot12Experiment
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperELink
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN

def locate (a : TreeN → Bool) (k : TreeN) : TreeN → TreeN
  | [] => o
  | _::j => if a j = true ∧ prior a j = k then j else locate a k j

theorem located (a : TreeN → Bool) {k i n : TreeN} (hi : lt i n) (ha : Accepted a k i) :
    locate a k n = i := by
  induction n with
  | nil => exact False.elim (TreeN.not_lt_zero i hi)
  | cons h j ih =>
    cases h
    change lt i (s j) at hi
    rw [locate]
    split
    · rename_i e; exact CNNA.PaperESync.unique a e ha
    · rename_i e
      rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hi) with rfl|h
      · exact False.elim (e ha)
      exact ih h

theorem tape_prior (a : TreeN → Bool) {n : TreeN} (ha : ∀ t, L (s t) n → a t = cut t)
    {i : TreeN} (hi : L i n) : prior a i = prior cut i := by
  induction i with
  | nil => rfl
  | cons h i ih =>
    cases h
    change L (s i) n at hi
    change prior a (s i) = prior cut (s i)
    rw [prior_succ,prior_succ,ha i hi,ih (TreeN.le_trans (TreeN.le_succ _) hi)]

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

theorem clean_age (x : Monitor p (H p)) {n a t : TreeN}
    (h : clean g x n a) (ht : L (s t) n) :
    IsFlag (flagAt g x (a + TreeN.diff (s t) n)) := by
  induction n generalizing a with
  | nil => exact False.elim (TreeN.not_lt_zero t (TreeN.lt_of_succ_le ht))
  | cons j n ih =>
    cases j
    change L (s t) (s n) at ht
    change IsFlag (flagAt g x (a + TreeN.diff (s t) (s n)))
    have hd : TreeN.diff (s n) (s n) = o := TreeN.add_left_cancel ((TreeN.add_diff (TreeN.le_refl (s n))).trans (TreeN.add_zero _).symm)
    rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le ht)) with e|e
    · rw [e,hd,TreeN.add_zero]
      exact h.1
    have hh := TreeN.succ_le_of_lt e
    have he : TreeN.diff (s t) (s n) = s (TreeN.diff (s t) n) := by
      apply TreeN.add_left_cancel (k:=s t)
      rw [TreeN.add_diff ht,TreeN.add_succ,TreeN.add_diff hh]
    rw [he,TreeN.add_succ,← TreeN.succ_add]
    exact ih h.2 hh

def bits (x : Monitor p (H p)) (n : TreeN) (h : clean g x n o) (t : TreeN) :=
  if ht : L (s t) n then (readFlag _ (clean_age g x h ht)).1 else false

variable (q : C) (n : TreeN)
local notation "finalState" => system m g K q n n

theorem on_tape (hk : ofQ (gain n) ≤ K) (h : clean g finalState.1 n o)
    (t : TreeN) (ht : L (s t) n) : bits g finalState.1 n h t = cut t := by
  rw [bits,dite_eq_left ht]
  apply forced _ (readFlag _ _).2
  have hh := lamp_history m g K q n hk (t:=t) (a:=TreeN.diff (s t) n)
    (by rw [TreeN.add_diff ht]; exact TreeN.le_refl _)
  rw [TreeN.add_diff ht] at hh
  rw [TreeN.zero_add]
  exact hh

def date (x : Monitor p (H p)) (n : TreeN) (h : clean g x n o) (k : TreeN) :=
  locate (bits g x n h) k n

theorem date_iff (hk : ofQ (gain n) ≤ K) (h : clean g finalState.1 n o)
    (k t : TreeN) :
    (event m g K q n t ∧ prior cut t = k) ↔
      L (s k) (tally g finalState.1 n o h) ∧ t = date g finalState.1 n h k := by
  obtain ⟨_,he,_⟩ := recover_rows m g K q n hk
  rw [he,event_iff m g K q n hk]
  have aux {i : TreeN} (hi : lt i n) (ha : Accepted cut k i) :
      date g finalState.1 n h k = i := by
    refine located _ hi ⟨?_,?_⟩
    · exact (on_tape m g K q n hk h i (TreeN.succ_le_of_lt hi)).trans ha.1
    exact (tape_prior _ (on_tape m g K q n hk h) (TreeN.le_of_lt hi)).trans ha.2
  constructor
  · rintro ⟨⟨ht,hc⟩,hp⟩
    have hu := CNNA.PaperESync.prior_mono cut (TreeN.succ_le_of_lt ht)
    rw [prior_succ,hc,hp] at hu
    exact ⟨hu,(aux ht ⟨hc,hp⟩).symm⟩
  · rintro ⟨hl,rfl⟩
    obtain ⟨i,hi,ha⟩ := CNNA.PaperESync.accepted_before cut (TreeN.lt_of_succ_le hl)
    rw [aux hi ha]
    exact ⟨⟨hi,ha.1⟩,ha.2⟩

end CNNA.PaperELink
