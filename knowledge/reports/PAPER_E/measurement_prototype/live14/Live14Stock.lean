import Live14Rails
import Pulse14Match
import Link13Experiment
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink
namespace CNNA.PaperELive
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
set_option maxHeartbeats 640000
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
open CNNA.PaperEHerald (tailAt)
open CNNA.PaperEPadding (mode clock_mono)
open CNNA.PaperERadar (emitted emptySlots)
local notation "two" => TreeN.two
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "ZC" => ((𝟘,𝟘) : C)
local notation "wave" => CNNA.PaperESpace.stream

open CNNA.PaperEPadding (variableBudget)

def reserve {p : N} (r : Setup p) (n b : TreeN) :=
  (r.a+r.b) + (divider b*(n+four)+extra b)

theorem locate_bound (a : TreeN → Bool) (k n : TreeN) : L (locate a k n) n := by
  induction n with
  | nil => exact TreeN.le_refl _
  | cons c n ih =>
    cases c
    rw [locate]
    split
    · exact TreeN.le_succ _
    exact TreeN.le_trans ih (TreeN.le_succ _)

theorem absent (a : TreeN → Bool) (k n : TreeN)
    (h : ∀ i, lt i n → ¬ Accepted a k i) : locate a k n = o := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    rw [locate,ite_eq_right (show ¬ (a n = true ∧ prior a n = k) from h n (TreeN.lt_of_succ_le (TreeN.le_refl _)))]
    exact ih fun i e => h i (TreeN.lt_of_succ_le
      (TreeN.le_trans (TreeN.succ_le_of_lt e) (TreeN.le_succ _)))

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (n b : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
variable (h : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "sizeN" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
include hk h

theorem absent_date {k : TreeN} (hsize : sizeN = k) : atRank k = o := by
  apply absent
  intro i hi he
  have ha := on_tape m g K ideal n hk h i (TreeN.succ_le_of_lt hi)
  have he' : event m g K ideal n i ∧ prior cut i = k :=
    ⟨(event_iff m g K ideal n hk i).mpr ⟨hi,ha.symm.trans he.1⟩,
      (tape_prior _ (on_tape m g K ideal n hk h) (TreeN.le_of_lt hi)).symm.trans he.2⟩
  have hh := ((date_iff m g K ideal n hk h k i).mp he').1
  rw [hsize] at hh
  exact TreeN.lt_irrefl _ (TreeN.lt_of_succ_le hh)

theorem funded (r : Setup p) :
    L (startAt + variableBudget r.a r.b sizeN delay) (reserve r n b) := by
  rw [variableBudget,← TreeN.add_assoc,TreeN.add_comm startAt,TreeN.add_assoc]
  apply TreeN.add_le_add_left
  rw [TreeN.add_assoc (divider b*atRank o),TreeN.add_comm (extra b),← TreeN.add_assoc]
  apply TreeN.add_le_add_right
  cases hs : sizeN with
  | nil =>
    change L (divider b*atRank o + o) _
    rw [TreeN.add_zero]
    exact TreeN.mul_le_mul_left _ (TreeN.le_trans (locate_bound _ _ _) (TreeN.le_add n four))
  | cons i k =>
    cases i
    change sizeN = s k at hs
    have hc := origin_time m g K n b hk h (k:=k) (by rw [hs];exact TreeN.le_refl _)
    have ht := span_eq delay k u
    rw [span_plan,show u = s o from rfl,TreeN.add_succ,TreeN.add_zero] at ht
    have hz : stride atRank k = four := by
      rw [stride,absent_date m g K n hk h hs]
      have hd : TreeN.diff (atRank k) o = o := by cases atRank k <;> rfl
      rw [hd]
      exact TreeN.le_antisymm (TreeN.maxN_le (TreeN.le_refl _) (TreeN.zero_le _)) (TreeN.le_maxN_left _ _)
    change L (divider b*atRank o + elapsed delay (block (s k))) _
    rw [ht,rate,hz,hc.1,← TreeN.add_assoc,← TreeN.left_distrib,← hc.2,← TreeN.left_distrib]
    exact TreeN.mul_le_mul_left _ (TreeN.add_le_add_right _ (locate_bound _ _ _))

def raw (t : TreeN) := output m g K b (supplyLine m g K ideal n b t)

theorem source_schedule : Fires atRank b sizeN startAt (raw m g K n b) := by
  constructor
  · intro k hl
    rw [raw,agreement m g K ideal n b hk]
    exact launch_clock m g K n b hk h hl rfl
  intro t
  rw [raw,agreement m g K ideal n b hk]
  obtain ⟨i,j,hj,rfl⟩ := split_turn b t
  rcases TreeN.eq_or_lt_of_le hj with hj'|hj'
  · subst j
    by_cases he : lt i n ∧ cut i = true
    · have ha := (event_iff m g K ideal n hk i).mpr he
      obtain ⟨hl,ha'⟩ := (date_iff m g K ideal n hk h _ _).mp ⟨ha,rfl⟩
      exact Or.inr ⟨prior cut i,hl,(on_clock m g K n b hk h hl).mp
        ((next_gate b i).trans (congrArg (fun z => divider b*s z) ha'))⟩
    exact Or.inl (silent m g K ideal n b hk (fun ha =>
      he ((event_iff m g K ideal n hk i).mp ((crossing m g K ideal n b i).mp ha))))
  left
  rw [source,states _ _ _ _ _ _ i _ hj,PaperELink.single,ite_eq_right (Ne.symm (TreeN.ne_of_lt hj'))]
  rfl

end CNNA.PaperELive
