import Link13Record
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

def push (b : TreeN) (y : C) (x : TreeN → C) : TreeN → C
  | [] => y
  | _::j => if L (s j) (s (s b)) then x j else ZC

def line (b : TreeN) (f : TreeN → C) : TreeN → TreeN → C
  | [] => fun _ => ZC
  | _::t => push b (f t) (line b f t)

def writePair (p : N) (v : C) (j : TreeN) : C :=
  ((row p v j).2,(row p v j).1)

def mix (p : N) (b : TreeN) (x : TreeN → C) : C :=
  let v := writePair p (x u) two
  let w := writePair p (x (s (s b))) (s two)
  (v.1+w.1,v.2+w.2)

def out (p : N) (b : TreeN) (f : TreeN → C) (t : TreeN) := mix p b (line b f t)

variable (b : TreeN) (f : TreeN → C)

theorem shift_read_at {j : TreeN} (hj : L j (s (s b))) (t : TreeN) :
    line b f (t+s j) j = f t := by
  induction j with
  | nil =>
    change line b f (t+s o) o = _
    rw [TreeN.add_succ,TreeN.add_zero];rfl
  | cons h j ih =>
    cases h
    change line b f (t+s (s j)) (s j) = _
    rw [TreeN.add_succ]
    change (if L (s j) (s (s b)) then line b f (t+s j) j else ZC) = _
    change L (s j) (s (s b)) at hj
    rw [ite_eq_left hj]
    exact ih (TreeN.le_trans (TreeN.le_succ _) hj)

theorem before_input {j t : TreeN} (ht : L t j) : line b f t j = ZC := by
  induction t generalizing j with
  | nil => rfl
  | cons h t ih =>
    cases h
    cases j with
    | nil => exact False.elim (TreeN.not_lt_zero t (TreeN.lt_of_succ_le ht))
    | cons h j =>
      cases h
      change (if L (s j) (s (s b)) then line b f t j else ZC) = ZC
      rw [ih (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le ht)),ite_self]

theorem past {j t : TreeN} (hj : L j (s (s b))) :
    line b f t j = ZC ∨ ∃ a, t = a+s j ∧ line b f t j = f a := by
  rcases TreeN.le_or_lt t j with h|h
  · exact Or.inl (before_input b f h)
  obtain ⟨a,ha⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt h)
  rw [TreeN.add_comm] at ha
  exact Or.inr ⟨a,ha,by rw [ha,shift_read_at b f hj]⟩

theorem silent_row (p : N) : writePair p ZC two = ZC ∧ writePair p ZC (s two) = ZC := by
  have hh (i : Bool) := all_writes p apparatus u rfl (TreeN.zero_le u) 𝟘 (-𝟘) i
  have hz (i : Bool) : MemoryTrain.channel ZC i = 𝟘 := by cases i <;> rfl
  have hr (i : Bool) := (hh i).2.2
  simp only [neg_zero,mul_zero,hz] at hr
  rw [writePair,writePair,row,row]
  dsimp only
  rw [neg_zero,(hr true).1,(hr false).1,(hr true).2.1,(hr false).2.1]
  exact ⟨rfl,rfl⟩

theorem dark_mix (p : N) (x : TreeN → C) (h : x u = ZC) (h' : x (s (s b)) = ZC) :
    mix p b x = ZC := by
  rw [mix,h,h',(silent_row p).1,(silent_row p).2]
  dsimp only
  rw [zero_add]

end CNNA.PaperELive
