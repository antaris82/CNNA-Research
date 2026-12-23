import Live14Omega
import Flow14Rest
import Action13Windows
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

open CNNA.PaperEAction (test test_iff test_four)
def leadIn (b : TreeN) := divider b*four + extra b

theorem before_four :
    prior cut four = o ∧ ∀ t, lt t four → cut t = false := by
  have off (t : TreeN) (ht : test t = false) : cut t = false :=
    Bool.eq_false_iff.mpr (fun e => Bool.false_ne_true (ht.symm.trans ((test_iff _).mpr e)))
  have a := off o (by decide +kernel)
  have b := off u (by decide +kernel)
  have c := off (s u) (by decide +kernel)
  have d := off (s (s u)) (by decide +kernel)
  constructor
  · rw [prior_succ,d,prior_succ cut (s u),c,prior_succ cut u,b]
    change prior cut (s o) = o
    rw [prior_succ,a]
    rfl
  rintro (_|⟨j,_|⟨k,_|⟨v,_|⟨w,t⟩⟩⟩⟩) ht
  · exact a
  · cases j; exact b
  · cases j; cases k; exact c
  · cases j; cases k; cases v; exact d
  cases j; cases k; cases v; cases w
  exact False.elim (TreeN.not_lt_of_le (TreeN.PathLE.succ_le _ _
    (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _
       (TreeN.PathLE.succ_le _ _ (TreeN.zero_le t))))) ht)

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
variable (h : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "sizeN" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
local notation "dev" => whole m g K r n b

def front (t : TreeN) := output m g K b (dev t).driver

theorem instant (t : TreeN) : front m g K r n b t = raw m g K n b t := by
  rw [front,same_run,embed,factor];rfl

include hk h

theorem first_rank (hp : L u sizeN) : atRank o = four := by
  have hf := ((date_iff m g K ideal n hk h o _).mpr ⟨hp,rfl⟩).1
  obtain ⟨hi,hc⟩ := (event_iff m g K ideal n hk _).mp hf
  have hn : lt four n := by
    rcases TreeN.le_or_lt four (atRank o) with hl|hl
    · exact TreeN.lt_of_le_of_lt hl hi
    exact False.elim (Bool.false_ne_true ((before_four.2 _ hl).symm.trans hc))
  exact ((date_iff m g K ideal n hk h o four).mp
    ⟨(event_iff m g K ideal n hk _).mpr ⟨hn,(test_iff _).mp test_four⟩,before_four.1⟩).2.symm

theorem from_loop (t : TreeN) :
    front m g K r n b t ≠ ZC ↔ ∃ k, L (s k) sizeN ∧ t = leadIn b + elapsed delay (block k) := by
  rw [instant,raw,agreement m g K ideal n b hk,exact_source m g K n b hk h]
  have first {k : TreeN} (hl : L (s k) sizeN) : atRank o = four :=
    first_rank m g K n hk h (TreeN.le_trans (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)) hl)
  constructor
  · rintro ⟨k,hl,he⟩
    rw [first hl] at he
    exact ⟨k,hl,he⟩
  rintro ⟨k,hl,he⟩
  exact ⟨k,hl,by rw [first hl];exact he⟩

theorem gap_law {k : TreeN} (hl : L (s (s k)) sizeN) :
    let j := divider b*s (atRank k)
    let v := divider b*s (atRank (s k))
    (v = j + divider b*four ∨ v = j + divider b*fiveN) ∧
      front m g K r n b (divider b*atRank k+extra b) = turn ideal k ∧
      front m g K r n b (divider b*atRank (s k)+extra b) = turn ideal (s k) := by
  obtain ⟨he,hv⟩ := raw_next m g K ideal n hk h hl
  refine ⟨?_,?_,?_⟩
  · rw [he,← TreeN.succ_add,TreeN.left_distrib]
    rcases hv with a|a
    · left;rw [a]
    right;rw [a]
  · rw [instant,raw,agreement m g K ideal n b hk]
    exact launch m g K n b hk h (TreeN.le_trans (TreeN.le_succ _) hl) (next_gate b _)
  rw [instant,raw,agreement m g K ideal n b hk]
  exact launch m g K n b hk h hl (next_gate b _)

end CNNA.PaperELive
