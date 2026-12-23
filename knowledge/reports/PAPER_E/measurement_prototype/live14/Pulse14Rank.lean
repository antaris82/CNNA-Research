import Pulse14Read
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
open CNNA.NullScreen (Lorentz)
open CNNA.PaperERadar (Echo backdate emitted record from_record)
open CNNA.PaperEClock (runAt pauseSum padded_rounds)
open CNNA.PaperEPadding (variableBudget)
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (n b : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
variable (h : CNNA.PaperETrigger.Live.clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "counted" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
include hk h

theorem launch {k t : TreeN} (hl : L (s k) counted) (he : s t = divider b*s (atRank k)) :
    source m g K ideal n b t = turn ideal k := by
  obtain ⟨hv,hr⟩ := (date_iff m g K ideal n hk h k _).mpr ⟨hl,rfl⟩
  rw [release m g K ideal n b hk hv he,hr]

theorem support {t : TreeN} (hn : source m g K ideal n b t ≠ (𝟘,𝟘)) :
    ∃ k, L (s k) counted ∧ s t = divider b*s (atRank k) := by
  obtain ⟨i,hi,he⟩ := (edges m g K ideal n b t).mp (active m g K ideal n b hk hn)
  obtain ⟨hl,hd⟩ := (date_iff m g K ideal n hk h (prior cut i) i).mp ⟨hi,rfl⟩
  exact ⟨prior cut i,hl,he.trans (congrArg (fun x => divider b*s x) hd)⟩

theorem on_clock {k t : TreeN} (hl : L (s k) counted) :
    s t = divider b*s (atRank k) ↔
      t = (divider b * atRank o + extra b) + elapsed delay (block k) := by
  obtain ⟨hj,hh⟩ := origin_time m g K n b hk h hl
  have hx : s ((divider b * atRank o + extra b) + elapsed delay (block k)) =
      divider b*s (atRank k) := by
    rw [← TreeN.succ_add,next_gate,hj,← TreeN.left_distrib,TreeN.succ_add,← hh]
  rw [← hx]
  exact ⟨fun h => (List.cons.inj h).2,congrArg s⟩

theorem launch_clock {k t : TreeN} (hl : L (s k) counted)
    (ht : t = (divider b * atRank o + extra b) + elapsed delay (block k)) :
    source m g K ideal n b t = turn ideal k :=
  launch m g K n b hk h hl ((on_clock m g K n b hk h hl).mpr ht)

theorem support_clock {t : TreeN} (hn : source m g K ideal n b t ≠ (𝟘,𝟘)) :
    ∃ k, L (s k) counted ∧ t = (divider b * atRank o + extra b) + elapsed delay (block k) := by
  obtain ⟨k,hl,ht⟩ := support m g K n b hk h hn
  exact ⟨k,hl,(on_clock m g K n b hk h hl).mp ht⟩

theorem exact_source {t : TreeN} :
    source m g K ideal n b t ≠ (𝟘,𝟘) ↔
    ∃ k, L (s k) counted ∧ t = (divider b * atRank o + extra b) + elapsed delay (block k) := by
  refine ⟨support_clock m g K n b hk h,?_⟩
  rintro ⟨k,hl,ht⟩ he
  rw [launch_clock m g K n b hk h hl ht] at he
  have hx : capacity (turn ideal k) = 𝟙 := by rw [capacity,turn_norm]; exact ideal_unit
  rw [he,capacity,r173RotationNorm] at hx
  dsimp only at hx
  rw [zero_mul,zero_add,mul_zero] at hx
  exact TreeR.lt_irrefl _ (hx ▸ (TreeR.zero_lt_one (K:=QStar)))

end CNNA.PaperELive
