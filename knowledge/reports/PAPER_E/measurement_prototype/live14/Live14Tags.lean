import Live14Device
import Det14Counts
import Pulse14Dark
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

open CNNA.PaperEHerald (band margin early late early_pos early_late power classify)
open CNNA.PaperETemporal.GateLedger (Near)

theorem signs (p : N) (k : TreeN) :
    power (writePair p (turn ideal k) two) = early ∧
    power (writePair p (turn ideal k) (s two)) = late := by
  have hh := writer_rows p (s k) (TreeN.le_refl (s k))
  have he := CNNA.PaperEHerald.split (p:=p) (s k) (TreeN.le_refl (s k))
  dsimp only at he
  rw [← hh.2.2.1,← hh.2.2.2]
  exact ⟨he.2.2.1,he.2.2.2⟩

theorem pulse_levels {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C} (h : Fires a b n δ f)
    (p : N) (t : TreeN) :
    let v := power (out p b f (δ+t))
    v = 𝟘 ∨ (∃ k, L (s k) n ∧ t = lead (plan a b) k ∧ v = early) ∨ v = late := by
  rcases early_line h t with hz|⟨k,hk,he⟩
  · rcases late_line h t with hw|⟨k,hk,he⟩
    · left
      rw [out,dark_mix b p _ hz hw]
      change CNNA.PaperETrain.dose 𝟘 + CNNA.PaperETrain.dose 𝟘 = 𝟘
      rw [CNNA.PaperETrain.dose,zero_mul,zero_mul,zero_add]
    right;right
    rw [he,trailing_out h p hk,(signs p k).2]
  right;left
  refine ⟨k,hk,he,?_⟩
  rw [he,leading_out h p hk,(signs p k).1]

def tags (δ : TreeN) (y : TreeN → F) (t : TreeN) := band (y (δ+t))

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN)
local notation "live" => runLive m g K r n b

def portPower (t : TreeN) := power (sampleAt m g K r n b t)

theorem tape_dark (t j a : TreeN) : tape p c ((live t).loop j).2 a = ZC := by
  rw [factor]
  exact no_copy m g K ideal n b t j a

theorem monitor_equal (i : TreeN) :
    ((live (divider b*i)).loop o).1 = (system m g K ideal n i).1 := by
  rw [factor]
  exact live_monitor m g K ideal n b i

variable (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
variable (h : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "sizeN" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
include hk h

theorem robust_live {e : F} (he : margin e) (y : TreeN → F)
    (hy : ∀ t, Near (y t) (portPower m g K r n b t) e) :
    aligned sizeN delay (tags startAt y) := by
  intro t
  have hs := source_schedule m g K n b hk h
  have hp := hy (startAt+t)
  rw [portPower,signed_output] at hp
  have ht := pulse_levels hs p t
  dsimp only at ht
  have h₀ : ∀ v : F, (v = 𝟘 ∨ (∃ k, L (s k) sizeN ∧ t = lead delay k ∧ v = early) ∨ v = late) →
      v = 𝟘 ∨ v = early ∨ v = late := by
    rintro v (hv|⟨_,_,_,hv⟩|hv)
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    exact Or.inr (Or.inr hv)
  rw [tags,classify (h₀ _ ht) he hp]
  constructor
  · intro hv
    rcases ht with hz|⟨k,hl,hh,_⟩|hl
    · rw [hv] at hz
      have hu := early_pos
      rw [hz] at hu
      exact False.elim (TreeR.lt_irrefl _ hu)
    · exact ⟨k,hl,hh⟩
    rw [hv] at hl
    have hu := early_late
    rw [hl] at hu
    exact False.elim (TreeR.lt_irrefl _ hu)
  rintro ⟨k,hl,rfl⟩
  rw [leading_out hs p hl,(signs p k).1]

end CNNA.PaperELive
