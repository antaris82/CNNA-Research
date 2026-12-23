import Link13Scale
import Time13Frame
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
open CNNA.NullScreen (Lorentz)
open CNNA.PaperERadar (Echo backdate emitted record from_record)
open CNNA.PaperEClock (runAt pauseSum padded_rounds)
open CNNA.PaperEPadding (variableBudget)
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock

theorem times_four (k : TreeN) : block k = four*k := by
  induction k with
  | nil => exact (TreeN.mul_zero four).symm
  | cons h k ih =>
    cases h
    change block (s k) = four * s k
    rw [CNNA.PaperETrain.tick_step,ih,TreeN.mul_succ]
    rfl

theorem block_of {j n : TreeN} (hj : L (s j) (block n)) :
    ∃ k y, L (s k) n ∧ lt y four ∧ j = block k + y := by
  obtain ⟨k,y,hy,he⟩ := split_turn (s fiveN) j
  change j = four*k+y at he
  rw [← times_four] at he
  refine ⟨k,y,?_,TreeN.lt_of_succ_le (TreeN.PathLE.succ_le _ _ hy),he⟩
  rcases TreeN.le_or_lt n k with hv|hv
  · have hh := TreeN.mul_le_mul_left four hv
    rw [← times_four,← times_four] at hh
    exact False.elim (TreeN.not_lt_of_le (TreeN.le_trans hh
      (show L (block k) j from by rw [he];exact TreeN.le_add _ _)) (TreeN.lt_of_succ_le hj))
  exact TreeN.succ_le_of_lt hv

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (n b : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
variable (h : CNNA.PaperETrigger.Live.clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "counted" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
include hk h

theorem origin_time {k : TreeN} (hl : L (s k) counted) :
    elapsed delay (block k) = divider b * separation atRank o k ∧
    atRank k = atRank o + separation atRank o k := by
  have hp := exact_pace m g K ideal n hk h b o k (by rw [TreeN.zero_add];exact hl)
  have he := span_eq delay o k
  rw [TreeN.zero_add,same_span,hp.2,show elapsed delay (block o) = o from rfl,TreeN.zero_add] at he
  exact ⟨he,hp.1⟩

theorem trace_to_source (r : Setup p) (i : Bool) (hg : CNNA.PaperEClock.gain r)
    (Λ : Lorentz) (z : R175Coordinates) {e t a : TreeN}
    (he : Echo r i e) (ht : L t (variableBudget r.a r.b counted delay))
    (hr : Stored p r.g (record r counted delay i t a)) :
    let corrected := backdate i Λ z e a (runAt r counted delay t)
    ∃ k y, L (s k) counted ∧ lt y four ∧
      (∀ j, corrected = num (s (elapsed delay j)) ↔ j = block k + y) ∧
      emitted r counted delay i (s (elapsed delay (block k + y))) ≠ 𝟘 ∧
      edge m g K ideal n b (divider b * atRank k + extra b) ∧
      tape p c (circuit m g K ideal n b (divider b*s (atRank k)) o).2 o = turn ideal k ∧
      atRank k = atRank o + separation atRank o k ∧
      corrected = num (s (divider b * separation atRank o k + (y + pauseSum delay (block k) y))) := by
  obtain ⟨j,hj,hv,hn,hu⟩ := from_record r counted delay i hg Λ z he ht hr
  obtain ⟨k,y,hl,hy,hpos⟩ := block_of hj
  subst j
  obtain ⟨hz,hq⟩ := origin_time m g K n b hk h hl
  obtain ⟨ev,hk'⟩ := (date_iff m g K ideal n hk h k _).mpr ⟨hl,rfl⟩
  obtain ⟨hi,hc⟩ := (event_iff m g K ideal n hk _).mp ev
  refine ⟨k,y,hl,hy,fun j => ⟨hu j,fun h => h.symm ▸ hv⟩,hn,
    (crossing m g K ideal n b _).mpr ev,?_,hq,?_⟩
  · rw [gate]
    exact (CNNA.PaperERotor.pulse_at m g K ideal n hk hi ⟨hc,hk'⟩).2
  rw [hv,padded_rounds,hz]

end CNNA.PaperELink
