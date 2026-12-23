import Live14Cadence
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

open CNNA.PaperELag.Long (reach Test gate_checkpoints paced_checkpoints)
open CNNA.PaperEHerald (margin)
open CNNA.PaperETemporal.GateLedger (Near)
open CNNA.PaperEPadding (variableBudget)
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN)
local notation "dev" => whole m g K r n b
local notation "pairAt" => instruments m g K r n b
local notation "active" => front m g K r n b
local notation "intensity" => portRead m g K r n b
local notation "initial" => leadIn b

def Trial (w k : TreeN) : Prop :=
  let v := ((dev (divider b*n)).driver o).1
  let z := coverage w reach
  ∃ h : clean g v n o,
    let a := date g v n h
    let d := plan a b
    CNNA.PaperEPilot.tally g v n o h = z ∧
    (∀ t j age, tape p c ((dev t).driver j).2 age = ZC) ∧
    (∀ t, account b (dev (s t)) = account b (dev t)) ∧
    (∀ t, active t ≠ ZC ↔ ∃ i, L (s i) z ∧ t = initial + elapsed d (block i)) ∧
    (∀ i, L (s i) z → active (initial + elapsed d (block i)) = turn ideal i) ∧
    Tracks r z d initial pairAt ∧ Settled r z d initial pairAt ∧
    (∀ i, L (s (s i)) z →
      (rise r d initial pairAt false i ∧ ¬rise r d initial pairAt true i) ∨
      (¬rise r d initial pairAt false i ∧ rise r d initial pairAt true i)) ∧
    (∀ i l, L (s (i+l)) z → distance d i l = divider b * separation a i l) ∧
    ∀ e, margin e → ∀ y, (∀ t, Near (y t) (intensity t) e) →
      aligned z d (tags initial y) ∧ LiveCounts r w d initial pairAt (tags initial y) k

theorem certify {w k : TreeN} (hk : ofQ (gain n) ≤ K) (hr : 𝟘 ≤ r.K)
    (h : clean g (system m g K ideal n n).1 n o)
    (hs : CNNA.PaperEPilot.tally g (system m g K ideal n n).1 n o h = coverage w reach)
    (ht : Test r w (plan (date g (system m g K ideal n n).1 n h) b) k) :
    Trial m g K r n b w k := by
  let a := date g (system m g K ideal n n).1 n h
  let d := plan a b
  have hp : L u (CNNA.PaperEPilot.tally g (system m g K ideal n n).1 n o h) := by
    rw [hs]
    exact TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)
  have he := first_rank m g K n hk h hp
  have hh : Tracks r (coverage w reach) d initial pairAt := by
    have hu := receivers m g K r n b hk h hr
    rw [he,hs] at hu
    rw [instrument_eq]
    exact hu
  unfold Trial
  rw [pilot_read]
  refine ⟨h,hs,no_packets m g K r n b,balanced_run m g K r n b hk,?_,?_,hh,
    live_schedule r _ _ _ _ hh ht.1,fun i hi => live_exclusive r _ _ _ _ hh ht.1 hi,?_,?_⟩
  · intro t
    have hz := from_loop m g K r n b hk h t
    rwa [hs] at hz
  · intro i hi
    rw [instant]
    have hu := (source_schedule m g K n b hk h).rise i (by rwa [hs])
    rwa [he] at hu
  · intro i l hl
    exact (exact_pace m g K ideal n hk h b i l (by rwa [hs])).2
  · intro e hm y hy
    rw [levels_eq] at hy
    have ha := robust_live m g K r n b hk h hm y hy
    rw [hs,he] at ha
    exact ⟨ha,live_from_test r w d initial pairAt _ hh ht ha⟩

theorem autonomous (hg : CNNA.PaperEClock.gain r) (hκ : 𝟙 < r.κ) (k : TreeN) :
    ∃ B₀, ∀ w, L B₀ w → ∃ n b, L n (s (fiveN*coverage w reach)) ∧
      ∀ K, ofQ (gain n) ≤ K → Trial m g K r n b w k := by
  obtain ⟨B₀,hB⟩ := paced_checkpoints r hg hκ k
  refine ⟨B₀,fun w hw => ?_⟩
  obtain ⟨b,hb⟩ := hB w hw
  obtain ⟨n,hn,hu⟩ := CNNA.PaperEPilot.build m g (coverage w reach)
  refine ⟨n,b,hn,fun k' hk => ?_⟩
  obtain ⟨h,hc,_⟩ := hu k' hk
  exact certify m g k' r n b hk hg.1 h hc (hb _).1

end CNNA.PaperELive
