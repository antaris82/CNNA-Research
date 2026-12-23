import Live14Experiment
import Det14Gain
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

open CNNA.PaperELag.Long (reach Test gate_checkpoints)
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite)

theorem no_divider (k : TreeN) :
    ∃ B₀, ∀ w, L B₀ w → ∃ n J, L n (s (fiveN*coverage w reach)) ∧
      ∀ j, L J j → ∀ r : Setup p, 𝟙 ≤ r.κ →
        ∀ K, ofQ (gain n) ≤ K → Trial m g K {r with K := num j} n o w k := by
  obtain ⟨B₀,hB⟩ := gate_checkpoints (root:=p) k
  refine ⟨B₀,fun w hw => ?_⟩
  obtain ⟨n,hn,hu⟩ := CNNA.PaperEPilot.build m g (coverage w reach)
  obtain ⟨J,hJ⟩ := fast_gain (coverage w reach)
  refine ⟨n,J,hn,fun j hj r hr K hk => ?_⟩
  obtain ⟨hg,hs⟩ := hJ j hj r hr
  obtain ⟨h,hc,_⟩ := hu K hk
  exact certify m g K _ n o hk hg.1 h hc (hB w hw _ _ (hs _))

theorem direct_clock (K : F) (r : Setup p) (n : TreeN) (hk : ofQ (gain n) ≤ K)
    (t : TreeN) :
    front m g K r n o t ≠ ZC ↔ lt t n ∧ cut t = true := by
  rw [instant,raw,agreement m g K ideal n o hk]
  constructor
  · intro hn
    obtain ⟨i,hi,he⟩ := (edges m g K ideal n o t).mp (active m g K ideal n o hk hn)
    rw [show divider o = u from rfl,TreeN.one_mul] at he
    rw [(List.cons.inj he).2]
    exact (event_iff m g K ideal n hk i).mp hi
  intro hi hn
  have he : s t = divider o * s t := (TreeN.one_mul _).symm
  rw [release m g K ideal n o hk ((event_iff m g K ideal n hk t).mpr hi) he] at hn
  have hx : capacity (turn ideal (prior cut t)) = 𝟙 := by rw [capacity,turn_norm]; exact ideal_unit
  rw [hn,capacity,r173RotationNorm] at hx
  dsimp only at hx
  rw [zero_mul,zero_add,mul_zero] at hx
  exact TreeR.lt_irrefl _ (hx ▸ (TreeR.zero_lt_one (K:=QStar)))

end CNNA.PaperELive
