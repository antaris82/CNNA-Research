import Pulse14Drain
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
variable (q : C) (n b : TreeN)

def agrees (c : Site) (x y : Coupled p) :=
  x.1 = y.1 ∧ bank p c x.2 = bank p c y.2 ∧ inlet p c x.2 = inlet p c y.2 ∧
  tape p c x.2 o = (𝟘,𝟘)

def regular (g : FFLateralSite) (K : F) (z : Monitor p (H p)) :=
  z.free ≠ [] → IsFlag (readout g (fire g (blade p) (bias p) K z))

theorem regular_at (hk : ofQ (gain n) ≤ K) (i : TreeN) :
    regular g K (system m g K q n i).1 := by
  intro hn
  rcases TreeN.le_or_lt n i with hi|hi
  · obtain ⟨j,rfl⟩ := TreeN.exists_of_le hi
    exact False.elim (hn (frozen m g K q n j))
  rw [independent m g K q (TreeN.le_of_lt hi)]
  change IsFlag (readout g (supply p g K n (s i)))
  rw [value g K n hk hi]
  cases cut i
  · exact Or.inl rfl
  exact Or.inr rfl

theorem regular_slot (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    regular g K (circuit m g K q n b t (extra b)).1 := by
  obtain ⟨i,j,hj,rfl⟩ := split_turn b t
  rw [states _ _ _ _ _ _ i _ hj,PaperELink.single]
  split
  · exact regular_at m g K q n hk i
  exact fun h => False.elim (h rfl)

theorem one_debit {x y : Coupled p} (h : agrees c x y) (hy : regular g K y.1) :
    agrees c (debit m g K x) (tick m g K y) ∧
    tape p c (tick m g K x).2 o = tap c g y (tick m g K y) ∧
    E p (debit m g K x).2 + D (tape p c (tick m g K x).2 o) = E p x.2 := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  have hd : (tick m g K x).1 = (tick m g K y).1 := by
    rw [tick,tick,h0]
    split
    · exact h0
    rfl
  have hh : bank p c (tick m g K x).2 = bank p c (tick m g K y).2 ∧
      inlet p c (tick m g K x).2 = inlet p c (tick m g K y).2 ∧
      tape p c (tick m g K x).2 o = tap c g y (tick m g K y) ∧
      E p (tick m g K x).2 = E p x.2 := by
    by_cases hz : y.1.free = []
    · rw [tick,tick,h0,hz,tap_idle g hz]
      exact ⟨h1,h2,h3,rfl⟩
    have hu (v : Coupled p) (hv : v.1 = y.1) : tick m g K v =
        (fire g (blade p) (bias p) K y.1,
         switch m v.2 (readout g (fire g (blade p) (bias p) K y.1))) := by
      rw [tick,hv]
      split
      · contradiction
      rfl
    rw [hu x h0,hu y rfl]
    dsimp only
    rcases hy hz with ha|ha
    · rw [ha,PaperEPilot.empty,PaperEPilot.empty,tap_dim g (by exact ha)]
      exact ⟨h1,h2,h3,rfl⟩
    rw [ha,PaperEPilot.full,PaperEPilot.full,tap_full g (by exact ⟨hz,ha⟩)]
    have hc := bank_write m x.2
    rw [h1,h2,← bank_write] at hc
    refine ⟨congrArg Prod.fst hc,?_,congrArg Prod.snd hc,?_⟩
    · funext j
      rw [stream_step,stream_step,h2]
    · rw [← omegaHaarCompletion_pair_self,step_pair,omegaHaarCompletion_pair_self]
  refine ⟨⟨hd,(isolated_bank _ _).trans hh.1,(isolated_inlet _ _).trans hh.2.1,withdrawn _ _⟩,
       hh.2.2.1,(withdrawal_balance _ _).trans hh.2.2.2⟩

end CNNA.PaperELive
