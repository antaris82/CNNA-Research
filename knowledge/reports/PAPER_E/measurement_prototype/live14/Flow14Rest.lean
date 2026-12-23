import Flow14End
import Flow14Total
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



variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (n b : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "gen" => raw m g K n b
local notation "streaming" => out p b gen

theorem rails_bound (p : N) (b : TreeN) (f : TreeN → C) (t j : TreeN) :
    (lt u j → (buffered p b f t).1 j = ZC) ∧
    (lt (s (s b)) j → (buffered p b f t).2 j = ZC) := by
    cases t with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons h t =>
        cases j with
        | nil =>
            exact ⟨fun hu => False.elim (TreeN.not_lt_zero _ hu),fun hu => False.elim (TreeN.not_lt_zero _ hu)⟩
        | cons h j =>
            cases h
            exact ⟨fun h => ite_eq_right (fun k => TreeN.not_lt_of_le k h),
                fun h => ite_eq_right (fun k => TreeN.not_lt_of_le k h)⟩

include hk

theorem buffer_exhausted {t : TreeN} (ht : L (endAt n b) t) :
    buffered p b gen t = blank := by
    apply Prod.ext
    · funext j
      change (buffered p b gen t).1 j = ZC
      rcases TreeN.le_or_lt j u with hj|hj
      · have hu : L u (s (s b)) := TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)
        rw [(port_values p b gen t).1 j hj,spent_line m g K n b hk ht (TreeN.le_trans hj hu),(silent_row p).1]
      exact (rails_bound p b gen t j).1 hj
    funext j
    change (buffered p b gen t).2 j = ZC
    rcases TreeN.le_or_lt j (s (s b)) with hj|hj
    · rw [(port_values p b gen t).2 j hj,spent_line m g K n b hk ht hj,(silent_row p).2]
    exact (rails_bound p b gen t j).2 hj

variable (h : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
local notation "atRank" => date g endMonitor n h
local notation "sizeN" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
local notation "closeAt" => (startAt + elapsed delay (block sizeN))
local notation "G" => ffDRPRecordGain apparatus u
include h

theorem close_bound (r : Setup p) : L closeAt (endAt n b) := by
    have hc := funded m g K n b hk h r
    rw [reserve,variableBudget,← TreeN.add_assoc,TreeN.add_comm startAt,TreeN.add_assoc] at hc
    exact TreeN.le_of_add_le_add_left hc

theorem all_sent (r : Setup p) {t : TreeN} (ht : L closeAt t) : streaming t = ZC := by
    obtain ⟨v,hv⟩ := TreeN.exists_of_le ht
    rw [TreeN.add_assoc] at hv
    let j := elapsed delay (block sizeN)+v
    have bound : L (elapsed delay (block sizeN)) j := TreeN.le_add _ _
    have ht' : t = startAt+j := hv
    have hs := source_schedule m g K n b hk h
    have hd (i : Bool) : mode (streaming t) i = 𝟘 := by
        rw [ht',waveform r hs]
        rcases CNNA.PaperERadar.classified r sizeN delay i j with he|⟨j',hj,hk',_⟩
        · exact he
        have hle : L (block sizeN) j' := by
            rcases TreeN.le_or_lt (block sizeN) j' with hle|hle
            · exact hle
            have hm := CNNA.PaperEPadding.clock_mono delay (TreeN.succ_le_of_lt hle)
            have hn := TreeN.le_trans hm bound
            rw [hj] at hn
            have hg : L (s (elapsed delay j')) (elapsed delay (s j')) := TreeN.le_add _ _
            exact False.elim (TreeN.lt_irrefl _ (TreeN.lt_of_succ_le (TreeN.le_trans hg hn)))
        exact False.elim (TreeN.lt_irrefl _ (TreeN.lt_of_succ_le (TreeN.le_trans hk' hle)))
    exact Prod.ext (hd true) (hd false)

theorem final_charge (r : Setup p) {t : TreeN} (ht : L closeAt t) :
    packetPair streaming streaming t = num sizeN * G := by
    obtain ⟨v,rfl⟩ := TreeN.exists_of_le ht
    clear ht
    induction v with
    | nil =>
        rw [show closeAt+[] = closeAt from TreeN.add_zero _,← caught_energy r]
        exact prefix_charge r (source_schedule m g K n b hk h) (TreeN.le_refl _)
    | cons j v ih =>
        cases j
        change packetPair streaming streaming (closeAt+s v) = _
        rw [TreeN.add_succ]
        change packetPair streaming streaming (closeAt+v)
          + ((streaming (closeAt+v)).1*(streaming (closeAt+v)).1
          + (streaming (closeAt+v)).2*(streaming (closeAt+v)).2) = _
        rw [all_sent m g K n b hk h r (TreeN.le_add _ _),ih]
        dsimp only
        rw [zero_mul,zero_add,add_zero]

end CNNA.PaperELive
