import Live14Stock
import Flow14Ledger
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


def endAt (n b : TreeN) := divider b*(n+four)+extra b

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (n b : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "gen" => raw m g K n b
local notation "streaming" => out p b gen
include hk

theorem raw_exhausted {t : TreeN} (ht : L (divider b*n) t) : gen t = ZC := by
    rw [raw,agreement m g K ideal n b hk]
    apply silent m g K ideal n b hk
    intro he
    obtain ⟨i,hi,hu⟩ := (edges m g K ideal n b t).mp he
    have hc := TreeN.mul_le_mul_left (divider b)
      (TreeN.succ_le_of_lt ((event_iff m g K ideal n hk i).mp hi).1)
    rw [← hu] at hc
    exact TreeN.lt_irrefl _ (TreeN.lt_of_succ_le (TreeN.le_trans hc ht))

theorem spent_line {t j : TreeN} (ht : L (endAt n b) t) (hj : L j (s (s b))) :
    line b gen t j = ZC := by
    rcases past b gen (t:=t) hj with he|⟨a,ha,he⟩
    · exact he
    have hd : L (s j) (period b) :=
        TreeN.le_trans (TreeN.PathLE.succ_le _ UnitChild.only hj) (TreeN.PathLE.succ_le _ _
          (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _
            (TreeN.le_trans (TreeN.le_add b b) (TreeN.le_succ _)))))
    have hw := (shortest b _).mpr (TreeN.le_refl (divider b))
    have h' := TreeN.add_le_add_left (divider b*n) (TreeN.le_trans hd hw)
    rw [← TreeN.left_distrib] at h'
    have h'' := TreeN.le_trans h' (TreeN.le_trans (TreeN.le_add _ (extra b)) ht)
    rw [ha,TreeN.add_comm _ (s j),TreeN.add_comm a (s j)] at h''
    exact he.trans (raw_exhausted m g K n b hk (TreeN.le_of_add_le_add_left h''))

theorem output_exhausted {t : TreeN} (ht : L (endAt n b) t) : streaming t = ZC :=
    dark_mix b p _ (spent_line m g K n b hk ht (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)))
      (spent_line m g K n b hk ht (TreeN.le_refl _))

theorem charge_fixed {t : TreeN} (ht : L (endAt n b) t) :
    packetPair streaming streaming t = packetPair streaming streaming (endAt n b) := by
    obtain ⟨j,rfl⟩ := TreeN.exists_of_le ht
    clear ht
    induction j with
    | nil => rw [show endAt n b+[] = endAt n b from TreeN.add_zero _]
    | cons h j ih =>
        cases h
        change packetPair streaming streaming (endAt n b+s j) = _
        rw [TreeN.add_succ]
        change packetPair streaming streaming (endAt n b+j)
          + ((streaming (endAt n b+j)).1*(streaming (endAt n b+j)).1
          + (streaming (endAt n b+j)).2*(streaming (endAt n b+j)).2) = _
        rw [output_exhausted m g K n b hk (TreeN.le_add _ _),ih]
        dsimp only
        rw [zero_mul,zero_add,add_zero]

end CNNA.PaperELive
