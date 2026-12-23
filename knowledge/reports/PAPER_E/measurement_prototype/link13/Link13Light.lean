import Link13Archive
import Link13Circuit
import Action13Packets
import Time13Echo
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

open CNNA.PaperEClock (one_factor units unitTime)
open CNNA.NullScreen (Lorentz metric)
open CNNA.PaperESpace (interval delta)
open CNNA.PaperEAction (sweptBetween)
local notation "ha" => CNNA.PaperEAction.h
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "len" => CNNA.PaperERadar.distance

theorem same_span (a : TreeN → TreeN) (b k l : TreeN) :
    span (plan a b) k l = distance (plan a b) k l := by
  have e := CNNA.PaperEHerald.source_delay (plan a b) k l
  rw [leading,leading,span_eq,← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add] at e
  exact TreeN.add_left_cancel e

theorem ratio (f : TreeN → F) (hf : ∀ i j, f (i+j) = f i+f j)
    (t d j : TreeN) : (f (d*j) * ha) * num t = f t * (num d * (num j * ha)) := by
  rw [one_factor f hf (d*j),one_factor f hf t,units,units,natR_mul,
    mul_assoc (f u) (num d * num j) ha,mul_assoc (num d) (num j) ha,
    mul_assoc (f u),mul_comm _ (num t),mul_assoc]

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K q n n)
variable (h : CNNA.PaperETrigger.Live.clean g (Prod.fst (system m g K q n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "counted" => CNNA.PaperEPilot.tally g endMonitor n o h
include hk h

theorem light_test (r : Setup p) (b : TreeN) {tags : TreeN → Prop}
    (ht : aligned counted (plan atRank b) tags) {k l t v : TreeN}
    (hi : ordinal tags k t) (hj : ordinal tags (k+l) v)
    (Λ : Lorentz) (z : R175Coordinates) (x : F) (i : Bool)
    (f : TreeN → F) (hf : ∀ a b, f (a+b) = f a+f b)
    {w : TreeN} (hw : CNNA.PaperERadar.Echo r i w) :
    let j := separation atRank k l
    let a := sweptBetween m g K q n (s (atRank k)) j
    let Z := CNNA.PaperEHerald.point r counted (plan atRank b) Λ z x i
    let y := f u * (metric (delta z (Z v)) (Λ.run unitTime) + -metric (delta z (Z t)) (Λ.run unitTime))
    w = len r i + len r i ∧
    y = f (divider b*j) ∧
    (y * ha) * num w = f w * (num (divider b) * a) ∧
    (ha*ha)*interval (Z t) (Z v) = (num (divider b)*a)*(num (divider b)*a) := by
  have hl := ((CNNA.PaperEHerald.indexed _ _ ht _ _).mp hj).1
  obtain ⟨eq,ed⟩ := exact_pace m g K q n hk h b k l hl
  have hh := CNNA.PaperEHerald.time_from_tags r _ _ ht hi hj Λ z x i f hf
  dsimp only at hh ⊢
  have hb := ((date_iff m g K q n hk h (k+l) _).mpr ⟨hl,rfl⟩).1
  have hb' := TreeN.succ_le_of_lt (((event_iff m g K q n hk _).mp hb).1)
  have hc : L (s (atRank k) + separation atRank k l) n := by
    rw [TreeN.succ_add,← eq]
    exact hb'
  rw [hh.2,hh.1,ed,CNNA.PaperEAction.accumulated m g K q n _ _ hc]
  refine ⟨(CNNA.PaperERadar.echo_iff r i w).mp hw,rfl,ratio f hf _ _ _,?_⟩
  rw [natR_mul,← mul_assoc (num (divider b)),mul_comm ha _]
  rw [mul_mul_mul_comm,mul_comm ha]

theorem null_times (r : Setup p) (b k l : TreeN) (hl : L (s (k+l)) counted)
    (β : ResponseCone.Boost) (τ : F) (i : Bool) :
    let d := plan atRank b
    let t := fun j => ResponseCone.boost β
      (MemoryDuration.stamp τ (CNNA.PaperEClock.ticks (CNNA.PaperEClock.snapshot r counted d i j) i))
    let S := MemoryDuration.elapsed τ (divider b * separation atRank k l)
    ResponseCone.interval (t k) (t (k+l)) = S*S := by
  have hv := CNNA.PaperEClock.rest_duration r counted (plan atRank b) β τ i
    (k:=k) (l:=l) (TreeN.le_trans (TreeN.le_succ _) hl)
  rw [same_span,(exact_pace m g K q n hk h b k l hl).2] at hv
  exact hv

end CNNA.PaperELink
