import Pulse14Cost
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

theorem behind (c : Site) (x : H p) (a : TreeN) :
    tape p c (withdraw c x) (s a) = tape p c x (s a) := by
  have ha : s (s a) ≠ s o := fun e => TreeN.succ_ne_zero _ (TreeN.succ_injective e)
  exact Prod.ext (isolated c x _ (cl104_gVVne p c.g.first _ _ ha) (SixArm.xy p c _ _))
      (isolated c x _ (SixArm.yx p c _ _) (cl104_gVVne p c.g.second _ _ ha))

theorem blank_mix (x : H p) (d : F) (h : ∀ a, tape p c x a = (𝟘,𝟘)) (a : TreeN) :
    tape p c (switch m x d) (s a) = (𝟘,𝟘) := by
  have e := (kept m x a).trans (h a)
  have he (v : H p) (ha : tape p c v (s a) = (𝟘,𝟘)) :
      B p (ffLateralOut p c.g.first (s (s a))) v = 𝟘 ∧
      B p (ffLateralOut p c.g.second (s (s a))) v = 𝟘 :=
    ⟨congrArg Prod.fst ha,congrArg Prod.snd ha⟩
  have hs := he _ e
  have hh := he _ (h (s a))
  simp only [switch,tape,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    hs.1,hs.2,hh.1,hh.2,mul_zero,zero_add]

theorem blank_after (v : Coupled p) (h : ∀ a, tape p c v.2 a = (𝟘,𝟘)) (a : TreeN) :
    tape p c (debit m g K v).2 a = (𝟘,𝟘) := by
  cases a with
  | nil => exact withdrawn _ _
  | cons h' a =>
    cases h'
    change tape p c (withdraw c (tick m g K v).2) (s a) = _
    rw [behind,tick]
    split
    · exact h _
    exact blank_mix m _ _ h _

theorem no_copy (t j a : TreeN) :
    tape p c (supplyLine m g K q n b t j).2 a = (𝟘,𝟘) := by
  have hb (i : TreeN) : tape p c (PaperELink.idle p).2 i = (𝟘,𝟘) :=
    Prod.ext (omegaHaarCompletion_pair_zero_right _ _) (omegaHaarCompletion_pair_zero_right _ _)
  induction t generalizing j a with
  | nil =>
    change tape p c (PaperELink.single (PaperELink.idle p) (system m g K q n o) o j).2 a = _
    rw [PaperELink.single]
    split
    · exact tape_initial m q n _
    exact hb _
  | cons h t ih =>
    cases h
    change tape p c (shiftOnce (debit m g K) (PaperELink.idle p) (extra b)
       (supplyLine m g K q n b t) j).2 a = _
    cases j with
    | nil => exact blank_after m g K _ (ih _) _
    | cons h j =>
      cases h
      rw [shiftOnce]
      split
      · exact ih _ _
      exact hb _

theorem same_monitor (t j : TreeN) :
    (supplyLine m g K q n b t j).1 = (circuit m g K q n b t j).1 := by
  induction t generalizing j with
  | nil => rfl
  | cons h t ih =>
    cases h
    change (shiftOnce (debit m g K) (PaperELink.idle p) (extra b)
       (supplyLine m g K q n b t) j).1 =
      (shiftOnce (tick m g K) (PaperELink.idle p) (extra b) (circuit m g K q n b t) j).1
    cases j with
    | nil =>
      change (tick m g K (supplyLine m g K q n b t (extra b))).1 =
        (tick m g K (circuit m g K q n b t (extra b))).1
      rw [tick,tick,ih]
      split
      · exact ih _
      rfl
    | cons h j =>
      cases h
      rw [shiftOnce,shiftOnce]
      split
      · exact ih _
      rfl

theorem live_monitor (i : TreeN) :
    (supplyLine m g K q n b (divider b*i) o).1 = (system m g K q n i).1 := by
  rw [same_monitor,PaperELink.gate]

end CNNA.PaperELive
