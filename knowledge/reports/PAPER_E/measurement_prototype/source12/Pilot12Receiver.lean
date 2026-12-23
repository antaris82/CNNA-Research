import Pilot12Emitter
import Pilot12Limit
import Pilot12Order
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperEPilot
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

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperETrain (program)
open CNNA.PaperEClock (runAt Setup)

def tally (x : Monitor p (H p)) : (k a : TreeN) → clean g x k a → TreeN
  | [],_,_ => o
  | _::k,a,h =>
    let i := tally x k (s a) h.2
    if (readFlag (flagAt g x a) h.1).1 then s i else i

def packets (p : N) (c : Site) (x : H p) : TreeN → TreeN → List C
  | [],_ => []
  | _::k,a => packets p c x k (s a) ++ rows p (tape p c x a)

variable (q : C) (n : TreeN)

theorem lamp_history (hk : ofQ (gain n) ≤ K) {t a : TreeN} (ht : L (s t + a) n) :
    flagAt g (system m g K q n (s t+a)).1 a = if cut t then 𝟙 else 𝟘 := by
  rw [flagAt,independent m g K q ht,bright_or_dark g K n hk ht]
  cases cut t
  · exact lamp_ready p g
  exact lamp_record p g _

theorem count (hk : ofQ (gain n) ≤ K) {t a : TreeN} (ht : L (t+a) n) :
    ∃ h : clean g (system m g K q n (t+a)).1 t a,
      tally g (system m g K q n (t+a)).1 t a h = prior cut t := by
  induction t generalizing a with
  | nil => exact ⟨True.intro,rfl⟩
  | cons j t ih =>
    cases j
    change L (s t+a) n at ht
    let x := (system m g K q n (s t+a)).1
    have old : ∃ h : clean g x t (s a), tally g x t (s a) h = prior cut t := by
      unfold x
      rw [TreeN.succ_add,← TreeN.add_succ] at ht ⊢
      exact ih ht
    obtain ⟨h,hh⟩ := old
    have e := lamp_history m g K q n hk ht
    have hb : IsFlag (flagAt g x a) := by
      unfold x
      rw [e]
      cases cut t
      · exact Or.inl rfl
      exact Or.inr rfl
    refine ⟨⟨hb,h⟩,?_⟩
    change (if (readFlag (flagAt g x a) hb).1 then s (tally g x t (s a) h)
      else tally g x t (s a) h) = prior cut (s t)
    rw [forced _ (readFlag (flagAt g x a) hb).2 (cut t) e,hh,prior_succ]

theorem contents {k a : TreeN} (ht : L (k+a) n) :
    packets p c (run m q n (k+a)) k a = program p q k := by
  induction k generalizing a with
  | nil => rfl
  | cons j k ih =>
    cases j
    change L (s k+a) n at ht
    have h := TreeN.lt_of_succ_le (TreeN.le_trans (TreeN.le_add (s k) a) ht)
    change packets p c (run m q n (s k+a)) k (s a) ++ rows p (tape p c (run m q n (s k+a)) a) = _
    rw [delayed_row,emitted m q h]
    rw [TreeN.succ_add,← TreeN.add_succ] at ht ⊢
    rw [ih ht]
    rfl

theorem recover_rows (hk : ofQ (gain n) ≤ K) :
    let v := system m g K q n n
    ∃ h : clean g v.1 n o,
      tally g v.1 n o h = prior cut n ∧
      packets p c v.2 (tally g v.1 n o h) o = program p q (prior cut n) := by
  have hh : L (n+o) n := by rw [TreeN.add_zero]; exact TreeN.le_refl _
  have aux := count m g K q n hk hh
  rw [TreeN.add_zero] at aux
  obtain ⟨h,he⟩ := aux
  refine ⟨h,he,?_⟩
  rw [he,indexed m g K q n hk (TreeN.le_refl _)]
  have hw := contents m q n (k:=prior cut n) (a:=o) (by rw [TreeN.add_zero]; exact budget _)
  rwa [TreeN.add_zero] at hw

theorem build (l : TreeN) :
    ∃ t, L t (s (CNNA.PaperEPrototype.five*l)) ∧ ∀ K, ofQ (gain t) ≤ K →
      let v := system m g K ideal t t
      ∃ h : clean g v.1 t o, tally g v.1 t o h = l ∧
      ∀ (r : Setup p) d, bench r d (packets p c v.2 (tally g v.1 t o h) o) = runAt r l d := by
  obtain ⟨t,ht,he⟩ := bounded l
  refine ⟨t,ht,fun k hk => ?_⟩
  obtain ⟨h,hc,ha⟩ := recover_rows m g k ideal t hk
  refine ⟨h,hc.trans he,fun r d => ?_⟩
  rw [ha,he,identity_run]

end CNNA.PaperEPilot
