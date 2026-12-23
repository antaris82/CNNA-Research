import Clock11Pair

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.NullScreen CNNA.PaperEScreen

namespace CNNA.PaperEClock
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "num" => (TreeR.natR : TreeN → F)
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "V" => R175Coordinates
local notation "W" => CNNA.PaperEScreen.total q

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

local notation "two" => TreeN.two
local notation "ph" => CNNA.PaperEPadding.path
local notation "sig" => CNNA.PaperEPadding.signal

def inlet (i : Bool) := sig p r.c r.T r.z r.a r.b (elapsed d (tick n))
    (paddedStream d (CNNA.PaperESpace.stream p q n)) i

theorem rising (i : Bool) {t v : TreeN} (ht : L t v) :
    inlet r n d i t ≤ inlet r n d i v := by
    induction v with
    | nil =>
        rw [TreeN.le_antisymm ht (TreeN.zero_le _)]
        exact TreeR.le_refl _
    | cons h v ih =>
        cases h
        rcases TreeN.eq_or_lt_of_le ht with he|hl
        · rw [he]; exact TreeR.le_refl _
        · refine TreeR.le_trans (ih (TreeN.le_of_lt_succ hl)) ?_
          change inlet r n d i v ≤ inlet r n d i (s v)
          rw [inlet,input_step r.hh]
          have hn (a b : F) : b ≤ dose a + b := by
            have hh := TreeR.add_le_add_right b
              (r84C_mul_nonneg (c109_mul_self_nonneg a)
                (TreeR.le_of_lt (CNNA.Elastic.sum_pos TreeR.zero_lt_one TreeR.zero_lt_one)))
            rw [zero_add] at hh
            exact hh
          exact hn _ _

def pilot (i : Bool) := ph r.a r.b i + s (elapsed d two)

theorem pilot_bank (hn : L u n) (i : Bool) :
    inlet r n d i (ph r.a r.b i + elapsed d two) = 𝟘 ∧
    𝟘 < inlet r n d i (pilot r d i) := by
    have hc : Captures p r.c q n (routed p r.c r.T r.z r.a r.b) r.z i (ph r.a r.b i) := by
        apply capture r.hh
        cases i
        · exact simultaneous q n r.hh r.z false r.a
        · exact simultaneous q n r.hh r.z true r.b
    have h₄ := CNNA.DotActiveDetector.tick_mono hn
    have h₃ : L (s two) (tick n) := TreeN.le_trans (TreeN.le_succ _) h₄
    have h₂ := TreeN.le_trans (TreeN.le_succ two) h₃
    constructor
    · rw [inlet,fixed_bank r.hh r.z r.a r.b i d (CNNA.PaperEPadding.dark p n) h₂]
      change bank p r.c i (travel _ (launchAt p r.c q n r.z) _) o _ = _
      rw [current_bank hc,TreeN.add_comm (ph _ _ _),CNNA.PaperETrain.delay]
      refine (substeps p q (k:=o) hn i).2.1.trans ?_
      change stock p q n (tick o) i = 𝟘
      rw [settled p q (TreeN.zero_le n)]
      exact mul_zero _
    · have h₀ := at_contact hc (k := o) hn true
      have hh := inserted r.hh r.z r.a r.b (tick n) i d (CNNA.PaperEPadding.dark p n)
        (ph r.a r.b i + two)
        (show L (s (ph r.a r.b i + two)) _ from by
          rw [← TreeN.add_succ]; exact TreeN.add_le_add_left _ h₃)
        o (TreeN.zero_le _)
      rw [TreeN.add_zero,clock_add,← TreeN.add_succ,← TreeN.add_succ] at hh
      rw [inlet,pilot]
      rw [hh, TreeN.add_comm (ph _ _ _)]
      change 𝟘 < received p r.c (routed p r.c r.T r.z r.a r.b) n r.z i (checkpoint (ph r.a r.b i) o true)
      rw [h₀]
      apply TreeR.mul_pos price_pos
      have hh' := TreeR.add_le_add_right (eval (book i true o).2)
          (CNNA.PaperEActivation.nonneg (book i true o).1)
      rw [zero_add] at hh'
      exact TreeR.lt_of_lt_of_le (contact_interior apparatus.out i true o).1 hh'

def FirstBank (i : Bool) (t : TreeN) :=
    (∀ v, TreeN.PathLT v t → inputAt r (runAt r n d v) i = 𝟘) ∧
    𝟘 < inputAt r (runAt r n d t) i

theorem first_iff (hn : L u n) (i : Bool) (t : TreeN) :
    FirstBank r n d i t ↔ t = pilot r d i := by
    have hv : L (pilot r d i) (variableBudget r.a r.b n d) := by
        refine TreeN.le_trans ?_ (saved r n d hn i)
        apply TreeN.add_le_add_left
        exact TreeN.le_trans (TreeN.le_add (s (elapsed d two)) (d two))
            (clock_mono d (TreeN.le_succ (s two)))
    obtain ⟨hl,hu⟩ := pilot_bank r n d hn i
    have h : FirstBank r n d i (pilot r d i) := by
        constructor
        · intro v hlt
          rw [(read_clock r n d (TreeN.le_trans (TreeN.le_of_lt hlt) hv) i).2]
          rw [pilot,TreeN.add_succ] at hlt
          exact TreeR.le_antisymm
            (TreeR.le_trans (rising r n d i (TreeN.le_of_lt_succ hlt)) (by rw [hl]; exact TreeR.le_refl _))
            (rising r n d i (TreeN.zero_le _))
        · rw [(read_clock r n d hv i).2]
          exact hu
    refine ⟨fun ht => ?_,fun he => he.symm ▸ h⟩
    rcases TreeN.lt_or_eq_or_gt t (pilot r d i) with he|he|he
    · have ha := ht.2
      rw [h.1 t he] at ha
      exact False.elim (TreeR.lt_irrefl _ ha)
    · exact he
    · have ha := h.2
      rw [ht.1 _ he] at ha
      exact False.elim (TreeR.lt_irrefl _ ha)

theorem pilot_saved (hn : L u n) (i : Bool) :
    L (pilot r d i) (variableBudget r.a r.b n d) := by
    refine TreeN.le_trans ?_ (saved r n d hn i)
    apply TreeN.add_le_add_left
    exact TreeN.le_trans (TreeN.le_add (s (elapsed d two)) (d two))
        (clock_mono d (TreeN.le_succ (s two)))

def fromPilot (Λ : Lorentz) (z : V) (x : F) (i : Bool) (t : TreeN) (v : Bench p) :=
    metric (delta z (samplePoint Λ z x i v)) (Λ.run unitTime) +
    -metric (delta z (samplePoint Λ z x i (runAt r n d t))) (Λ.run unitTime)

theorem pilot_offset (hn : L u n) (Λ : Lorentz) (z : V) (x : F) (i : Bool) {t : TreeN}
    (ht : FirstBank r n d i t) (v : Bench p) :
    fromPilot r n d Λ z x i t v =
    correctedTime r Λ z x i v + -num (s (elapsed d two)) := by
    have hh : metric (delta z (samplePoint Λ z x i (runAt r n d t))) (Λ.run unitTime) =
        num (pilot r d i) := by
        rw [samplePoint,CNNA.PaperESpace.frame,remove_origin,observer,
            (first_iff r n d hn i t).mp ht,(read_clock r n d (pilot_saved r n d hn i) i).1]
        rfl
    rw [fromPilot,correctedTime,hh,pilot,natR_add,neg_add,add_assoc]

theorem pilot_delay (hn : L u n) (Λ : Lorentz) (z : V) (x y : F) {ta tb : TreeN}
    (ha : FirstBank r n d false ta) (hb : FirstBank r n d true tb) (k l : TreeN) :
    fromPilot r n d Λ z x false ta (snapshot r n d false (k+l)) +
    -fromPilot r n d Λ z y true tb (snapshot r n d true k) =
        delayFrom r n d Λ z x y k l := by
    rw [pilot_offset r n d hn Λ z x false ha,pilot_offset r n d hn Λ z y true hb,
        neg_add,add_add_add_comm,add_neg_cancel,add_zero]
    rfl

end CNNA.PaperEClock
