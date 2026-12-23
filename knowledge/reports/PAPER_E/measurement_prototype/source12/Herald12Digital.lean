import Herald12Dates

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.PaperEClock
namespace CNNA.PaperEHerald

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "P" => CNNA.PaperEActivation.price
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "zN" => TreeZ.ofN
local notation "w" => CNNA.PaperESpace.stream
local notation "G" => ffDRPRecordGain apparatus u
local notation "D" => ffDRPRecordCoordinates

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

def unitQ := qGain+qGain
def lowerQ := earlyQ*unitQ
def upperQ := lateQ*unitQ

theorem unit_agrees : ofQ unitQ = P := by
  rw [unitQ,ofQ_add,← site_gain.1]
  rfl

theorem lower_agrees : ofQ lowerQ = early := by
  rw [lowerQ,ofQ_mul,unit_agrees]
  rfl

theorem upper_agrees : ofQ upperQ = late := by
  rw [upperQ,ofQ_mul,unit_agrees]
  rfl

def precision := s (TreeN.maxN (epsIndex lowerQ) (epsIndex (upperQ + -lowerQ)))

theorem precision_margin : margin (ofQ (eps (K:=QStar) precision)) := by
  have he : 𝟘 < lowerQ := by
    apply TreeR.lt_of_ofQ_lt
    rw [ofQ_zero,lower_agrees]
    exact early_pos
  have hl : 𝟘 < upperQ + -lowerQ := by
    apply TreeR.lt_of_ofQ_lt
    rw [ofQ_zero,ofQ_add,ofQ_neg,lower_agrees,upper_agrees]
    exact (TreeR.pos_iff _).2 early_late
  have h (x : QStar) (hx : 𝟘 < x) {j : TreeN} (hj : L (epsIndex x) j) :
      ofQ (eps (K:=QStar) j) < ofQ x :=
    ofQ_lt_ofQ (TOField.lt_of_le_of_lt (eps_le_eps hj) (eps_epsIndex_lt hx))
  rw [margin,precision,← ofQ_add,eps_succ_add]
  constructor
  · rw [← lower_agrees]
    exact h _ he (TreeN.le_maxN_left _ _)
  · have hh := TreeR.add_lt_add_right early
      (h _ hl (TreeN.le_maxN_right (epsIndex lowerQ) _))
    rwa [ofQ_add,ofQ_neg,upper_agrees,lower_agrees,add_assoc,neg_add_cancel,add_zero,add_comm] at hh

def test (a : QStar) : Bool :=
  @decide (lowerQ < a+a) (TOField.decLT _ _) && @decide (a+a < unitQ) (TOField.decLT _ _)

theorem test_iff (a : QStar) : test a = true ↔ band (ofQ a) := by
  have h (x y : QStar) : @decide (x < y) (TOField.decLT _ _) = true ↔ ofQ x < ofQ y := by
    letI := TOField.decLT x y
    exact decide_eq_true_iff.trans ⟨ofQ_lt_ofQ,TreeR.lt_of_ofQ_lt⟩
  rw [test,Bool.and_eq_true,h,h,lower_agrees,unit_agrees,ofQ_add]
  rfl

def digit (x : CSeq QStar) := test (approxAt x precision)

theorem digit_iff (t : TreeN) {x : CSeq QStar} (hx : mkR x = level r (runAt r n d t)) :
    digit x = true ↔ ∃ k, L (s k) n ∧ t = lead d k := by

  have hc := TreeR.mkR_close_seq x (TreeN.le_refl (x.mod precision))
  rw [hx] at hc
  rw [digit,test_iff,approxAt]
  rcases TreeN.le_or_lt t (variableBudget r.a r.b n d) with ht|ht
  · exact robust r n d ht precision_margin hc
  obtain ⟨j,hj⟩ := TreeN.exists_of_le (TreeN.le_of_lt ht)
  rw [hj,frozen] at hc
  rw [robust r n d (TreeN.le_refl _) precision_margin hc]
  constructor
  · rintro ⟨k,hk,h⟩
    have hu := TreeN.lt_of_succ_le (available r n d hk)
    rw [h] at hu
    exact False.elim (TreeN.lt_irrefl _ hu)
  · rintro ⟨k,hk,rfl⟩
    exact False.elim (TreeN.not_lt_of_le (TreeN.le_trans (TreeN.le_succ _) (available r n d hk)) ht)

theorem sampled (x : TreeN → CSeq QStar) (hx : ∀ t, mkR (x t) = level r (runAt r n d t)) :
    aligned n d (fun t => digit (x t) = true) :=
  fun t => digit_iff r n d t (hx t)

end CNNA.PaperEHerald
