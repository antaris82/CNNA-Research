import Live14Device
import Unit15SBound
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink CNNA.PaperEPilot CNNA.PaperELive
open CNNA.PaperEAction (fourTicks)
namespace CNNA.PaperEUnit.Source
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
local notation "diff" => omegaHaarCompletion_difference
local notation "two" => s u
local notation "three" => s (s u)
local notation "four" => fourTicks
local notation "ZC" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 670000
set_option maxRecDepth 8192

open CNNA.PaperEClock (Setup)
open CNNA.PaperFNativeBinary
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN)

def phased (i : TreeN) : Device p :=
  { PaperELive.ready m g K r n b with
    loop := PaperELink.single (PaperELink.idle p) (loaded m g ideal n i) o }

def evolution (i : TreeN) := travel (PaperELive.advance m g K r b) (phased m g K r n b i)

theorem usual : phased m g K r n b o = PaperELive.ready m g K r n b := rfl

theorem at_divider (i j : TreeN) (hj : L j (extra b)) :
    (evolution m g K r n b i j).loop j = loaded m g ideal n i := by
  induction j with
  | nil => rfl
  | cons h j ih =>
    cases h
    change (if L (s j) (extra b) then (evolution m g K r n b i j).loop j
      else PaperELink.idle p) = _
    change L (s j) (extra b) at hj
    rw [ite_eq_left hj]
    exact ih (TreeN.le_trans (TreeN.le_succ _) hj)

def earlyRail (i : TreeN) := (evolution m g K r n b i (divider b)).rails.1 o
def lateRail (i : TreeN) := (evolution m g K r n b i (divider b)).rails.2 o

theorem early_at (i : TreeN) :
    earlyRail m g K r n b i = writePair p (pairOut m g K (loaded m g ideal n i)) TreeN.two := by
  change writePair p (pairOut m g K ((evolution m g K r n b i (extra b)).loop (extra b))) _ = _
  rw [at_divider m g K r n b i _ (TreeN.le_refl _)]

theorem late_at (i : TreeN) :
    lateRail m g K r n b i = writePair p (pairOut m g K (loaded m g ideal n i)) (s TreeN.two) := by
  change writePair p (pairOut m g K ((evolution m g K r n b i (extra b)).loop (extra b))) _ = _
  rw [at_divider m g K r n b i _ (TreeN.le_refl _)]

theorem calibrated : ffRecordSelfAmplitude apparatus u = ofQ (-threeQuarterQ) := by
  rw [site_c]
  exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) (by decide +kernel))

theorem late_weight (p : N) : D (writePair p ideal (s TreeN.two)) = nine8 := by
  let h (i : Bool) := (all_writes p apparatus u rfl (TreeN.zero_le u) 𝟙 (-(-𝟙)) i).2.2.2.1
  rw [writePair,row,ideal]
  dsimp only
  rw [h true,h false,calibrated]
  change (-((-ofQ (-threeQuarterQ))*(-(-𝟙))))*(-((-ofQ (-threeQuarterQ))*(-(-𝟙)))) +
    ((-ofQ (-threeQuarterQ))*𝟙)*((-ofQ (-threeQuarterQ))*𝟙) = _
  rw [neg_neg (𝟙:F),mul_one,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg,
      nine8,← ofQ_mul,← ofQ_add]
  have hw := square_twice
  rw [mul_assoc,right_distrib,one_mul] at hw
  exact congrArg ofQ hw

theorem quarter_gap : seven8 + ofQ quarterQ = nine8 := by
  have hh : eighthQ + eighthQ = quarterQ := by
    rw [eighthQ,← left_distrib,half_double,mul_one]
  rw [seven8,nine8,← ofQ_add,← hh,add_assoc,← add_assoc (-eighthQ),neg_add_cancel,zero_add]

end CNNA.PaperEUnit.Source
