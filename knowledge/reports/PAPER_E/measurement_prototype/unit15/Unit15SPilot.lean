import Pulse14Sharp
import Action13Windows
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

open CNNA.PaperFNativeBinary
def eighthQ := quarterQ*halfQ
def seven8 : F := ofQ (𝟙 + -eighthQ)
def nine8 : F := ofQ (𝟙 + eighthQ)

theorem pilot_dark : cut o = false ∧ cut u = false ∧ cut two = false ∧ cut three = false := by
  refine ⟨PaperEPilot.origin.2,?_,?_,?_⟩
  all_goals
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,← PaperEAction.test_iff]
    exact Bool.eq_false_iff.mp (by decide +kernel)

theorem cut4 : cut four = true := PaperEAction.gaps.1

theorem scalar_step (p : N) (j : TreeN) :
    B p (pilot p o) (pilot p (s (s j))) + B p (pilot p o) (pilot p j) =
    (omegaRealTwo*r234Cos) * B p (pilot p o) (pilot p (s j)) := by
  rw [← omegaHaarCompletion_pair_add_right,PaperEAction.oscillator,
    omegaHaarCompletion_pair_scale_right]

theorem cosine0 (p : N) : B p (pilot p o) (pilot p o) = 𝟙 := by
  rw [omegaHaarCompletion_pair_self,PaperEAction.normalized]

theorem cosine1 (p : N) : B p (pilot p o) (pilot p u) = r234Cos := by
  change B p (pilot p o) (blade p (pilot p o)) = _
  have hn := PaperEAction.normalized p o
  rw [PaperEAction.on_plane] at hn ⊢
  rw [PaperEAction.step_pair,hn,mul_one]

theorem cQ : r234Cos = ofQ (-threeQuarterQ) := by
  have he := congrArg Prod.fst PaperEAction.primitive
  rw [binary_first] at he
  exact he.symm


theorem square_twice :
    ((𝟙 : QStar)+𝟙)*(-threeQuarterQ)*(-threeQuarterQ) = 𝟙 + eighthQ := by
  have hh : halfQ*halfQ = quarterQ := (eps_add u u).symm
  have ht : threeQuarterQ+threeQuarterQ=𝟙+halfQ := by
    rw [threeQuarterQ,add_add_add_comm,quarter_double,half_double,add_comm]
  rw [mul_neg,mul_neg,neg_mul,neg_neg,right_distrib,one_mul,ht,right_distrib,one_mul,
      mul_comm halfQ,show threeQuarterQ*halfQ = eighthQ + quarterQ from by
          rw [threeQuarterQ,right_distrib,hh]; rfl,add_comm eighthQ,← add_assoc,add_comm threeQuarterQ,
      quarter_complement]

theorem third_step :
    ((𝟙 : QStar)+𝟙)*(-threeQuarterQ)*eighthQ =
       -threeQuarterQ + threeQuarterQ*threeQuarterQ := by
  have hh : (𝟙+𝟙)*eighthQ=quarterQ := by
    rw [right_distrib,one_mul,eighthQ,← left_distrib,half_double,mul_one]
  rw [mul_right_comm,hh,mul_neg,mul_comm quarterQ]
  have hv : threeQuarterQ * (quarterQ + threeQuarterQ) = threeQuarterQ :=
    by rw [quarter_complement,mul_one]
  rw [left_distrib] at hv
  have hw := congrArg (fun x => -x) hv
  rw [← hw,neg_add,add_assoc,neg_add_cancel,add_zero]

theorem cosine2 (p : N) : B p (pilot p o) (pilot p two) = ofQ eighthQ := by
  apply CRing.add_left_cancel (a:=(𝟙 : F))
  have hh := scalar_step p o
  change B p (pilot p o) (pilot p two) + B p (pilot p o) (pilot p o) =
      _ * B p (pilot p o) (pilot p u) at hh
  rw [cosine0,cosine1] at hh
  rw [add_comm,hh,cQ]
  change ((𝟙:F)+𝟙)*_ * _ = _
  rw [← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_mul,← ofQ_add]
  exact congrArg ofQ square_twice

theorem cosine3 (p : N) :
    B p (pilot p u) (pilot p four) = ofQ (threeQuarterQ*threeQuarterQ) := by
  change B p (blade p (pilot p o)) (blade p (pilot p three)) = _
  rw [blade,omegaHaarCompletion_responseStep_pair]
  apply CRing.add_left_cancel (a:=r234Cos)
  rw [add_comm]
  have hh := scalar_step p u
  rw [cosine1,cosine2] at hh
  rw [hh,cQ]
  change ((𝟙:F)+𝟙)*_ * _ = _
  rw [← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_mul,← ofQ_add]
  exact congrArg ofQ third_step

theorem chord (p : N) : E p (diff p (pilot p u) (pilot p four)) = seven8 := by
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm _ (pilot p four) (pilot p u),cosine3,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
    PaperEAction.normalized,PaperEAction.normalized,seven8]
  rw [← ofQ_one,← ofQ_neg,← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_neg,← ofQ_add]
  apply congrArg ofQ
  have ht := square_twice
  rw [mul_neg,mul_neg,neg_mul,neg_neg, mul_assoc,right_distrib,one_mul] at ht
  rw [neg_add,neg_neg, add_comm (-(threeQuarterQ*threeQuarterQ)) (𝟙:QStar),add_add_add_comm (𝟙:QStar),← neg_add,ht,neg_add,
      ← add_assoc,add_assoc (𝟙 : QStar) 𝟙,add_neg_cancel,add_zero]

theorem deficit : seven8 + nine8 = (𝟙:F) + 𝟙 := by
  rw [seven8,nine8,← ofQ_add,add_add_add_comm,neg_add_cancel,add_zero,ofQ_add,ofQ_one]

theorem excess : 𝟘 < nine8 := by
  rw [nine8,← ofQ_zero]
  exact ofQ_lt_ofQ (PaperEExact.sum_pos TOField.zero_lt_one (TOField.mul_pos quarter_pos ff_ew_half_facts.2.1))

end CNNA.PaperEUnit.Source
