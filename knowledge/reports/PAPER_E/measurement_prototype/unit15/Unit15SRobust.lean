import Unit15SDevice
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
def eighth := ofQ eighthQ

theorem eighth_pos : 𝟘 < eighth := by
  rw [eighth,← ofQ_zero]
  exact ofQ_lt_ofQ (TOField.mul_pos quarter_pos ff_ew_half_facts.2.1)

theorem seven8_pos : 𝟘 < seven8 := by
  have he : eighthQ + eighthQ = quarterQ := by
    rw [eighthQ,← left_distrib,half_double,mul_one]
  have hb : (𝟘 : QStar) < threeQuarterQ :=
    PaperEExact.sum_pos quarter_pos ff_ew_half_facts.2.1
  have ha := TOField.lt_add_of_pos_right (x:=eighthQ) (TOField.mul_pos quarter_pos ff_ew_half_facts.2.1)
  change eighthQ < eighthQ + eighthQ at ha
  rw [he] at ha
  have hh := TOField.lt_add_of_pos_right (x:=quarterQ) hb
  rw [quarter_complement] at hh
  have ht := TOField.add_lt_add_right (-eighthQ) (TOField.lt_trans ha hh)
  rw [add_neg_cancel] at ht
  rw [seven8,← ofQ_zero]
  exact ofQ_lt_ofQ ht

theorem moduli (a b : C) (t : F) :
    t*(𝟙 + -t)*D b + D (a.1 + -(t*b.1),a.2 + -(t*b.2)) =
       t*sq dot a b + (𝟙 + -t)*D a := by
  let x := PE.var o
  let y := PE.var u
  let z := PE.var two
  let w := PE.var three
  let l := PE.var four
  let h := PE.one + -l
  let j := x + -(l*z)
  let k := y + -(l*w)
  let f := x*x+y*y
  let g := z*z+w*w
  let d := f + -(x*z+y*w) + -(z*x+w*y + -g)
  exact polyCheck_sound (lookup [a.1,a.2,b.1,b.2,t]) (show polyCheck
    (l*h*g+(j*j+k*k)) (l*d+h*f) = true from by decide +kernel)

theorem energy_test (a b : C) (h : sq dot a b ≤ seven8) :
    eighth*D b ≤ eighth + D a := by
  let w : C := (a.1 + -(eighth*b.1),a.2 + -(eighth*b.2))
  have hz : 𝟘 ≤ D w := by
    have hh := TreeR.add_le_add (c109_mul_self_nonneg w.1) (c109_mul_self_nonneg w.2)
    rwa [zero_add] at hh
  have hs : 𝟙 + -eighth = seven8 := by rw [seven8,ofQ_add,ofQ_neg,ofQ_one];rfl
  have ht := moduli a b eighth
  rw [hs] at ht
  have h₁ := TreeR.add_le_add_left (eighth*seven8*D b) hz
  rw [add_zero,show D w = D (a.1 + -(eighth*b.1),a.2 + -(eighth*b.2)) from rfl,ht] at h₁
  have h₂ := TreeR.add_le_add_right (seven8*D a)
    (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt eighth_pos) h)
  have he := TreeR.le_trans h₁ h₂
  rw [mul_comm eighth seven8,mul_assoc,← left_distrib] at he
  exact TreeR.le_of_not_lt fun hh => TreeR.not_lt_of_le he
    (TreeR.mul_lt_mul_of_pos_left seven8_pos hh)

theorem dark_zero {a : C} (h : D a = 𝟘) : a = ZC := by
  have hv (x y : F) (hx : x*x+y*y = 𝟘) : x = 𝟘 := by
    have he := TreeR.add_le_add_left (x*x) (c109_mul_self_nonneg y)
    rw [add_zero,hx] at he
    have hh := r67C_le_of_sq_le x 𝟘 (TreeR.le_refl _) (by rwa [zero_mul])
    have hd := TreeR.neg_le_neg (r67C_le_of_sq_le (-x) 𝟘 (TreeR.le_refl _)
        (by rwa [neg_mul,mul_neg,neg_neg,zero_mul]))
    rw [neg_zero,neg_neg] at hd
    exact TreeR.le_antisymm hh hd
  exact Prod.ext (hv a.1 a.2 h) (hv a.2 a.1 ((add_comm _ _).trans h))

variable {p : N} {ρ α : Type} (r : Extension p ρ α C dot)

theorem robust (x v : H p) (j : ρ) :
    eighth * D (result r x v (pilot p four) j) ≤ eighth + D (result r x v (pilot p u) j) := by
  have hc := contraction r x v j j
  rw [sq_zero,add_zero] at hc
  exact energy_test _ _ hc

end CNNA.PaperEUnit.Source
