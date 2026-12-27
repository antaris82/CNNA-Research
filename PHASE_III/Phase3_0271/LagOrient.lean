import Phase3_0271.LagCosine
import Phase3_0271.LagCarry
import Phase3_0271.CosAngle

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

set_option maxHeartbeats 600000

theorem cosine : Cosine A := by
  refine ⟨CNNA.PaperEAngle.range,opposite,antitone,?_⟩
  intro x h
  exact ⟨T x,eval_T x,by rw [positive x h,half_split]⟩

def oriented (i : TreeN) : Quad :=
  if @decide (𝟘 < ordinate i) (TOField.decLT _ _) then qneg (qconst (abscissa i))
  else qconst (abscissa i)

def D (i : TreeN) : F := A (oriented i)

theorem orientation (i : TreeN) : (@decide (𝟘 < ordinate i) (TOField.decLT _ _)) = true ↔
    𝟘 < ordinate i := by
  letI := TOField.decLT (𝟘:QStar) (ordinate i)
  exact decide_eq_true_iff

theorem orient_pos {i : TreeN} (h : 𝟘 < ordinate i) :
    oriented i = qneg (qconst (abscissa i)) := by rw [oriented,ite_eq_left ((orientation i).mpr h)]

theorem orient_neg {i : TreeN} (h : ¬ 𝟘 < ordinate i) :
    oriented i = qconst (abscissa i) := by
  rw [oriented,ite_eq_right (fun r => h ((orientation i).mp r))]

theorem square_cos (i : TreeN) :
    eval (oriented i)*eval (oriented i) = (z i).1*(z i).1 := by
  unfold oriented
  split
  · rw [eval_neg,neg_mul_neg,eval_const]; rfl
  · rw [eval_const]; rfl

theorem positive_sine (t : TreeN) : 𝟘 < (z (s t)).2*(z (s t)).2 := by
  let b := (phaseOrbit (s t)).2
  have hn : b ≠ 𝟘 := second_ne apparatus.out t
  have h : 𝟘 < b*b := by
    rcases TOField.le_total 𝟘 b with ha|ha
    · have hp := TOField.lt_of_le_of_ne ha (fun e => hn e.symm)
      exact TOField.mul_pos hp hp
    · have hp := TOField.add_lt_add_right (-b) (TOField.lt_of_le_of_ne ha hn)
      rw [add_neg_cancel,zero_add] at hp
      have hh := TOField.mul_pos hp hp
      rwa [neg_mul_neg] at hh
  have hq := TreeR.ofQ_lt_ofQ h
  rw [ofQ_zero,ofQ_mul] at hq
  change 𝟘 < ofQ b*r162SqrtSevenReal*(ofQ b*r162SqrtSevenReal)
  rw [mul_mul_mul_comm]
  exact TreeR.mul_pos hq (TreeR.mul_pos r162SqrtSevenReal_pos r162SqrtSevenReal_pos)

theorem cos_interior (n : TreeN) : eval (oriented (s n))*eval (oriented (s n)) < 𝟙 := by
  rw [square_cos]
  have h : (z (s n)).1*(z (s n)).1+(z (s n)).2*(z (s n)).2=𝟙 := phase_unit apparatus.out _
  rw [← h]
  exact above (positive_sine n)

theorem inside {x : F} (h : x*x < 𝟙) : x < 𝟙 := by
  have a := c109_mul_self_nonneg (x + -𝟙)
  rw [right_distrib,left_distrib,left_distrib,neg_mul,mul_neg,neg_mul,
    one_mul,one_mul,mul_one,neg_neg,add_comm (-x) 𝟙,add_add_add_comm,← neg_add] at a
  have b := TreeR.add_le_add_right (x+x) a
  rw [zero_add,restore] at b
  have q := TreeR.lt_of_le_of_lt b (TreeR.add_lt_add_right 𝟙 h)
  rcases TreeR.lt_cotrans (x+𝟙) q with t|t
  · exact rem_lt (z:=x) (by rwa [add_comm 𝟙 x])
  · exact rem_lt t

theorem d_pos (n : TreeN) : 𝟘 < D (s n) :=
  cosine.pos _ (inside (cos_interior n))

theorem d_lt (n : TreeN) : D (s n) < 𝟙 := by
  have a := cos_interior n
  have b := inside (x:= -eval (oriented (s n))) (by rw [neg_mul_neg]; exact a)
  have f := TreeR.add_lt_add_right (eval (oriented (s n)) + -𝟙) b
  rw [← add_assoc,neg_add_cancel,zero_add,add_left_comm,add_neg_cancel,add_zero] at f
  exact cosine.lt _ f

end CNNA.PaperELag
