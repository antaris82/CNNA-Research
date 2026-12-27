import Phase3_0271.LagPhase
import Phase3_0271.LagSectors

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

def phaseAt (j n : TreeN) := D (j+(n+n))

theorem phase_shift (j i k : TreeN) :
    phaseAt j i + stride k = phaseAt j (s k+i) ∨
    phaseAt j i + stride k = phaseAt j (s k+i)+𝟙 := by
  have a : (s k+i)+(s k+i) = (i+i)+(s k+s k) := by
    rw [TreeN.add_comm (s k) i,TreeN.add_assoc,TreeN.add_left_comm (s k) i,← TreeN.add_assoc]
  unfold phaseAt stride
  rw [a,← TreeN.add_assoc j (i+i),d_add]
  cases carry (j+(i+i)) (s k+s k) with
  | false => rw [bit_zero,add_zero]; exact Or.inl rfl
  | true => rw [bit_one]; exact Or.inr rfl

theorem cut_arc (j : TreeN) :
    Arc stride (phaseAt j) (fun n => bit (cut (j+(n+n)))) (D u) := by
  refine ⟨d_pos o,d_lt o,fun _ => d_range _,phase_shift j,?_⟩
  intro i
  unfold phaseAt
  rw [cut_carry,d_add]
  cases carry (j+(i+i)) u with
  | false =>
    rw [bit_zero,add_zero]
    exact Or.inl ⟨rfl,(d_range _).2⟩
  | true =>
    rw [bit_one]
    have w := TreeR.add_le_add_right 𝟙 (d_range (j+(i+i)+u)).1
    rw [zero_add] at w
    exact Or.inr ⟨rfl,w⟩

def wide := H*(𝟙 + D u + beta)
def narrow := H*(𝟙 + D u + -beta)

theorem widths : 𝟘 < narrow ∧ narrow < wide ∧ wide < 𝟙 := by
  have hp := d_pos o
  have hm := TreeR.add_lt_add_right beta hp
  rw [zero_add] at hm
  have h1 := gap_pos (TreeR.lt_trans hm width)
  have f := TreeR.add_lt_add_right (𝟙 + -beta) hp
  rw [zero_add,← add_assoc,add_comm (D (s o))] at f
  have ha := TreeR.add_lt_add_right (-beta) beta_pos
  rw [zero_add,add_neg_cancel] at ha
  have q := TreeR.add_lt_add_right (𝟙+D u) (TreeR.lt_trans ha beta_pos)
  rw [add_comm (-beta),add_comm beta] at q
  have b := TreeR.add_lt_add_right 𝟙 width
  rw [add_comm (D u+beta),← add_assoc] at b
  have t := TreeR.mul_lt_mul_of_pos_left c109_half_pos b
  rw [left_distrib H 𝟙 𝟙,half_split] at t
  exact ⟨TreeR.mul_pos c109_half_pos (TreeR.lt_trans h1 f),
    TreeR.mul_lt_mul_of_pos_left c109_half_pos q,t⟩

theorem wide_arc (j : TreeN) :
    Arc stride (phaseAt j) (fun n => bit (lower (j+(n+n)))) wide :=
  ⟨TreeR.lt_trans widths.1 widths.2.1,widths.2.2,fun _ => d_range _,phase_shift j,
    fun _ => sector_low D g beta (d_pos o) width beta_pos d_add d_range hg htest _⟩

theorem narrow_arc (j : TreeN) :
    Arc stride (phaseAt j) (fun n => bit (upper (j+(n+n)))) narrow :=
  ⟨widths.1,TreeR.lt_trans widths.2.1 widths.2.2,fun _ => d_range _,phase_shift j,
    fun _ => sector_high D g beta (d_pos o) width beta_pos d_add d_range hg htest _⟩

theorem high_mean (j : TreeN) : Mean (fun n => bit (cut (j+(n+n)))) (D u) :=
  (cut_arc j).mean aperiodic

theorem dip_mean (j : TreeN) : Mean (fun n => bit (dip (j+(n+n)))) beta := by
  have t := ((wide_arc j).mean aperiodic).plus ((narrow_arc j).mean aperiodic).negate
  have h : wide + -narrow = beta := by
    rw [wide,narrow,← mul_neg,← left_distrib,add_sub_add_left,neg_neg,left_distrib,half_split]
  rw [h] at t
  exact t.congr (fun _ => (dip_masks _).symm)

end CNNA.PaperELag
