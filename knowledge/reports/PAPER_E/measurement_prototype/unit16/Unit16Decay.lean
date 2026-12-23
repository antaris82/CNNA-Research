import Unit16Balance
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.DotActiveDetector CNNA.PaperFNativeBinary CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEUnit.Exchange
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "O" => ffFoilAdjacentCoord o
local notation "W" => ofQ quarterQ
local notation "Y" => ofQ threeQuarterQ
variable (p : N) (g : FFLateralSite)

theorem three_turns : Y*(Y*Y) ≤ J := by
  have hh := TreeR.add_le_add_right J (TreeR.le_of_lt Binary.q_pos)
  rw [zero_add,← Binary.third_quarter] at hh
  have h1 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hh
  have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt retention_pos) hh
  rw [Binary.half_square,mul_comm J Y] at h1
  have h3 := TreeR.add_le_add_left Y (TreeR.le_trans h1 h2)
  rw [add_comm Y W,scale_balance] at h3
  have h4 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt Binary.q_pos) h3
  rw [mul_one,left_distrib] at h4
  have h5 := TreeR.add_le_add_left (Y*(Y*Y)) h4
  rw [add_comm (W*Y),← add_assoc,← right_distrib,add_comm Y W,scale_balance,
      one_mul,← right_distrib,add_comm Y W,scale_balance,one_mul] at h5
  have h6 := TreeR.add_le_add_right (-W) h5
  rw [add_assoc,add_neg_cancel,add_zero] at h6
  have h7 : Y + -W = J := by rw [Binary.third_quarter,add_right_comm,add_neg_cancel,zero_add]
  rwa [h7] at h6

theorem positive (n : TreeN) : 𝟘 < residual n := by
  induction n with
  | nil => exact TreeR.zero_lt_one
  | cons i n ih => exact TreeR.mul_pos retention_pos ih

theorem strict (n : TreeN) : residual (s n) < residual n := by
  have ht := TreeR.mul_lt_mul_of_pos_left (positive n) retention_lt
  rw [mul_one,mul_comm] at ht
  exact ht

theorem decreases {i j : TreeN} (h : TreeN.PathLE i j) : residual j ≤ residual i := by
  obtain ⟨k,rfl⟩ := TreeN.exists_of_le h
  clear h
  induction k with
  | nil =>
    change residual (i+o) ≤ residual i
    rw [TreeN.add_zero]
    exact TreeR.le_refl _
  | cons t k ih =>
    cases t
    change residual (i+s k) ≤ residual i
    rw [TreeN.add_succ]
    exact TreeR.le_trans (TreeR.le_of_lt (strict (i+k))) ih

def ticks : TreeN → TreeN
  | [] => o
  | _::n => s (s (s (ticks n)))

theorem precision (k : TreeN) : residual (ticks k) ≤ ofQ (eps k) := by
  induction k with
  | nil =>
    change (𝟙:F) ≤ ofQ (eps o)
    rw [eps_zero,ofQ_one]
    exact TreeR.le_refl _
  | cons i k ih =>
    cases i
    have e : J*ofQ (eps k) = ofQ (eps (s k)) := by
      rw [← halfR_agree,← ofQ_mul,← eps_succ_add k,left_distrib,← right_distrib,half_double,one_mul]
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (positive (ticks k))) three_turns
    rw [mul_comm _ (Y*_ ),mul_comm _ J,mul_assoc Y,mul_assoc Y] at h
    change Y*(Y*(Y*residual (ticks k))) ≤ ofQ (eps (s k))
    rw [← e]
    exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) ih)

theorem decay : TreeR.ConvergesTo residual 𝟘 := by
  intro k
  refine ⟨ticks k,?_⟩
  intro n hn
  have h := TreeR.le_trans (decreases hn) (precision k)
  rw [zero_add]
  refine ⟨h,?_⟩
  have ht := TreeR.add_le_add (TreeR.le_of_lt (positive n)) (TreeR.le_trans (TreeR.le_of_lt (positive n)) h)
  rwa [zero_add] at ht

end CNNA.PaperEUnit.Exchange
