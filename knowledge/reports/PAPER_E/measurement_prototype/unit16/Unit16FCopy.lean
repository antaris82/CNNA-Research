import Unit16FSpread
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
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
variable (p : N) (g : FFLateralSite)

local notation "T" => (𝟙+𝟙:F)
local notation "lt" => TreeN.PathLT
local notation "num" => TreeR.natR (K := QStar)

def seat (n : TreeN) (y : Bank p (s (s n))) : TreeN → F
  | [] => let v := weight p (s (s n)) (keep p (s (s n)) o y)
          (weight p (s (s n)) y + -v)*held p g (R p g) + v*held p g (Q p g u)
  | _::j => remaining p g (s n) j y

def tally (n : TreeN) (y : Bank p (s (s n))) :=
  accumulate (fun j => weight p (s (s n)) (keep p (s (s n)) j y)) (s n)

def fuel (n : TreeN) (y : Bank p (s (s n))) := accumulate (seat p g n y) (s n)

theorem copy_gain (n : TreeN) (x : Bank p (s u)) :
    tally p n (spread p n x) = num (s n) * weight p u x.2 :=
  repeated _ _ (s n) (fun _ hj => copy_marginal p hj x)

theorem seat_balance (n j : TreeN) (y : Bank p (s (s n))) :
    weight p (s (s n)) (keep p (s (s n)) j y) + seat p g n y j =
      (form p (s (s n)) y y).1 := by
  cases j with
  | nil =>
    have t := reserves p g
    change weight p (s (s n)) (keep p (s (s n)) o y) + seat p g n y [] = _
    simp only [seat,t.1,t.2,mul_one]
    rw [add_left_comm,left_distrib,mul_one,add_add_add_comm,
      add_assoc (weight p (s (s n)) y),neg_add_cancel,add_zero,weight,
      ← right_distrib,c109_half_double,one_mul]
  | cons i j => exact reserve_identity p g (s n) j y

theorem copy_balance (n : TreeN) (y : Bank p (s (s n))) :
    tally p n y + fuel p g n y = num (s n) * (form p (s (s n)) y y).1 := by
  let f := fun j => weight p (s (s n)) (keep p (s (s n)) j y)
  let h := seat p g n y
  have hs (m : TreeN) :
      accumulate f m + accumulate h m = accumulate (fun j => f j + h j) m := by
    induction m with
    | nil => exact add_zero _
    | cons i m ih =>
      simp only [accumulate]
      rw [add_add_add_comm,ih]
  exact (hs (s n)).trans (repeated _ _ _ (fun j _ => seat_balance p g n j y))

theorem pad_tally (n : TreeN) (x : Bank p (s u)) : tally p n (pad p n x) = weight p u x.2 := by
  let f := fun j => weight p (s (s n)) (keep p (s (s n)) j (pad p n x))
  have hs (m : TreeN) (h : TreeN.PathLE m n) : accumulate f (s m) = weight p u x.2 := by
    induction m with
    | nil => exact (zero_add _).trans (first_unchanged p n x)
    | cons i m ih =>
      cases i
      have he : f (s m) = 𝟘 := copy_initial p (TreeN.lt_of_succ_le h) x
      change accumulate f (s m) + f (s m) = _
      rw [he,add_zero,ih (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self m)) h)]
  exact hs n (TreeN.le_refl n)

theorem copy_debit (n : TreeN) (x : Bank p (s u)) :
    tally p n (spread p n x) + fuel p g n (spread p n x) =
      weight p u x.2 + fuel p g n (pad p n x) := by
  have he := copy_balance p g n (pad p n x)
  rw [pad_tally,(pad_linear p n).2.2] at he
  rw [copy_balance,spread_pair,he]

end CNNA.PaperEUnit.Cascade
