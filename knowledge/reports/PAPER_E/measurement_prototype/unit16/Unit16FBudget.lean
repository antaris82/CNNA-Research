import Unit16FAperture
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

def accumulate (f : TreeN → F) : TreeN → F
  | [] => 𝟘
  | _::n => accumulate f n + f n

theorem repeated (f : TreeN → F) (e : F) (n : TreeN)
    (h : ∀ j, lt j n → f j = e) : accumulate f n = num n * e := by
  induction n with
  | nil =>
    change 𝟘 = num o * e
    rw [TreeR.natR_zero,zero_mul]
  | cons i n ih =>
    cases i
    change accumulate f n + f n = num (s n) * e
    rw [ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self _))),h n (TreeN.lt_succ_self _),
      ← TreeN.add_one n,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul]

def markers (n : TreeN) (x : Bank p (s n)) := accumulate (fun j => onWeight p n j x) n

def reservesTotal (n : TreeN) (x : Bank p (s n)) := accumulate (fun j => remaining p g n j x) n

theorem marker_gain (n : TreeN) (a b : F) :
    markers p n (state p g n a b) = num n * (b*b) := by
  refine repeated _ _ _ (fun j h => ?_)
  exact marginal p g (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt h)) a b

def visible (n : TreeN) (x : Bank p (s n)) := markers p n x + meter p g (s n) x

theorem combined (n : TreeN) (a b : F) :
    visible p g n (state p g n a b) = num (s n)*(b*b) := by
  rw [visible,marker_gain,terminal,← TreeN.add_one n,TreeR.natR_add,TreeR.natR_one,
    right_distrib,one_mul]

theorem balance (n : TreeN) (x : Bank p (s n)) :
    markers p n x + reservesTotal p g n x = num n * (form p (s n) x x).1 := by
  let f := fun j => onWeight p n j x
  let h := fun j => remaining p g n j x
  have hs (m : TreeN) :
      accumulate f m + accumulate h m = accumulate (fun j => f j + h j) m := by
    induction m with
    | nil => exact add_zero _
    | cons i m ih =>
      simp only [accumulate]
      rw [add_add_add_comm,ih]
  exact (hs n).trans (repeated _ _ _ (fun j _ => reserve_identity p g n j x))

theorem empty (n : TreeN) (x : Bank p u) : markers p n (extend p n x) = 𝟘 := by
  apply Eq.trans _ (mul_zero (num n))
  exact repeated _ _ _ (fun _ hj => before p hj x)

theorem pure_debit (n : TreeN) (x : Bank p u) :
    markers p n (drive p g n (extend p n x)) + reservesTotal p g n (drive p g n (extend p n x)) =
    reservesTotal p g n (extend p n x) := by
  have h := balance p g n (extend p n x)
  rw [empty,zero_add] at h
  rw [balance,(reversible p g n).inner,h]

theorem funded (n : TreeN) (a b : F) (h : a*a+b*b=𝟙) :
    let x := extend p n (start p g a b)
    let y := drive p g n x
    markers p n y = num n*(b*b) ∧ reservesTotal p g n x = num n*T ∧
    markers p n y + reservesTotal p g n y = reservesTotal p g n x ∧
    (form p (s n) y y).1 = T := by
  refine ⟨marker_gain p g n a b,?_,pure_debit p g n _,price p g n a b h⟩
  have ht := balance p g n (extend p n (start p g a b))
  rw [empty,zero_add,(linear_extension p n).2.2,start,input_norm p _ _ _ h,ready_energy] at ht
  exact ht

end CNNA.PaperEUnit.Cascade
