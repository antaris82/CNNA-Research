import Unit15Yield
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit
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

theorem arm_form (v w : H p) (x y : F) :
    (form p o (arm p v x) (arm p w y)).1 = x*y*B p v w := by
  change (externalHermitian p (arm p v x) (arm p w y)).1 = _
  rw [externalHermitian_coordinates]
  change B p (S p x v) (S p y w) + B p (Z p) (Z p) = _
  rw [omegaHaarCompletion_pair_zero_left,add_zero,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,mul_assoc]

theorem product_law (v w : H p) (a b c d : F) (n : TreeN) (x y : F) :
    (form p n (supply p v a b n x) (supply p w c d n y)).1 =
      (x*y)*repeatProduct (a*c+b*d) n*B p v w := by
  induction n generalizing x y with
  | nil =>
    change (form p o (arm p v x) (arm p w y)).1 = (x*y)*𝟙*B p v w
    rw [arm_form,mul_one]
  | cons i n ih =>
    have h := ih (x*a) (y*c)
    have h' := ih (x*b) (y*d)
    have ht := congr (congrArg (fun z : F => (z + ·)) h) h'
    rw [← right_distrib,← right_distrib,mul_mul_mul_comm x a y c,mul_mul_mul_comm x b y d,
       ← left_distrib,mul_assoc (x*y) (a*c+b*d)] at ht
    exact ht

theorem ones (n : TreeN) : repeatProduct 𝟙 n = 𝟙 := by
  induction n with
  | nil => rfl
  | cons i n ih => rw [repeatProduct,one_mul,ih]

theorem input_norm (v : H p) (a b : F) (h : a*a+b*b=𝟙) (n : TreeN) :
    (form p n (supply p v a b n 𝟙) (supply p v a b n 𝟙)).1 = E p v := by
  rw [product_law,h,ones,one_mul,one_mul,one_mul,omegaHaarCompletion_pair_self]

theorem product_norm (v : H p) (a b : F) (h : a*a+b*b=𝟙) (n : TreeN) :
    let x := scan p g n id (supply p v a b n 𝟙)
    (form p n x x).1 = E p v := by
  have he := (unitary p g n).inner (supply p v a b n 𝟙) (supply p v a b n 𝟙)
  exact (congrArg Prod.fst he).trans (input_norm p v a b h n)

theorem power_square (a : F) (n : TreeN) :
    repeatProduct a n * repeatProduct a n = repeatProduct (a*a) n := by
  induction n with
  | nil => exact one_mul _
  | cons i n ih =>
    change a*repeatProduct a n * (a*repeatProduct a n) = (a*a) * repeatProduct (a*a) n
    rw [mul_mul_mul_comm,ih]

end CNNA.PaperEUnit
