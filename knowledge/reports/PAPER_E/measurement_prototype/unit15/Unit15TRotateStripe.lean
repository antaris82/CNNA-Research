import Unit15TRotateFrame
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Transport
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
local notation "M" => r169Frame

def stripe (c t : F) : (n : TreeN) → Bank p n → Bank p n → Bank p n
  | [], x, y => (M p x.1 y.1 c t,M p x.2 y.2 c t)
  | _::n, x, y => (stripe c t n x.1 y.1,stripe c t n x.2 y.2)

variable (c t : F)

theorem stripe_sum (n : TreeN) (x y z w : Bank p n) :
    stripe p c t n (addBank p n x y) (addBank p n z w) =
        addBank p n (stripe p c t n x z) (stripe p c t n y w) := by
    induction n with
    | nil => exact Prod.ext (frame_sum p c t x.1 y.1 z.1 w.1) (frame_sum p c t x.2 y.2 z.2 w.2)
    | cons i n ih => exact Prod.ext (ih x.1 y.1 z.1 w.1) (ih x.2 y.2 z.2 w.2)

theorem stripe_scale (n : TreeN) (q : C) (x y : Bank p n) :
    stripe p c t n (scale p q n x) (scale p q n y) = scale p q n (stripe p c t n x y) := by
    induction n with
    | nil =>
      exact Prod.ext (frame_swap p c t q.1 (-q.2) x.1 x.2 y.1 y.2)
        (frame_swap p c t q.2 q.1 x.1 x.2 y.1 y.2)
    | cons i n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

theorem stripe_undo (h : c*c+t*t=𝟙) (n : TreeN) (x y : Bank p n) :
    stripe p c (-t) n (stripe p c t n x y) (stripe p c (-t) n y x) = x := by
    induction n with
    | nil => exact Prod.ext (frame_undo p c t h x.1 y.1) (frame_undo p c t h x.2 y.2)
    | cons i n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

theorem join_shuffle (x y z w : C) :
    join (join x y) (join z w) = join (join x z) (join y w) :=
    Prod.ext (add_add_add_comm x.1 y.1 z.1 w.1) (add_add_add_comm x.2 y.2 z.2 w.2)

theorem stripe_pair (h : c*c+t*t=𝟙) (n : TreeN) (x y z w : Bank p n) :
    join (form p n (stripe p c t n x y) (stripe p c t n z w))
      (form p n (stripe p c (-t) n y x) (stripe p c (-t) n w z)) =
       join (form p n x z) (form p n y w) := by
    induction n with
    | nil =>
        simp only [form,stripe,externalHermitian_coordinates,join]
        rw [externalHermitian_coordinates p x z,externalHermitian_coordinates p y w]
        apply Prod.ext
        · dsimp only
          rw [add_add_add_comm,frame_form p c t h,frame_form p c t h,add_add_add_comm]
        · dsimp only
          rw [add_add_add_comm,← neg_add,frame_form p c t h,frame_form p c t h,neg_add,add_add_add_comm]
    | cons i n ih =>
        dsimp only [form,stripe]
        rw [join_shuffle,ih,ih,join_shuffle]

theorem stripe_supply (n : TreeN) (v : H p) (a b x y : F) :
    stripe p c t n (supply p v a b n x) (supply p v a b n y) =
      supply p v a b n (c*x+t*y) := by
    induction n generalizing x y with
    | nil =>
        dsimp only [stripe,supply,arm]
        rw [frame_arm]
        simp only [r169Frame,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
        rfl
    | cons i n ih =>
        dsimp only [stripe,supply]
        rw [ih,ih,right_distrib,right_distrib,mul_assoc,mul_assoc,mul_assoc,mul_assoc]

end CNNA.PaperEUnit.Transport
