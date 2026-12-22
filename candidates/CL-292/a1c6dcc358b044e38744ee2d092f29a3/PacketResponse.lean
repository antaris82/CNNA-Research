import PacketMoment
import PacketClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PacketResponse
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "J" => CNNA.ModeClock.current
open CNNA.PacketMoment

def read (x : F × C) : Cell :=
    ⟨x.1,x.2.1*x.2.1,x.2.2*x.2.2⟩

def turn (q : C) (x : F × C) : F × C := (x.1,M q x.2)

private theorem local_mass (q : C) (hq : r173RotationUnit q) (x : F × C) :
        (read (turn q x)).right+(read (turn q x)).left = (read x).right+(read x).left := by
    change D (M q x.2) = D x.2
    change D q = 𝟙 at hq
    rw [r173Rotation_norm_mul,hq,one_mul]

theorem rotated_moment (q : C) (hq : r173RotationUnit q) (xs : List (F × C)) :
        firstMoment ((xs.map (turn q)).map read) = firstMoment (xs.map read) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,firstMoment,firstMoment,
          local_mass q hq x,ih]
      rfl

theorem rotated_shift (q : C) (hq : r173RotationUnit q) (xs : List (F × C)) :
        shiftedMoment ((xs.map (turn q)).map read) =
        firstMoment (xs.map read) + CNNA.ModeClock.total J ((xs.map (turn q)).map Prod.snd) := by
    rw [shift_moment,rotated_moment q hq xs]
    apply congrArg (fun y : F => firstMoment (xs.map read)+y)
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,CNNA.PacketMoment.current,CNNA.ModeClock.total,ih]
      rfl

theorem weighted_current_mode (rho : F) (x : C) :
        J (CNNA.ModeClock.scale rho x) = (rho*rho)*J x := by
    unfold CNNA.ModeClock.scale CNNA.ModeClock.current
    dsimp only
    rw [mul_mul_mul_comm rho x.1 rho,mul_mul_mul_comm rho x.2 rho,← mul_neg,← left_distrib]

end CNNA.PacketResponse
