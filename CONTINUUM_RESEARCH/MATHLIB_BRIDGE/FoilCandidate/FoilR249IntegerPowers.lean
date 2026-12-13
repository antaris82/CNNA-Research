import Phase3_0201.FoilR249SiblingRotations
import Phase3_0154.ExteriorPackets

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "G" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "T" => omegaRealTwo
local notation "W" => p3psWord

def ffR249IntegerRotation (m d : Int) : Nat → Int × Int
    | 0 => (1,0)
    | n+1 =>
        let z := ffR249IntegerRotation m d n
        (m*z.1 - d*z.2, z.1 + m*z.2)

private theorem ff_r249_integer_rotation_mod3 (m d : Int) (hm : m % 3 = 1) (hd : d % 3 = 2)
    (n : Nat) :
    let z := ffR249IntegerRotation m d (n+1)
    (z.1 % 3 = 1 ∧ z.2 % 3 = 1) ∨ (z.1 % 3 = 2 ∧ z.2 % 3 = 2) := by
    induction n with
    | zero =>
        change ((m*1-d*0)%3=1 ∧ (1+m*0)%3=1) ∨ _
        rw [Int.mul_one,Int.mul_zero,Int.mul_zero,Int.sub_zero,Int.add_zero,hm]
        exact Or.inl ⟨rfl,rfl⟩
    | succ n ih =>
        dsimp only at ih
        let z := ffR249IntegerRotation m d (n+1)
        change ((m*z.1-d*z.2)%3=1 ∧ (z.1+m*z.2)%3=1) ∨
            ((m*z.1-d*z.2)%3=2 ∧ (z.1+m*z.2)%3=2)
        rw [Int.sub_emod (m*z.1) (d*z.2) 3, Int.add_emod z.1 (m*z.2) 3,
            Int.mul_emod m z.1 3, Int.mul_emod d z.2 3, Int.mul_emod m z.2 3,hm,hd]
        rcases ih with ⟨h0,h1⟩ | ⟨h0,h1⟩
        · change z.1%3=1 at h0
          change z.2%3=1 at h1
          rw [h0,h1]
          decide
        · change z.1%3=2 at h0
          change z.2%3=2 at h1
          rw [h0,h1]
          decide

theorem ff_r249_integer_sibling_no_quarter (n : Nat) :
    (ffR249IntegerRotation 25 104 n).1 ≠ 0 ∧ (ffR249IntegerRotation 7 32 n).1 ≠ 0 := by
    cases n with
    | zero => decide
    | succ n =>
        have nz (m d : Int) (hm : m%3=1) (hd : d%3=2) : (ffR249IntegerRotation m d (n+1)).1 ≠ 0 := by
            intro he
            have h := ff_r249_integer_rotation_mod3 m d hm hd n
            dsimp only at h
            rcases h with ⟨h0,_⟩ | ⟨h0,_⟩
            · rw [he] at h0
              exact (by decide : (0 : Int)%3 ≠ 1) h0
            · rw [he] at h0
              exact (by decide : (0 : Int)%3 ≠ 2) h0
        exact ⟨nz 25 104 (by decide) (by decide),nz 7 32 (by decide) (by decide)⟩

theorem ff_r249_integer_sibling_215 :
    let a := ffR249IntegerRotation 25 104 215
    let b := ffR249IntegerRotation 7 32 215
    0 < a.2 ∧ 0 < b.2 ∧
        25000*a.1*a.1 < 11*(27 : Int)^430 ∧
        10000*b.1*b.1 < 21*(9 : Int)^430 := by
    decide +kernel

theorem ff_r249_integer_real_chebyshev (m d : Int) (n : Nat) :
    (ffR249IntegerRotation m d (n+2)).1 =
        2*m*(ffR249IntegerRotation m d (n+1)).1 -
            (m*m+d)*(ffR249IntegerRotation m d n).1 := by
    let x := (ffR249IntegerRotation m d n).1
    let y := (ffR249IntegerRotation m d n).2
    change m*(m*x-d*y)-d*(x+m*y) = 2*m*(m*x-d*y)-(m*m+d)*x
    rw [Int.mul_assoc 2 m (m*x-d*y)]
    simp only [Int.mul_sub,Int.mul_add,Int.add_mul]
    rw [← Int.mul_assoc m m x,← Int.mul_assoc m d y,← Int.mul_assoc d m y,Int.mul_comm d m]
    omega

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_r249_integer_sibling_no_quarter
#print axioms LocalStar.Rootless.ff_r249_integer_sibling_215
#print axioms LocalStar.Rootless.ff_r249_integer_real_chebyshev
