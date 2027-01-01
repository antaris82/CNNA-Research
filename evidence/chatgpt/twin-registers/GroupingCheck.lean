import Phase
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.GroupingCheck
open CNNA.Lab CNNA.Relative CNNA.Contact
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
variable (p : N)

/-- Output and next memory of a single elementary step of the contact. -/
def out (x m : R) : R := x*coeff + m*coupling
def nx (x m : R) : R := x*(-omegaRealTwo) + m*coeff

theorem pairStep (x m y : R) :
    produced x m y = mix (out y (nx x m)) (out x m) ∧ leftOver x m y = nx y (nx x m) :=
  ⟨rfl,rfl⟩

def gap (v : R × R) : R := intensity v.1 + -intensity v.2

theorem gapPair (x m y : R) : gap (produced x m y) = out y (nx x m) * out x m := by
  rw [(pairStep x m y).1,gap,contrast]

/-- Register contrast summed over the pairs (first, second), (third, fourth), ... -/
def grouped : R → List R → R
  | m, x::y::xs => gap (produced x m y) + grouped (leftOver x m y) xs
  | _, _ => 𝟘
/-- The same sum for the other grouping. -/
def regrouped : R → List R → R
  | m, x::xs => grouped (nx x m) xs
  | _, [] => 𝟘
/-- Products of all consecutive outputs, without any grouping. -/
def lagOut : R → List R → R
  | m, x::y::xs => out y (nx x m) * out x m + lagOut (nx x m) (y::xs)
  | _, _ => 𝟘
def lagIn : List R → R
  | x::y::xs => x*y + lagIn (y::xs)
  | _ => 𝟘
/-- Product of the last two memory values. -/
def tail : R → List R → R
  | m, x::y::xs => tail (nx x m) (y::xs)
  | m, [x] => m*nx x m
  | _, [] => 𝟘

theorem split (m : R) (xs : List R) : lagOut m xs = grouped m xs + regrouped m xs := by
  induction xs generalizing m with
  | nil => exact (add_zero _).symm
  | cons x xs ih =>
    cases xs with
    | nil => exact (add_zero _).symm
    | cons y xs =>
      rw [lagOut,ih,grouped,gapPair,regrouped,regrouped,(pairStep x m y).2,add_assoc,
        add_comm (grouped (nx x m) (y::xs))]

open LocalStar.PolyId
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "M" => PE.var (s (s o))
local notation "C" => PE.var (s (s (s o)))
local notation "D" => PE.var (s (s (s (s o))))

/-- The lossless contact preserves the pairing of two successive steps. -/
theorem stepLaw (x y m : R) :
    (out y (nx x m)*out x m + out y (nx x m)*out x m) + coupling*(nx x m*nx y (nx x m)) =
    (x*y+x*y) + coupling*(m*nx x m) := by
  have k : coeff*coeff + (coupling+coupling) = 𝟙 := CNNA.Cascade.norm
  have e : polyCheck
      (((Y*C+(X*(-(PE.one+PE.one))+M*C)*D)*(X*C+M*D) +
        (Y*C+(X*(-(PE.one+PE.one))+M*C)*D)*(X*C+M*D)) +
        D*((X*(-(PE.one+PE.one))+M*C)*(Y*(-(PE.one+PE.one))+(X*(-(PE.one+PE.one))+M*C)*C)))
      ((C*C+(D+D))*((X*Y+X*Y)+D*(M*(X*(-(PE.one+PE.one))+M*C)))) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [x,y,m,coeff,coupling]) e
  have h' : (out y (nx x m)*out x m + out y (nx x m)*out x m) + coupling*(nx x m*nx y (nx x m)) =
    (coeff*coeff+(coupling+coupling))*((x*y+x*y) + coupling*(m*nx x m)) := h
  rw [h',k,one_mul]

/-- The sum over both groupings is fixed by the input, up to the remaining memory. -/
theorem balance (m x : R) (xs : List R) :
    (lagOut m (x::xs) + lagOut m (x::xs)) + coupling*tail m (x::xs) =
    (lagIn (x::xs) + lagIn (x::xs)) + coupling*(m*nx x m) := by
  induction xs generalizing m x with
  | nil => rfl
  | cons y xs ih =>
    have a := ih (nx x m) y
    have b := stepLaw x y m
    rw [lagOut,lagIn,tail]
    generalize lagOut (nx x m) (y::xs) = u at a ⊢
    generalize lagIn (y::xs) = v at a ⊢
    generalize out y (nx x m)*out x m = q at b ⊢
    have t (q u z : R) : ((q+u)+(q+u))+z = (q+q)+((u+u)+z) := by
      rw [add_assoc q u,add_left_comm u q u,← add_assoc q q,add_assoc]
    rw [t,a,t,add_left_comm,b,add_left_comm]

/-- Delaying the whole train by one slot exchanges the two groupings. -/
theorem oneSlot (xs : List R) :
    grouped 𝟘 (𝟘::xs) = regrouped 𝟘 xs := by
  have z : nx 𝟘 𝟘 = 𝟘 := by rw [nx,zero_mul,zero_mul,add_zero]
  have w : out 𝟘 𝟘 = 𝟘 := by rw [out,zero_mul,zero_mul,add_zero]
  cases xs with
  | nil => rfl
  | cons y xs => rw [grouped,gapPair,w,mul_zero,zero_add,(pairStep _ _ _).2,z,regrouped]

/-- If the input has no consecutive pulses, the one-slot delay reverses the summed contrast
up to the remaining memory. -/
theorem flips (x : R) (xs : List R) (h : lagIn (x::xs) = 𝟘) :
    let g := grouped 𝟘 (x::xs) + grouped 𝟘 (𝟘::x::xs)
    (g+g) + coupling*tail 𝟘 (x::xs) = 𝟘 := by
  dsimp only
  rw [oneSlot,← split,balance,h,zero_mul,mul_zero,add_zero,add_zero]

theorem bothInputs (a b : R) :
    lagIn (𝟘::Relative.pulses a 𝟘 b) = 𝟘 ∧ lagIn (𝟘::Relative.pulses 𝟘 a b) = 𝟘 := by
  simp only [Relative.pulses,lagIn,zero_mul,mul_zero,add_zero,and_self]

def flat : List (R × R) → List R
  | [] => []
  | q::qs => q.1::q.2::flat qs
def size : List (R × R) → Nat
  | [] => 0
  | _::qs => size qs + 1
def stored : List (R × R) → R
  | [] => 𝟘
  | v::vs => gap v + stored vs

/-- The records written by the actual operator on Ω carry exactly the grouped contrast. -/
theorem recorded (x m : R) (qs : List (R × R)) (v : R × R) (old : List (R × R)) :
    ∃ (z n : R) (w : R × R) (rest : List (R × R)),
      orbit p (size qs) (labState p x m (flat qs) v old) = labState p z n [] w rest ∧
      stored (w::rest) = grouped m (x::flat qs) + stored (v::old) := by
  induction qs generalizing x m v old with
  | nil => exact ⟨x,m,v,old,rfl,(zero_add _).symm⟩
  | cons q qs ih =>
    obtain ⟨z,n,w,rest,a,b⟩ := ih q.2 (leftOver x m q.1) (produced x m q.1) (v::old)
    refine ⟨z,n,w,rest,?_,?_⟩
    · rw [flat,size,orbit,law,a]
    · rw [b,flat,grouped,stored,add_comm (gap _) (grouped _ _),add_assoc]
end CNNA.GroupingCheck
