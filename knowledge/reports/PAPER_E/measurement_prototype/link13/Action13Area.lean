import Action13Plane

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEPrototype
open LocalStar.Rootless.RegisterExistingComplex LocalStar.Rootless.PortBridge
open CNNA.PaperEPilot
namespace CNNA.PaperEAction
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "R" => ffFoilAdjacentCoord o
local notation "T" => omegaRealTwo
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 125000
set_option maxRecDepth 8192

local notation "ρ" => ffFoilAdjacentNormalizer o
local notation "λ₀" => ofQ (ffGapAdjacent o)

/-- Binary inverse normalizer, already fixed by the witness cuts. -/
abbrev h : F := r234D

theorem h_positive : 𝟘 < h := by
  rw [h,r234_inverse_explicit]
  apply TreeR.mul_pos _ r162SqrtSevenReal_pos
  rw [← ofQ_zero]
  exact ofQ_lt_ofQ (TOField.inv_pos r162EightQ_pos)

theorem half_two : c109Half*T = 𝟙 := by
  rw [omegaRealTwo,left_distrib,mul_one,c109_half_double]

theorem half_sine : c109Half*r234Sin = h := by
  rw [r234Sin,← mul_assoc,half_two,one_mul]

theorem h_from_port : h = ρ * ((𝟙 + -λ₀)*λ₀) := by
  have he : c109Half*(R).2 = c109Half*r234Sin := congrArg (fun q : C => c109Half*q.2) primitive
  rw [half_sine] at he
  change c109Half*(T*(ρ*((𝟙 + -λ₀)*λ₀))) = h at he
  rwa [← mul_assoc,half_two,one_mul,eq_comm] at he

theorem h_normalizes : h*ρ = 𝟙 := by
  rw [h_from_port,mul_right_comm,ff_foil_adjacent_normalizes o apparatus.out]

theorem h_square : h*h = (𝟙 + -λ₀)*λ₀ := by
  calc
    h*h = h*(ρ * ((𝟙 + -λ₀)*λ₀)) := congrArg (fun x => h*x) h_from_port
    _ = _ := by rw [← mul_assoc,h_normalizes,one_mul]

theorem h_exact : h*h = ofQ (r162SevenQ * (inv r162EightQ * inv r162EightQ)) := by
  rw [h,r234_inverse_explicit,mul_mul_mul_comm,r162SqrtSevenReal_square,
    ← ofQ_mul,← ofQ_mul,mul_comm _ r162SevenQ]

theorem comm_eq (p : N) (v : H p) : comm p v = W p h (J p v) := by
  unfold J omegaHaarSpectralComplex
  rw [omegaHaarCompletion_scale_mul,h_normalizes,omegaHaarCompletion_scale_one]

theorem comm_energy (p : N) (x y : F) :
    E p (comm p (port p x y)) = (h*h)*E p (port p x y) := by
  rw [comm_eq,quarter,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,← omegaHaarCompletion_pair_self,port_inner,port_inner,
    neg_mul,mul_neg,neg_neg,add_comm (y*y),mul_assoc]

/-- Oriented area of the triangle with vertices zero, v and w. -/
def area (p : N) (v w : H p) := c109Half * B p (J p v) w

theorem swept (p : N) (x y : F) :
    area p (port p x y) (blade p (port p x y)) = h * E p (port p x y) := by
  rw [area,quarter,rotor,port_inner,← omegaHaarCompletion_pair_self,port_inner,
      ← half_sine,mul_assoc c109Half r234Sin]
  apply congrArg (fun v => c109Half*v)
  rw [left_distrib (-y),left_distrib x,neg_mul,neg_mul,mul_neg,neg_neg,
      mul_left_comm y r234Cos,mul_left_comm y r234Sin,mul_left_comm x r234Sin,
      mul_left_comm x r234Cos,mul_comm y x,add_comm (r234Sin*(x*x)),add_add_add_comm,
      neg_add_cancel,zero_add,add_comm (r234Sin*(y*y)),left_distrib]

theorem step_pair (p : N) (x y : F) :
    B p (port p x y) (blade p (port p x y)) = r234Cos * E p (port p x y) := by
  rw [rotor,port_inner,← omegaHaarCompletion_pair_self,port_inner,
      left_distrib x,left_distrib y,mul_neg,mul_left_comm x r234Cos,mul_left_comm x r234Sin,
      mul_left_comm y r234Sin,mul_left_comm y r234Cos,mul_comm y x,add_assoc,
      ← add_assoc (-(r234Sin*(x*y))),neg_add_cancel,zero_add,left_distrib]

end CNNA.PaperEAction
