import Phase3_0044.ProjectiveDistance
import Phase3_0027.FrameBridge

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "mulC" => r173RotationMul
local notation "conjC" => r173RotationInv

private theorem p3bl_cancel_cycle (p q a d f : r173RotationCoord)
    (hp : mulC p q = r173RotationOne) :
    mulC (mulC p a) (mulC d (mulC q f)) = mulC a (mulC d f) := by
  calc
    _ = mulC p (mulC a (mulC d (mulC q f))) := r173Rotation_mul_assoc _ _ _
    _ = mulC p (mulC a (mulC q (mulC d f))) := by
      rw [← r173Rotation_mul_assoc d q f,r173Rotation_mul_comm d q,r173Rotation_mul_assoc q d f]
    _ = mulC p (mulC q (mulC a (mulC d f))) := by
      rw [← r173Rotation_mul_assoc a q (mulC d f),r173Rotation_mul_comm a q,r173Rotation_mul_assoc q a (mulC d f)]
    _ = _ := by
      rw [← r173Rotation_mul_assoc p q (mulC a (mulC d f)),hp,r173Rotation_mul_comm r173RotationOne (mulC a (mulC d f)),r173Rotation_mul_one]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "h" => p3hHermitian o b x ρ
local notation "C" => p3hPairComplexScale o b x ρ
local notation "P" => p3arLineProject o b x ρ

def p3blBargmann (A B F : V) : r173RotationCoord := mulC (h A B) (mulC (h B F) (h F A))

local notation "B₃" => p3blBargmann o b x ρ

theorem p3bl_bargmann_cyclic (A B F : V) : B₃ B F A = B₃ A B F := by
  unfold p3blBargmann
  rw [← r173Rotation_mul_assoc (h B F) (h F A) (h A B),r173Rotation_mul_comm (mulC (h B F) (h F A)) (h A B)]

theorem p3bl_bargmann_phase_left (A B F : V) (z : r173RotationCoord) (hz : r173RotationUnit z) :
    B₃ (C z A) B F = B₃ A B F := by
  unfold p3blBargmann
  rw [p3aq_hermitian_phase_left,p3h_hermitian_complex_right]
  exact p3bl_cancel_cycle (conjC z) z (h A B) (h B F) (h F A)
    ((r173Rotation_mul_comm (conjC z) z).trans (r173Rotation_mul_inv z hz))

theorem p3bl_bargmann_phase (A B F : V) (z w v : r173RotationCoord)
    (hz : r173RotationUnit z) (hw : r173RotationUnit w) (hv : r173RotationUnit v) :
    B₃ (C z A) (C w B) (C v F) = B₃ A B F := by
  rw [p3bl_bargmann_phase_left o b x ρ A (C w B) (C v F) z hz,
    p3bl_bargmann_cyclic o b x ρ (C v F) A (C w B),
    p3bl_bargmann_phase_left o b x ρ F A (C w B) v hv,
    p3bl_bargmann_cyclic o b x ρ (C w B) F A,
    p3bl_bargmann_phase_left o b x ρ B F A w hw,
    p3bl_bargmann_cyclic o b x ρ A B F]

theorem p3bl_bargmann_norm (A B F : V) :
    r173RotationNorm (B₃ A B F) = r173RotationNorm (h A B)*(r173RotationNorm (h B F)*r173RotationNorm (h F A)) := by
  unfold p3blBargmann
  rw [r173Rotation_norm_mul,r173Rotation_norm_mul]

theorem p3bl_line_loop (A B F : V) : P A (P B (P F A)) = C (B₃ A B F) A := by
  change C (h A (C (h B (C (h F A) F)) B)) A = C (B₃ A B F) A
  rw [p3h_hermitian_complex_right,p3h_hermitian_complex_right]
  unfold p3blBargmann
  rw [r173Rotation_mul_comm (h F A) (h B F),r173Rotation_mul_comm (mulC (h B F) (h F A)) (h A B)]

theorem p3bl_line_loop_read (A B F : V) (hu : E A A = 𝟙) :
    h A (P A (P B (P F A))) = B₃ A B F := by
  rw [p3bl_line_loop,p3ar_line_read o b x ρ A hu]

theorem p3bl_line_loop_energy (A B F : V) (hu : E A A = 𝟙) :
    E (P A (P B (P F A))) (P A (P B (P F A))) = r173RotationNorm (B₃ A B F) := by
  rw [p3bl_line_loop,p3i_complex_action_energy,hu,mul_one]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3blBargmann
#print axioms LocalStar.Rootless.p3bl_bargmann_cyclic
#print axioms LocalStar.Rootless.p3bl_bargmann_phase_left
#print axioms LocalStar.Rootless.p3bl_bargmann_phase
#print axioms LocalStar.Rootless.p3bl_bargmann_norm
#print axioms LocalStar.Rootless.p3bl_line_loop
#print axioms LocalStar.Rootless.p3bl_line_loop_read
#print axioms LocalStar.Rootless.p3bl_line_loop_energy
