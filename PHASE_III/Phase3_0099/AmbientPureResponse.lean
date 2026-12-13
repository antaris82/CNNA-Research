import ConsolidatedRun2.B05DoubledResponseAction

open CSR CRing

namespace LocalStar.Rootless.Run2B05

section
variable (p : OmegaNode TreeN.zero)
local notation "V" => R180ComplexVector p
local notation "h" => externalHermitian p
local notation "C" => externalScalar p
local notation "U" => diagonalIterate p

def cnnaAmbientLineProject (A B : V) : V := C (h A B) A

local notation "P" => cnnaAmbientLineProject p

theorem cnna_ambient_line_read (A : V) (hu : h A A = r173RotationOne)
    (z : r173RotationCoord) : h A (C z A) = z := by
    rw [externalHermitian_scalar_right, hu, r173Rotation_mul_one]

theorem cnna_ambient_line_image (A Y : V) (hu : h A A = r173RotationOne) :
    (∃ B : V, P A B = Y) ↔ (∃ z : r173RotationCoord, Y = C z A) := by
    constructor
    ·
        rintro ⟨B, hB⟩
        exact ⟨h A B, hB.symm⟩
    ·
        rintro ⟨z, rfl⟩
        refine ⟨C z A, ?_⟩
        unfold cnnaAmbientLineProject
        rw [cnna_ambient_line_read p A hu z]

theorem cnna_ambient_line_conjugate (a d : OmegaHaarAnchorIndex) (n : TreeN) (A B : V) :
    U a d n (P A (U d a n B)) = P (U a d n A) B := by
    calc
        _ = P (U a d n A) (U a d n (U d a n B)) := by
            unfold cnnaAmbientLineProject
            rw [diagonalIterate_scalar, diagonalIterate_preserves]
        _ = _ := by rw [diagonalIterate_inverse]

theorem cnna_ambient_line_evolved_idempotent (a d : OmegaHaarAnchorIndex) (n : TreeN)
    (A B : V) (hu : h A A = r173RotationOne) :
    let A' := U a d n A
    P A' (P A' B) = P A' B := by
    dsimp only
    have hu' : h (U a d n A) (U a d n A) = r173RotationOne := by
        rw [diagonalIterate_preserves, hu]
    unfold cnnaAmbientLineProject
    rw [cnna_ambient_line_read p _ hu']

end
end LocalStar.Rootless.Run2B05

#print axioms LocalStar.Rootless.Run2B05.cnna_ambient_line_read
#print axioms LocalStar.Rootless.Run2B05.cnna_ambient_line_image
#print axioms LocalStar.Rootless.Run2B05.cnna_ambient_line_conjugate
#print axioms LocalStar.Rootless.Run2B05.cnna_ambient_line_evolved_idempotent

#print axioms LocalStar.Rootless.Run2B05.cnnaAmbientLineProject
