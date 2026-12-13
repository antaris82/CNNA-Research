import Phase3_0042.ComplexLine
import Phase3_0009.PairDynamics

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "P" => p3arLineProject o b x ρ
local notation "U" => p3iPairResponse o b x ρ

theorem cnna_pure_projector_image (A Y : V) (hu : E A A = 𝟙) :
    (∃ B : V, P A B = Y) ↔ (∃ z : r173RotationCoord, Y = p3hPairComplexScale o b x ρ z A) := by
    constructor
    ·
        rintro ⟨B, hB⟩
        exact ⟨p3hHermitian o b x ρ A B, hB.symm⟩
    ·
        rintro ⟨z, rfl⟩
        refine ⟨p3hPairComplexScale o b x ρ z A, ?_⟩
        unfold p3arLineProject
        rw [p3ar_line_read o b x ρ A hu z]

theorem cnna_even_response_line_covariant (n m : TreeN) (A B : V) :
    U (p3gTwice n) (p3gTwice m) (P A B) =
      P (U (p3gTwice n) (p3gTwice m) A) (U (p3gTwice n) (p3gTwice m) B) := by
    unfold p3arLineProject
    rw [p3i_even_response_complex_scale, p3i_even_response_hermitian]

theorem cnna_even_response_line_conjugate (n m : TreeN) (A B : V) :
    U (p3gTwice n) (p3gTwice m) (P A (U (p3gTwice m) (p3gTwice n) B)) =
      P (U (p3gTwice n) (p3gTwice m) A) B := by
    rw [cnna_even_response_line_covariant, p3i_pair_response_inverse]

theorem cnna_even_response_pure_idempotent (n m : TreeN) (A B : V) (hu : E A A = 𝟙) :
    let A' := U (p3gTwice n) (p3gTwice m) A
    P A' (P A' B) = P A' B := by
    dsimp only
    apply p3ar_line_project_idempotent
    rw [p3i_pair_response_isometry, hu]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnna_pure_projector_image
#print axioms LocalStar.Rootless.cnna_even_response_line_covariant
#print axioms LocalStar.Rootless.cnna_even_response_line_conjugate
#print axioms LocalStar.Rootless.cnna_even_response_pure_idempotent
