import Phase3_0041.IntrinsicPhase
import Phase3_0036.OrbitGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "h" => p3hHermitian o b x ρ
local notation "C" => p3hPairComplexScale o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "O" => p3hPairZero o b x ρ
local notation "δ" => r73HaarSqDist o

theorem p3ar_line_read (A : V) (hu : E A A = 𝟙) (z : r173RotationCoord) : h A (C z A) = z := by
  rw [p3h_hermitian_complex_right,p3h_hermitian_diagonal,hu]
  exact r173Rotation_mul_one z

theorem p3ar_line_injective (A : V) (hu : E A A = 𝟙) (z w : r173RotationCoord)
    (he : C z A = C w A) : z = w := by
  have hr := congrArg (h A) he
  rw [p3ar_line_read o b x ρ A hu z,p3ar_line_read o b x ρ A hu w] at hr
  exact hr

def p3arComplexLine (A : V) := {B : V // ∃ z : r173RotationCoord, B = C z A}

def p3arLineEncode (A : V) (z : r173RotationCoord) : p3arComplexLine o b x ρ A :=
  ⟨C z A,⟨z,rfl⟩⟩

def p3arLineDecode (A : V) (B : p3arComplexLine o b x ρ A) : r173RotationCoord := h A B.val

theorem p3ar_line_decode_encode (A : V) (hu : E A A = 𝟙) (z : r173RotationCoord) :
    p3arLineDecode o b x ρ A (p3arLineEncode o b x ρ A z) = z := p3ar_line_read o b x ρ A hu z

theorem p3ar_line_encode_decode (A : V) (hu : E A A = 𝟙) (B : p3arComplexLine o b x ρ A) :
    p3arLineEncode o b x ρ A (p3arLineDecode o b x ρ A B) = B := by
  apply Subtype.ext
  change C (h A B.val) A = B.val
  obtain ⟨z,hz⟩ := B.property
  rw [hz,p3ar_line_read o b x ρ A hu z]

theorem p3ar_line_chord (A : V) (hu : E A A = 𝟙) (z w : r173RotationCoord) :
    δ (R (C z A)) (R (C w A)) = p3adChord z.1 z.2 w.1 w.2 := by
  rw [p3aq_phase_chord_exact,hu,mul_one]

def p3arLineProject (A B : V) : V := C (h A B) A

theorem p3ar_line_project_read (A : V) (hu : E A A = 𝟙) (B : V) :
    h A (p3arLineProject o b x ρ A B) = h A B := p3ar_line_read o b x ρ A hu (h A B)

theorem p3ar_line_project_idempotent (A : V) (hu : E A A = 𝟙) (B : V) :
    p3arLineProject o b x ρ A (p3arLineProject o b x ρ A B) = p3arLineProject o b x ρ A B := by
  unfold p3arLineProject
  rw [p3ar_line_read o b x ρ A hu]

theorem p3ar_line_residual_read (A : V) (hu : E A A = 𝟙) (B : V) :
    h A (A₊ B (A₋ (p3arLineProject o b x ρ A B))) = (𝟘,𝟘) := by
  have he := p3ar_line_project_read o b x ρ A hu B
  apply Prod.ext
  · change E A (A₊ B (A₋ (p3arLineProject o b x ρ A B))) = 𝟘
    rw [p3h_pair_E_add_right,p3z_pair_neg_right,show E A (p3arLineProject o b x ρ A B) = E A B from congrArg Prod.fst he,add_neg_cancel]
  · change E (J A) (A₊ B (A₋ (p3arLineProject o b x ρ A B))) = 𝟘
    rw [p3h_pair_E_add_right,p3z_pair_neg_right,show E (J A) (p3arLineProject o b x ρ A B) = E (J A) B from congrArg Prod.snd he,add_neg_cancel]

theorem p3ar_line_residual_orthogonal (A : V) (hu : E A A = 𝟙) (B : V) (z : r173RotationCoord) :
    E (C z A) (A₊ B (A₋ (p3arLineProject o b x ρ A B))) = 𝟘 := by
  have he := p3aq_hermitian_phase_left o b x ρ z A (A₊ B (A₋ (p3arLineProject o b x ρ A B)))
  rw [p3ar_line_residual_read o b x ρ A hu B] at he
  have hf := congrArg Prod.fst he
  change E (C z A) (A₊ B (A₋ (p3arLineProject o b x ρ A B))) = (r173RotationInv z).1*𝟘 + -((r173RotationInv z).2*𝟘) at hf
  rw [mul_zero,mul_zero,neg_zero,add_zero] at hf
  exact hf

theorem p3ar_line_energy_split (A : V) (hu : E A A = 𝟙) (B : V) :
    r173RotationNorm (h A B) + E (A₊ B (A₋ (p3arLineProject o b x ρ A B))) (A₊ B (A₋ (p3arLineProject o b x ρ A B))) = E B B := by
  let Q := p3arLineProject o b x ρ A B
  let D := A₊ B (A₋ Q)
  have he : A₊ Q D = B := by
    change A₊ Q (A₊ B (A₋ Q)) = B
    rw [← p3h_pair_add_assoc,p3h_pair_add_comm o b x ρ Q B,p3h_pair_add_assoc,p3h_pair_add_neg_cancel,p3h_pair_add_zero]
  have ho : E Q D = 𝟘 := p3ar_line_residual_orthogonal o b x ρ A hu B (h A B)
  have hs := p3ak_orthogonal_energy_add o b x ρ Q D ho
  rw [he] at hs
  have hq : E Q Q = r173RotationNorm (h A B) := by
    change E (C (h A B) A) (C (h A B) A) = _
    rw [p3i_complex_action_energy,hu,mul_one]
  rw [hq] at hs
  exact hs.symm

theorem p3ar_line_overlap_le_one (A : V) (hu : E A A = 𝟙) (B : V) (hv : E B B = 𝟙) :
    r173RotationNorm (h A B) ≤ 𝟙 := by
  have he := p3ar_line_energy_split o b x ρ A hu B
  have hn := p3h_pair_E_nonneg o b x ρ (A₊ B (A₋ (p3arLineProject o b x ρ A B)))
  have hb := TreeR.add_le_add_left (r173RotationNorm (h A B)) hn
  rw [add_zero,he,hv] at hb
  exact hb

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ar_line_read
#print axioms LocalStar.Rootless.p3ar_line_injective
#print axioms LocalStar.Rootless.p3arComplexLine
#print axioms LocalStar.Rootless.p3arLineEncode
#print axioms LocalStar.Rootless.p3arLineDecode
#print axioms LocalStar.Rootless.p3ar_line_decode_encode
#print axioms LocalStar.Rootless.p3ar_line_encode_decode
#print axioms LocalStar.Rootless.p3ar_line_chord
#print axioms LocalStar.Rootless.p3arLineProject
#print axioms LocalStar.Rootless.p3ar_line_project_read
#print axioms LocalStar.Rootless.p3ar_line_project_idempotent
#print axioms LocalStar.Rootless.p3ar_line_residual_read
#print axioms LocalStar.Rootless.p3ar_line_residual_orthogonal
#print axioms LocalStar.Rootless.p3ar_line_energy_split
#print axioms LocalStar.Rootless.p3ar_line_overlap_le_one
