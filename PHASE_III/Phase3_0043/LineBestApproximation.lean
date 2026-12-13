import Phase3_0042.ComplexLine
import Phase3_0043.PairTopology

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
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "P" => p3arLineProject o b x ρ

theorem p3as_difference_energy (A B : V) : δ (R A) (R B) = E (A₊ A (A₋ B)) (A₊ A (A₋ B)) := by
  unfold r73HaarSqDist p3hPairE omegaHaarCompletion_difference
  rw [p3h_pair_realize_add,p3h_pair_realize_neg,omegaHaarCompletion_pair_self]

theorem p3as_line_error_split (A B : V) (hu : E A A = 𝟙) (z : r173RotationCoord) :
    δ (R B) (R (C z A)) = δ (R B) (R (P A B)) + p3adChord (h A B).1 (h A B).2 z.1 z.2 := by
  let Q := P A B
  let D := A₊ B (A₋ Q)
  let W := A₊ Q (A₋ (C z A))
  have he : A₊ B (A₋ (C z A)) = A₊ W D := by
    apply p3h_pair_coefficient_ext o b x ρ
    intro i
    change c (A₊ B (A₋ (C z A))) i = c (A₊ (A₊ Q (A₋ (C z A))) (A₊ B (A₋ Q))) i
    simp only [p3i_coeff_add,p3i_coeff_neg]
    calc
      _ = ((c Q i + -c Q i) + (-c (C z A) i + c B i)) := by rw [add_neg_cancel,zero_add,add_comm]
      _ = _ := by rw [CSR.add_add_add_comm (c Q i) (-c Q i) (-c (C z A) i) (c B i),add_comm (-c Q i) (c B i)]
  have hw : W = C ((h A B).1+ -z.1,(h A B).2+ -z.2) A := p3aq_phase_parameter_difference o b x ρ (h A B) z A
  have ho : E W D = 𝟘 := by
    rw [hw]
    exact p3ar_line_residual_orthogonal o b x ρ A hu B _
  calc
    _ = E (A₊ W D) (A₊ W D) := by rw [p3as_difference_energy,he]
    _ = E W W + E D D := p3ak_orthogonal_energy_add o b x ρ W D ho
    _ = δ (R B) (R Q) + p3adChord (h A B).1 (h A B).2 z.1 z.2 := by
      change E (A₊ Q (A₋ (C z A))) (A₊ Q (A₋ (C z A))) + E (A₊ B (A₋ Q)) (A₊ B (A₋ Q)) = _
      rw [add_comm,← p3as_difference_energy o b x ρ B Q,← p3as_difference_energy o b x ρ Q (C z A)]
      exact congrArg (fun t : TreeR QStar => δ (R B) (R Q)+t) (p3ar_line_chord o b x ρ A hu (h A B) z)

theorem p3as_line_best (A B : V) (hu : E A A = 𝟙) (z : r173RotationCoord) :
    δ (R B) (R (P A B)) ≤ δ (R B) (R (C z A)) := by
  rw [p3as_line_error_split o b x ρ A B hu z]
  have hn := r73_sqDist_nonneg o (R (P A B)) (R (C z A))
  change 𝟘 ≤ δ (R (C (h A B) A)) (R (C z A)) at hn
  rw [p3ar_line_chord o b x ρ A hu] at hn
  have ht := TreeR.add_le_add_left (δ (R B) (R (P A B))) hn
  rw [add_zero] at ht
  exact ht

theorem p3as_line_best_unique (A B : V) (hu : E A A = 𝟙) (z : r173RotationCoord) :
    δ (R B) (R (C z A)) = δ (R B) (R (P A B)) ↔ z = h A B := by
  constructor
  · intro he
    rw [p3as_line_error_split o b x ρ A B hu z] at he
    have hz := CRing.add_left_cancel (he.trans (add_zero _).symm)
    have hd := p3ar_line_chord o b x ρ A hu (h A B) z
    rw [hz,← r86C_haarDist_square] at hd
    have hzero := (omegaReal_square_eq_zero_iff _).1 hd
    have hv := (p3as_dist_zero_iff o b x ρ (C (h A B) A) (C z A)).1 hzero
    exact (p3ar_line_injective o b x ρ A hu (h A B) z hv).symm
  · intro he
    rw [he] <;> rfl

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3as_difference_energy
#print axioms LocalStar.Rootless.p3as_line_error_split
#print axioms LocalStar.Rootless.p3as_line_best
#print axioms LocalStar.Rootless.p3as_line_best_unique
