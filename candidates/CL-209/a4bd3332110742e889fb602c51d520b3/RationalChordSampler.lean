import Phase3_0199.GenesisFoilAdjacentTransport
import TreeAnalysis.DyadicPrecision

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RationalChordSampler
open Energy FTree Ground
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "F" => TreeR QStar

def sq (j : TreeN) : Q := natCast j * natCast j

def squareFloorWithin (x : Q) : TreeN → TreeN
  | [] => o
  | _::j => if sq (s j) ≤ x then s j else squareFloorWithin x j

theorem squareFloorWithin_spec (x : Q) (j : TreeN) (hx : 𝟘 ≤ x)
    (hj : x < sq (s j)) :
    sq (squareFloorWithin x j) ≤ x ∧ x < sq (s (squareFloorWithin x j)) := by
  induction j with
  | nil => exact ⟨hx,hj⟩
  | cons c j ih =>
      cases c
      change sq (squareFloorWithin x (s j)) ≤ x ∧ x < sq (s (squareFloorWithin x (s j)))
      have he : squareFloorWithin x (s j) =
          (if sq (s j) ≤ x then s j else squareFloorWithin x j) := rfl
      rw [he]
      by_cases h : sq (s j) ≤ x
      · rw [ite_eq_left h]
        exact ⟨h,hj⟩
      · rw [ite_eq_right h]
        exact ih h

def squareFloor (x : Q) : TreeN := squareFloorWithin x (TOField.archBound x)

theorem squareFloor_spec (x : Q) (hx : 𝟘 ≤ x) :
    sq (squareFloor x) ≤ x ∧ x < sq (s (squareFloor x)) := by
  let j := TOField.archBound x
  have hn : (𝟘 : Q) ≤ natCast j := TOField.natCast_nonneg j
  have h₀ : (𝟙 : Q) ≤ natCast (s j) := TOField.le_add_of_nonneg_right hn
  have h₁ := TOField.natCast_lt (K := Q) (TreeN.lt_succ_self j)
  have h₂ := TOField.mul_le_mul_of_nonneg_left (TOField.natCast_nonneg (s j)) h₀
  rw [mul_one] at h₂
  exact squareFloorWithin_spec x j hx
    (TOField.lt_of_le_of_lt (TOField.le_archBound x) (TOField.lt_of_lt_of_le h₁ h₂))

theorem sq_mono {j k : TreeN} (h : TreeN.PathLE j k) : sq j ≤ sq k :=
  TOField.mul_le_mul (TOField.natCast_nonneg j) (TOField.natCast_le h)
    (TOField.natCast_nonneg j) (TOField.natCast_le h)

theorem squareFloor_unique (x : Q) (hx : 𝟘 ≤ x) (j : TreeN)
    (h₀ : sq j ≤ x) (h₁ : x < sq (s j)) : squareFloor x = j := by
  have h := squareFloor_spec x hx
  rcases TreeN.lt_or_eq_or_gt (squareFloor x) j with hl | he | hg
  · exact False.elim (h.2 (TOField.le_trans (sq_mono (TreeN.succ_le_of_lt hl)) h₀))
  · exact he
  · exact False.elim (h₁ (TOField.le_trans (sq_mono (TreeN.succ_le_of_lt hg)) h.1))

def four : Q := (𝟙+𝟙)+(𝟙+𝟙)

def chordSq (b : TreeN) : Q := (four*four) * ffAngleEnergyQ (ffGapAdjacent b)

def chord (b : TreeN) : F := ofQ four * r84C_sqrtR (ofQ (ffAngleEnergyQ (ffGapAdjacent b)))

private theorem four_pos : 𝟘 < four := by
  have h : (𝟘 : Q) < 𝟙+𝟙 := TOField.lt_of_lt_of_le TOField.zero_lt_one
    (TOField.le_add_of_nonneg_right TOField.zero_le_one)
  exact TOField.lt_of_lt_of_le h (TOField.le_add_of_nonneg_right (TOField.le_of_lt h))

theorem chordSq_pos (b : TreeN) : 𝟘 < chordSq b :=
  TOField.mul_pos (TOField.mul_pos four_pos four_pos)
    (ff_foil_adjacent_defect_pos b ⟨o,TreeN.zero_lt_succ _⟩)

theorem chord_square (b : TreeN) : chord b * chord b = ofQ (chordSq b) := by
  have hp := ff_foil_adjacent_defect_pos b ⟨o,TreeN.zero_lt_succ _⟩
  unfold chord chordSq
  rw [← r84C_idP, r84C_sqrtR_square _ (ofQ_le_ofQ (TOField.le_of_lt hp)),
    ← ofQ_mul, ← ofQ_mul]

def sampleCount (b : TreeN) (t : Q) : TreeN := squareFloor ((t*t)*inv (chordSq b))

theorem sample_square_certificate (b : TreeN) (t : Q) (ht : 𝟘 ≤ t) :
    sq (sampleCount b t) * chordSq b ≤ t*t ∧
      t*t < sq (s (sampleCount b t)) * chordSq b := by
  have hb := chordSq_pos b
  have hn := (TOField.ne_of_lt hb).symm
  have h₀ := TOField.mul_nonneg (TOField.mul_nonneg ht ht) (TOField.le_of_lt (TOField.inv_pos hb))
  obtain ⟨hl,hu⟩ := squareFloor_spec ((t*t)*inv (chordSq b)) h₀
  have hl' := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hb) hl
  have hu' := TOField.mul_lt_mul_of_pos_left hb hu
  rw [mul_assoc (t*t),inv_mul_cancel' hn,mul_one] at hl'
  rw [mul_comm (chordSq b) ((t*t)*inv (chordSq b)), mul_assoc (t*t), inv_mul_cancel' hn,mul_one,
    mul_comm (chordSq b)] at hu'
  exact ⟨hl',hu'⟩

theorem sample_until_not_next (b : TreeN) (t : Q) (ht : 𝟘 ≤ t) :
    ofQ (natCast (sampleCount b t)) * chord b ≤ ofQ t ∧
      ¬ ofQ (natCast (s (sampleCount b t))) * chord b ≤ ofQ t := by
  have hd : (𝟘 : F) ≤ chord b := by
    unfold chord
    exact r84C_mul_nonneg (ofQ_le_ofQ (TOField.le_of_lt four_pos)) (r84C_sqrtR_nonneg _)
  have htR : (𝟘 : F) ≤ ofQ t := ofQ_le_ofQ ht
  have sqRead (j : TreeN) :
      (ofQ (natCast j) * chord b)*(ofQ (natCast j) * chord b) = ofQ (sq j * chordSq b) := by
    rw [← r84C_idP, chord_square, ← ofQ_mul, ← ofQ_mul]
    rfl
  obtain ⟨hl,hu⟩ := sample_square_certificate b t ht
  constructor
  · apply r67C_le_of_sq_le _ _ htR
    rw [sqRead,← ofQ_mul]
    exact ofQ_le_ofQ hl
  · intro hn
    let d := ofQ (natCast (s (sampleCount b t))) * chord b
    change d ≤ ofQ t at hn
    have hz : (𝟘 : F) ≤ d := r84C_mul_nonneg (ofQ_le_ofQ (TOField.natCast_nonneg _)) hd
    have h₀ := TreeR.mul_le_mul_of_nonneg_left hz hn
    have h₁ := TreeR.mul_le_mul_of_nonneg_left htR hn
    rw [mul_comm (ofQ t) d] at h₁
    have hh := TreeR.le_trans h₀ h₁
    change (ofQ (natCast (s (sampleCount b t))) * chord b) *
      (ofQ (natCast (s (sampleCount b t))) * chord b) ≤ ofQ t * ofQ t at hh
    rw [sqRead,← ofQ_mul] at hh
    exact hu (le_of_ofQ_le hh)

theorem squareFloor_mono (x y : Q) (hx : 𝟘 ≤ x) (hxy : x ≤ y) :
    TreeN.PathLE (squareFloor x) (squareFloor y) := by
  rcases TreeN.le_or_lt (squareFloor x) (squareFloor y) with h | h
  · exact h
  · have hl := sq_mono (TreeN.succ_le_of_lt h)
    have h₀ := (squareFloor_spec x hx).1
    have hu := (squareFloor_spec y (TOField.le_trans hx hxy)).2
    exact False.elim (hu (TOField.le_trans hl (TOField.le_trans h₀ hxy)))

theorem sample_mono (b : TreeN) (t u : Q) (ht : 𝟘 ≤ t) (htu : t ≤ u) :
    TreeN.PathLE (sampleCount b t) (sampleCount b u) := by
  have hb := TOField.le_of_lt (TOField.inv_pos (chordSq_pos b))
  exact squareFloor_mono _ _ (TOField.mul_nonneg (TOField.mul_nonneg ht ht) hb)
    (TOField.mul_le_mul_of_nonneg_right hb (TOField.mul_le_mul ht htu ht htu))

theorem sample_exact_grid (b j : TreeN) (t : Q)
    (he : t*t = sq j * chordSq b) : sampleCount b t = j := by
  unfold sampleCount
  rw [he, mul_assoc (sq j), mul_inv_cancel' (TOField.ne_of_lt (chordSq_pos b)).symm, mul_one]
  have h₁ := TOField.natCast_lt (K := Q) (TreeN.lt_succ_self j)
  have h₂ := TOField.mul_le_mul_of_nonneg_left (TOField.natCast_nonneg j) (TOField.le_of_lt h₁)
  have h₃ := TOField.mul_lt_mul_of_pos_left (TOField.natCast_pos (K := Q) (TreeN.zero_lt_succ j)) h₁
  rw [mul_comm (natCast (s j) : Q) (natCast j)] at h₃
  exact squareFloor_unique _ (TOField.mul_nonneg (TOField.natCast_nonneg j) (TOField.natCast_nonneg j)) _
    (TOField.le_refl _) (TOField.lt_of_le_of_lt h₂ h₃)
end LocalStar.Rootless.RationalChordSampler
#print axioms LocalStar.Rootless.RationalChordSampler.squareFloorWithin_spec
#print axioms LocalStar.Rootless.RationalChordSampler.squareFloor_spec
#print axioms LocalStar.Rootless.RationalChordSampler.sq_mono
#print axioms LocalStar.Rootless.RationalChordSampler.squareFloor_unique
#print axioms LocalStar.Rootless.RationalChordSampler.chordSq_pos
#print axioms LocalStar.Rootless.RationalChordSampler.chord_square
#print axioms LocalStar.Rootless.RationalChordSampler.sample_square_certificate
#print axioms LocalStar.Rootless.RationalChordSampler.sample_until_not_next
#print axioms LocalStar.Rootless.RationalChordSampler.squareFloor_mono
#print axioms LocalStar.Rootless.RationalChordSampler.sample_mono
#print axioms LocalStar.Rootless.RationalChordSampler.sample_exact_grid
