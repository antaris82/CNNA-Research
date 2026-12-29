import CutOperator

open CSR CRing TField TOField LocalStar ListOps FinSum

namespace LocalStar.Rootless.AdaptiveHS

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true

variable {b : TreeN} {w : Word (Child (succ b))}

def scale (d : TreeN) : QStar := inv (C d) * inv (C d)
def factor (d : TreeN) : QStar := scale d * C (succ d)

theorem factor_nonneg (d : TreeN) : 𝟘 ≤ factor d :=
    mul_nonneg (LocalStar.mul_self_nonneg _) (le_of_lt (natCast_pos (TreeN.zero_lt_succ d)))

theorem factor_pos (hb : TreeN.PathLT TreeN.zero b) : 𝟘 < factor b :=
    mul_pos (mul_pos (inv_pos (natCast_pos hb)) (inv_pos (natCast_pos hb)))
        (natCast_pos (TreeN.zero_lt_succ b))

theorem child_square (u : Word (Child (succ b))) :
    C (succ b) * sumC (succ b) (fun c => p3crCellSquare (c::u)) = p3crCellSquare u := by
    let m := W (succ b) (succ (Word.depth u))
    change C (succ b) * sumC (succ b) (fun _ => m*m) = _
    rw [LocalStar.sumC_const, ← mul_assoc, mul_mul_mul_comm]
    unfold p3crCellSquare
    rw [omegaSectorCylinderWeight_step _ (natCast_pos (TreeN.zero_lt_succ b))]

theorem child_le (u : Word (Child (succ b))) :
    sumC (succ b) (fun c => p3crCellSquare (c::u)) ≤ p3crCellSquare u := by
    let z := sumC (succ b) (fun c => p3crCellSquare (c::u))
    have hz : 𝟘 ≤ z := LocalStar.sumC_nonneg _ _ (fun _ => LocalStar.mul_self_nonneg _)
    rw [← child_square u]
    change z ≤ ((𝟙 : QStar) + C b) * z
    rw [right_distrib, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (natCast_nonneg b) hz)

theorem collision_bounds (t : OmegaCylinderDatum (succ b) w) :
    𝟘 ≤ p3crAdaptiveCollision t ∧ p3crAdaptiveCollision t ≤ p3crCellSquare w := by
    induction t with
    | atom u a => exact ⟨LocalStar.mul_self_nonneg _, TOField.le_refl _⟩
    | split u f ih =>
        change 𝟘 ≤ sumC (succ b) (fun c => p3crAdaptiveCollision (f c)) ∧
            sumC (succ b) (fun c => p3crAdaptiveCollision (f c)) ≤ _
        exact ⟨LocalStar.sumC_nonneg _ _ (fun c => (ih c).1),
            TOField.le_trans (LocalStar.sumC_le _ (fun c => (ih c).2)) (child_le u)⟩

theorem atom_columns (hb : TreeN.PathLT TreeN.zero b) (a : QStar) :
    columnSum (residual (.atom w a) []) = scale b * (C b * p3crCellSquare w) := by
    rw [scalar_columns _ _ (atom_action a)]
    unfold omegaHaarEnergyRate
    rw [r181Arity_difference, inv_mul_distrib (ne_zero_of_pos (natCast_pos hb))
        (ne_zero_of_pos (omegaCylinderLevelCount_pos _ _ (natCast_pos (TreeN.zero_lt_succ b)))),
        mul_mul_mul_comm, mul_left_comm]
    rfl

theorem one_step (hb : TreeN.PathLT TreeN.zero b) (t : OmegaCylinderDatum (succ b) w) :
    columnSum (residual t []) + factor b *
        sumC (succ b) (fun c => p3crAdaptiveCollision (descend t c)) =
        factor b * p3crAdaptiveCollision t := by
    cases t with
    | split w f =>
        rw [split_columns, zero_add]
        rfl
    | atom w a =>
        rw [atom_columns hb]
        change scale b * (C b * p3crCellSquare w) + (scale b * C (succ b)) *
            sumC (succ b) (fun c => p3crCellSquare (c::w)) =
            (scale b * C (succ b)) * p3crCellSquare w
        rw [mul_assoc (scale b) (C (succ b)), child_square, ← left_distrib,
            mul_assoc (scale b) (C (succ b))]
        change scale b * _ = scale b * (((𝟙 : QStar) + C b) * p3crCellSquare w)
        rw [right_distrib, one_mul, add_comm]

def frontier : TreeN → {w : Word (Child (succ b))} → OmegaCylinderDatum (succ b) w → QStar
    | [], _, t => p3crAdaptiveCollision t
    | _::n, _, t => sumC (succ b) (fun c => frontier n (descend t c))

theorem balance (hb : TreeN.PathLT TreeN.zero b) (n : TreeN)
    (t : OmegaCylinderDatum (succ b) w) :
    sectionSum n (residual t) + factor b * frontier n t =
        factor b * p3crAdaptiveCollision t := by
    induction n generalizing w with
    | nil =>
        change (𝟘 : QStar) + _ = _
        rw [zero_add]
        rfl
    | cons a n ih =>
        cases a
        change sectionSum (succ n) (residual t) + factor b * frontier (UnitChild.only :: n) t = _
        rw [section_step, frontier, add_assoc, ← sumC_mul_left, ← sumC_add,
            sumC_congr (fun c => ih (descend t c)), sumC_mul_left]
        exact one_step hb t

theorem frontier_bounds (n : TreeN) (t : OmegaCylinderDatum (succ b) w) :
    𝟘 ≤ frontier n t ∧ frontier n t ≤ W (succ b) n * p3crCellSquare w := by
    induction n generalizing w with
    | nil =>
        change 𝟘 ≤ p3crAdaptiveCollision t ∧
            p3crAdaptiveCollision t ≤ inv (𝟙 : QStar) * p3crCellSquare w
        rw [inv_one, one_mul]
        exact collision_bounds t
    | cons a n ih =>
        cases a
        let q := succ b
        rw [frontier]
        refine ⟨LocalStar.sumC_nonneg _ _ (fun c => (ih (descend t c)).1), ?_⟩
        refine TOField.le_trans (LocalStar.sumC_le _
            (g := fun c => W q n * p3crCellSquare (c::w)) (fun c => (ih (descend t c)).2)) ?_
        rw [sumC_mul_left, ← omegaSectorCylinderWeight_step q (natCast_pos (TreeN.zero_lt_succ b)) n,
            mul_comm (C q), mul_assoc, child_square]
        exact TOField.le_refl _

end LocalStar.Rootless.AdaptiveHS
