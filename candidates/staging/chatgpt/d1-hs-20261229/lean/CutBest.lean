import CutLimit

open CSR CRing TField TOField LocalStar ListOps FinSum

namespace LocalStar.Rootless.AdaptiveHS

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true

variable {b : TreeN} {w : Word (Child (succ b))}

def splits : {u : Word (Child (succ b))} → OmegaCylinderDatum (succ b) u → QStar
    | _, .atom _ _ => 𝟘
    | _, .split _ f => 𝟙 + sumC (succ b) (fun c => splits (f c))

def leaves : {u : Word (Child (succ b))} → OmegaCylinderDatum (succ b) u → QStar
    | _, .atom _ _ => 𝟙
    | _, .split _ f => sumC (succ b) (fun c => leaves (f c))

theorem leaf_count (t : OmegaCylinderDatum (succ b) w) :
    leaves t = 𝟙 + C b * splits t := by
    induction t with
    | atom => rw [leaves, splits, mul_zero, add_zero]
    | split u f ih =>
        rw [leaves, splits, sumC_congr ih, sumC_add, sumC_one, sumC_mul_left,
            left_distrib, mul_one, ← add_assoc]
        rfl

def balanced (h : TreeN) : {u : Word (Child (succ b))} → OmegaCylinderDatum (succ b) u → Prop
    | _, .atom u _ => Word.depth u = h ∨ Word.depth u = succ h
    | _, .split _ f => ∀ c, balanced h (f c)

theorem weight_step (d n : TreeN) :
    W (succ d) (succ n) ≤ W (succ d) n := by
    have hq : (𝟘 : QStar) < C (succ d) := natCast_pos (TreeN.zero_lt_succ d)
    let p := W (succ d) (succ n)
    have h := le_add_of_nonneg_right (x := p)
        (mul_nonneg (natCast_nonneg d) (omegaSectorCylinderWeight_nonneg _ hq (succ n)))
    rw [← omegaSectorCylinderWeight_step (succ d) hq n]
    change p ≤ ((𝟙 : QStar) + C d) * p
    rw [right_distrib, one_mul]
    exact h

theorem weight_anti (d : TreeN) {m n : TreeN} (h : TreeN.PathLE m n) :
    W (succ d) n ≤ W (succ d) m := by
    obtain ⟨k,rfl⟩ := (TreeN.le_iff_exists_add m n).1 h
    clear h
    induction k with
    | nil =>
        change W (succ d) (m + TreeN.zero) ≤ _
        rw [TreeN.add_zero]
        exact TOField.le_refl _
    | cons a k ih =>
        cases a
        change W (succ d) (m + succ k) ≤ _
        rw [TreeN.add_succ]
        exact TOField.le_trans (weight_step d _) ih

theorem secant_gap (p u v : QStar) :
    (p + -u) * (p + -v) = p*p + u*v + -((u+v)*p) := by
    rw [right_distrib, left_distrib, left_distrib, mul_neg, neg_mul, neg_mul_neg,
        mul_comm p v, add_comm (-(u*p)), add_add_add_comm,
        right_distrib, neg_add, add_comm (-(v*p))]

theorem secant (q h n : TreeN) :
    let p := W (succ q) n
    let u := W (succ q) h
    let v := W (succ q) (succ h)
    (u+v)*p ≤ p*p + u*v := by
    intro p u v
    apply le_of_sub_nonneg
    rw [← secant_gap]
    rcases TreeN.le_or_lt n h with h₁ | h₂
    · have hpu : u ≤ p := weight_anti q h₁
      have hpv : v ≤ p := TOField.le_trans (weight_step q h) hpu
      exact mul_nonneg (sub_nonneg_of_le hpu) (sub_nonneg_of_le hpv)
    · have hpv : p ≤ v := weight_anti q (TreeN.succ_le_of_lt h₂)
      have hpu : p ≤ u := TOField.le_trans hpv (weight_step q h)
      have hm := mul_nonneg (sub_nonneg_of_le hpu) (sub_nonneg_of_le hpv)
      rw [← neg_mul_neg, neg_add, neg_neg, neg_add, neg_neg, add_comm (-p), add_comm (-p)]
      exact hm

theorem child_linear (u : Word (Child (succ b))) (a : QStar) :
    sumC (succ b) (fun c => a * W (succ b) (Word.depth (c::u))) =
        a * W (succ b) (Word.depth u) := by
    rw [sumC_mul_left]
    change a * sumC (succ b) (fun _ => W (succ b) (succ (Word.depth u))) = _
    rw [LocalStar.sumC_const, omegaSectorCylinderWeight_step _
        (natCast_pos (TreeN.zero_lt_succ b))]

theorem collision_lower (h : TreeN) (t : OmegaCylinderDatum (succ b) w) :
    let u := W (succ b) h
    let v := W (succ b) (succ h)
    (u+v) * W (succ b) (Word.depth w) ≤ p3crAdaptiveCollision t + leaves t * (u*v) := by
    intro u v
    induction t with
    | atom w a =>
        rw [leaves, one_mul]
        exact secant b h (Word.depth w)
    | split w f ih =>
        rw [← child_linear w (u+v), p3crAdaptiveCollision, leaves,
            ← LocalStar.sumC_mul_right, ← sumC_add]
        exact LocalStar.sumC_le _ ih

theorem balanced_exact (h : TreeN) (t : OmegaCylinderDatum (succ b) w) (ht : balanced h t) :
    let u := W (succ b) h
    let v := W (succ b) (succ h)
    p3crAdaptiveCollision t + leaves t * (u*v) = (u+v) * W (succ b) (Word.depth w) := by
    intro u v
    induction t with
    | atom w a =>
        rw [leaves, one_mul, p3crAdaptiveCollision, p3crCellSquare, right_distrib]
        rcases ht with hw | hw
        · rw [hw]
          exact congrArg (fun z => u*u + z) (mul_comm u v)
        · rw [hw]
          exact add_comm (v*v) (u*v)
    | split w f ih =>
        rw [← child_linear w (u+v), p3crAdaptiveCollision, leaves,
            ← LocalStar.sumC_mul_right, ← sumC_add]
        exact sumC_congr (fun c => ih c (ht c))

theorem collision_best (h : TreeN) (B T : OmegaCylinderDatum (succ b) w)
    (hB : balanced h B) (budget : splits B = splits T) :
    p3crAdaptiveCollision B ≤ p3crAdaptiveCollision T := by
    have he := balanced_exact h B hB
    have hl := collision_lower h T
    dsimp only at he hl
    rw [← he, leaf_count B, budget, ← leaf_count T] at hl
    exact le_of_add_le_add_right hl

theorem hs_best (hb : TreeN.PathLT TreeN.zero b) (h : TreeN)
    (B T : OmegaCylinderDatum (succ b) w) (hB : balanced h B) (budget : splits B = splits T) :
    ∃ x y, HasHSSquare (residual B) x ∧ HasHSSquare (residual T) y ∧ x ≤ y := by
    exact ⟨_, _, hs_identity hb B, hs_identity hb T,
        TreeR.ofQ_le_ofQ (mul_le_mul_of_nonneg_left (factor_nonneg b)
            (collision_best h B T hB budget))⟩

end LocalStar.Rootless.AdaptiveHS
