import Rootless_Global.G602HaarActualPrefixKernel

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem r181Prefix_bound {q : TreeN} (a b : Word (Child q)) :
    TreeN.PathLE (r165CommonPrefixDepth a b) (Word.depth a) := by
  induction a generalizing b with
  | nil => exact TreeN.zero_le _
  | cons x a ih =>
    cases b with
    | nil => exact TreeN.zero_le _
    | cons y b =>
      by_cases h : x::a = y::b
      · rw [← h,r165CommonPrefixDepth_self]
        exact TreeN.le_refl _
      · rw [r165CommonPrefixDepth_step x y a b h]
        exact TreeN.le_trans (ih b) (TreeN.le_of_lt (TreeN.lt_succ_self _))

theorem r181Prefix_symm {q : TreeN} (a b : Word (Child q)) :
    r165CommonPrefixDepth a b = r165CommonPrefixDepth b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      by_cases h : x::a = y::b
      · rw [h]
      · rw [r165CommonPrefixDepth_step x y a b h,r165CommonPrefixDepth_step y x b a (fun e => h e.symm)]
        exact ih b

theorem r181Prefix_threshold_trans {q : TreeN} (k : TreeN) (a b c : Word (Child q))
    (hab : TreeN.PathLE k (r165CommonPrefixDepth a b))
    (hbc : TreeN.PathLE k (r165CommonPrefixDepth b c)) :
    TreeN.PathLE k (r165CommonPrefixDepth a c) := by
  induction a generalizing b c with
  | nil => exact hab
  | cons x a ih =>
    cases b with
    | nil => exact TreeN.le_trans hab (TreeN.zero_le _)
    | cons y b =>
      cases c with
      | nil => exact hbc
      | cons z c =>
        by_cases h1 : x::a = y::b
        · rw [h1]
          exact hbc
        by_cases h2 : y::b = z::c
        · rw [← h2]
          exact hab
        by_cases h3 : x::a = z::c
        · rw [← h3,r165CommonPrefixDepth_self]
          exact TreeN.le_trans hab (r181Prefix_bound (x::a) (y::b))
        rw [r165CommonPrefixDepth_step x y a b h1] at hab
        rw [r165CommonPrefixDepth_step y z b c h2] at hbc
        rw [r165CommonPrefixDepth_step x z a c h3]
        exact ih b c hab hbc

theorem r181CylinderWeight_decreasing (q n : TreeN) (hq : (𝟙 : QStar) < natCast q) :
    omegaSectorCylinderWeight q (TreeN.succ n) < omegaSectorCylinderWeight q n := by
  have hp : (𝟘 : QStar) < natCast q := lt_trans zero_lt_one hq
  unfold omegaSectorCylinderWeight
  change inv (natCast q*omegaWordLevelCount q n) < inv (omegaWordLevelCount q n)
  apply inv_lt_inv (omegaCylinderLevelCount_pos q n hp)
  apply lt_of_le_of_ne
  · have h := mul_le_mul_of_nonneg_right (le_of_lt (omegaCylinderLevelCount_pos q n hp)) (le_of_lt hq)
    rw [one_mul] at h
    exact h
  · intro h
    have he : omegaWordLevelCount q n * (𝟙 : QStar) = omegaWordLevelCount q n * natCast q := by
      rw [mul_one,mul_comm (omegaWordLevelCount q n) (natCast q)]
      exact h
    exact ne_of_lt hq (TField.mul_left_cancel' (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hp)) he)

theorem r181CylinderWeight_add_le (q m k : TreeN) (hq : (𝟙 : QStar) < natCast q) :
    omegaSectorCylinderWeight q (m+k) ≤ omegaSectorCylinderWeight q m := by
  induction k with
  | nil =>
    show omegaSectorCylinderWeight q (m + TreeN.zero) ≤ _
    rw [TreeN.add_zero]; exact le_refl _
  | cons x k ih =>
    cases x
    show omegaSectorCylinderWeight q (m + TreeN.succ k) ≤ _
    rw [TreeN.add_succ]
    exact le_trans (le_of_lt (r181CylinderWeight_decreasing q (m+k) hq)) ih

theorem r181CylinderWeight_antitone (q m n : TreeN) (hq : (𝟙 : QStar) < natCast q)
    (h : TreeN.PathLE m n) : omegaSectorCylinderWeight q n ≤ omegaSectorCylinderWeight q m := by
  obtain ⟨k,hk⟩ := TreeN.exists_of_le h
  rw [hk]
  exact r181CylinderWeight_add_le q m k hq

def r181CylinderDistance {q : TreeN} (a b : Word (Child q)) : QStar :=
  if a = b then 𝟘 else omegaSectorCylinderWeight q (r165CommonPrefixDepth a b)

theorem r181CylinderDistance_symm {q : TreeN} (a b : Word (Child q)) :
    r181CylinderDistance a b = r181CylinderDistance b a := by
  unfold r181CylinderDistance
  by_cases h : a = b
  · subst b
    rfl
  · rw [ite_eq_right h,ite_eq_right (fun e => h e.symm),r181Prefix_symm a b]

theorem r181CylinderDistance_zero_iff {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) :
    r181CylinderDistance a b = 𝟘 ↔ a=b := by
  constructor
  · intro h
    by_cases he : a=b
    · exact he
    · unfold r181CylinderDistance at h
      rw [ite_eq_right he] at h
      exact False.elim (ne_zero_of_pos (omegaSectorCylinderWeight_pos q hq _) h)
  · intro h
    unfold r181CylinderDistance
    rw [ite_eq_left h]

theorem r181CylinderDistance_nonneg {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) :
    𝟘 ≤ r181CylinderDistance a b := by
  unfold r181CylinderDistance
  by_cases h : a=b
  · rw [ite_eq_left h]
    exact le_refl _
  · rw [ite_eq_right h]
    exact omegaSectorCylinderWeight_nonneg q hq _

theorem r181CylinderDistance_strong_triangle {q : TreeN} (hq : (𝟙 : QStar) < natCast q)
    (a b c : Word (Child q)) :
    r181CylinderDistance a c ≤ r181CylinderDistance a b ∨
      r181CylinderDistance a c ≤ r181CylinderDistance b c := by
  by_cases hab : a=b
  · rw [hab]
    exact Or.inr (le_refl _)
  by_cases hbc : b=c
  · rw [← hbc]
    exact Or.inl (le_refl _)
  by_cases hac : a=c
  · left
    rw [(r181CylinderDistance_zero_iff (lt_trans zero_lt_one hq) a c).mpr hac]
    exact r181CylinderDistance_nonneg (lt_trans zero_lt_one hq) a b
  unfold r181CylinderDistance
  rw [ite_eq_right hab,ite_eq_right hbc,ite_eq_right hac]
  cases TreeN.le_or_lt (r165CommonPrefixDepth a b) (r165CommonPrefixDepth b c) with
  | inl h =>
    exact Or.inl (r181CylinderWeight_antitone q _ _ hq
      (r181Prefix_threshold_trans _ a b c (TreeN.le_refl _) h))
  | inr h =>
    exact Or.inr (r181CylinderWeight_antitone q _ _ hq
      (r181Prefix_threshold_trans _ a b c (TreeN.le_of_lt h) (TreeN.le_refl _)))

end Rootless
end LocalStar
