import BirthClock

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FirstBirth

local notation "F" => TreeR QStar

theorem positive_alias_outside (p θ k : F) (hp : 𝟘 < p)
    (ht : 𝟘 < θ) (hk : 𝟙 ≤ k) :
    p < θ+(p+p)*k := by
  have hpp := TreeR.add_lt_add_right p hp
  rw [zero_add] at hpp
  have hm := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_of_lt (TreeR.lt_trans hp hpp)) hk
  rw [mul_one] at hm
  have hθ := TreeR.add_lt_add_right (p+p) ht
  rw [zero_add] at hθ
  exact TreeR.lt_of_lt_of_le (TreeR.lt_trans hpp hθ)
    (TreeR.add_le_add_left θ hm)

theorem negative_alias_outside (p θ k : F) (hp : 𝟘 < p)
    (ht : θ < p) (hk : k ≤ -𝟙) :
    θ+(p+p)*k < -p := by
  have hpp := TreeR.add_lt_add_right p hp
  rw [zero_add] at hpp
  have hm := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_of_lt (TreeR.lt_trans hp hpp)) hk
  rw [mul_neg,mul_one] at hm
  have hθ := TreeR.add_lt_add_right (-(p+p)) ht
  have he : p + -(p+p) = -p := by
    rw [neg_add,← add_assoc,add_neg_cancel,zero_add]
  rw [he] at hθ
  exact TreeR.lt_of_le_of_lt (TreeR.add_le_add_left θ hm) hθ

theorem alias_principal_unique (p θ k : F) (hp : 𝟘 < p) (ht : 𝟘 < θ)
    (htp : θ < p) (hk : k = 𝟘 ∨ k ≤ -𝟙 ∨ 𝟙 ≤ k)
    (hlo : -p < θ+(p+p)*k) (hhi : θ+(p+p)*k < p) : k = 𝟘 := by
  rcases hk with h | h | h
  · exact h
  · exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hlo
      (negative_alias_outside p θ k hp htp h)))
  · exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hhi
      (positive_alias_outside p θ k hp ht h)))

theorem bounded_alias_unique (p θ k ω d M : F) (hp : 𝟘 < p)
    (ht : 𝟘 < θ) (htp : θ < p) (hd : 𝟘 < d)
    (hk : k = 𝟘 ∨ k ≤ -𝟙 ∨ 𝟙 ≤ k)
    (hω₁ : -M ≤ ω) (hω₂ : ω ≤ M) (hMd : M*d < p)
    (hphase : ω*d = θ+(p+p)*k) : k = 𝟘 := by
  have hupper := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) hω₂
  rw [mul_comm d ω,mul_comm d M] at hupper
  have hhi := TreeR.lt_of_le_of_lt hupper hMd
  have hlo := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) hω₁
  rw [mul_comm d (-M),mul_comm d ω,neg_mul] at hlo
  have hn := TreeR.add_lt_add_right (-p) hMd
  rw [add_neg_cancel] at hn
  have hnn := TreeR.add_lt_add_right (-(M*d)) hn
  rw [zero_add,add_comm (M*d) (-p),add_assoc,add_neg_cancel,add_zero] at hnn
  have hin := TreeR.lt_of_lt_of_le hnn hlo
  rw [hphase] at hhi hin
  exact alias_principal_unique p θ k hp ht htp hk hin hhi

def signedBranch (positive : Bool) (m : TreeN) : F :=
  if positive then ofQ (natCast m) else -ofQ (natCast m)

theorem signed_branch_gap (positive : Bool) (m : TreeN) :
    signedBranch positive m = 𝟘 ∨ signedBranch positive m ≤ -𝟙 ∨
      𝟙 ≤ signedBranch positive m := by
  cases m with
  | nil =>
    left
    cases positive <;> simp only [signedBranch,ite_true,ite_false,Bool.false_eq_true]
    · change -ofQ (𝟘 : QStar) = 𝟘
      rw [ofQ_zero,neg_zero]
    · exact ofQ_zero
  | cons l m =>
    cases l
    have hm : (𝟙 : F) ≤ ofQ (natCast (TreeN.succ m)) := by
      rw [← ofQ_one]
      apply ofQ_le_ofQ
      change (𝟙 : QStar) ≤ 𝟙 + natCast m
      have h := TOField.add_le_add_left (𝟙 : QStar) (natCast_nonneg m)
      rw [add_zero] at h
      exact h
    cases positive
    · exact Or.inr (Or.inl (TreeR.neg_le_neg hm))
    · exact Or.inr (Or.inr hm)

theorem signed_bounded_alias_unique (p θ ω d M : F) (positive : Bool) (m : TreeN)
    (hp : 𝟘 < p) (ht : 𝟘 < θ) (htp : θ < p) (hd : 𝟘 < d)
    (hω₁ : -M ≤ ω) (hω₂ : ω ≤ M) (hMd : M*d < p)
    (hphase : ω*d = θ+(p+p)*signedBranch positive m) :
    signedBranch positive m = 𝟘 :=
  bounded_alias_unique p θ (signedBranch positive m) ω d M hp ht htp hd
    (signed_branch_gap positive m) hω₁ hω₂ hMd hphase


end LocalStar.Rootless.FirstBirth
