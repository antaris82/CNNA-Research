import Init

namespace PaperC

def Resonant (a b c : Nat) : Prop :=
    a * (b * c) = a * b + a * c + b * c

private theorem top (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : 0 < b * c) (h : Resonant a b c) : a ≤ 3 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
        a * (b*c) = a*b+a*c+b*c := h
        _ ≤ b*c+b*c+b*c :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hab hbc)
                (Nat.mul_le_mul_right c hab)) (Nat.le_refl _)
        _ = 3*(b*c) := by rw [Nat.succ_mul 2, Nat.two_mul]

private theorem atThree (b c : Nat) (hb : 3 ≤ b) (hbc : b ≤ c) (h : Resonant 3 b c) :
    b = 3 ∧ c = 3 := by
    unfold Resonant at h
    rw [Nat.succ_mul 2, Nat.two_mul] at h
    have e := Nat.add_right_cancel h
    have s := Nat.mul_le_mul_right c hb
    have t := Nat.mul_le_mul_left 3 hbc
    have q : b*c ≤ 3*b := Nat.le_of_add_le_add_right
        (e ▸ Nat.add_le_add (Nat.le_refl (3*b)) s : b*c+b*c ≤ 3*b+b*c)
    have r := Nat.le_trans q t
    have h₁ := Nat.eq_of_mul_eq_mul_right (Nat.lt_of_lt_of_le (by decide : 0 < 3)
        (Nat.le_trans hb hbc)) (Nat.le_antisymm r s)
    have h₂ := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (Nat.le_antisymm (Nat.le_trans s q) t)
    exact ⟨h₁,h₂.trans h₁⟩

private theorem atTwo (b c : Nat) (hb : 2 ≤ b) (hbc : b ≤ c) (h : Resonant 2 b c) :
    (b = 3 ∧ c = 6) ∨ (b = 4 ∧ c = 4) := by
    unfold Resonant at h
    rw [Nat.two_mul (b*c)] at h
    have e := Nat.add_right_cancel h
    have hc : 0 < c := Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hb hbc)
    have lim : b ≤ 4 := by
        apply Nat.le_of_mul_le_mul_right _ hc
        calc
            b*c = 2*b + 2*c := e
            _ ≤ 2*c + 2*c := Nat.add_le_add (Nat.mul_le_mul_left 2 hbc) (Nat.le_refl _)
            _ = 4*c := (Nat.add_mul 2 2 c).symm
    rcases Nat.eq_or_lt_of_le hb with h₂ | h₂
    · subst b
      have q := Nat.add_right_cancel ((Nat.zero_add (2*c)).trans e)
      exact False.elim ((by decide : (0 : Nat) ≠ 2*2) q)
    rcases Nat.eq_or_lt_of_le (show 3 ≤ b from h₂) with h₃ | h₃
    · subst b
      have q : c + 2*c = 6 + 2*c :=
        (Nat.add_comm _ _).trans ((Nat.succ_mul 2 c).symm.trans e)
      exact Or.inl ⟨rfl,Nat.add_right_cancel q⟩
    have h₄ : b = 4 := Nat.le_antisymm lim h₃
    subst b
    have q : 2*c + 2*c = 2*4 + 2*c := (Nat.add_mul 2 2 c).symm.trans e
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel q)⟩

theorem sorted_counts (a b c : Nat) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Resonant a b c ↔
      (a = 2 ∧ b = 3 ∧ c = 6) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨
      (a = 3 ∧ b = 3 ∧ c = 3) := by
    constructor
    · intro h
      have hp := Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans ha hab)
      have bound := top a b c hab hbc (Nat.mul_pos hp (Nat.lt_of_lt_of_le hp hbc)) h
      rcases Nat.eq_or_lt_of_le ha with e | e
      · subst a
        exact (atTwo b c hab hbc h).elim (fun k => Or.inl ⟨rfl,k⟩)
          (fun k => Or.inr (Or.inl ⟨rfl,k⟩))
      have e₃ : a = 3 := Nat.le_antisymm bound e
      subst a
      exact Or.inr (Or.inr ⟨rfl,atThree b c hab hbc h⟩)
    · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> rfl

end PaperC
