import Phase3_0031.CrossWitness

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3ae_circle_inv_ne_zero (s : TreeR QStar) : p3abCircleInv s ≠ 𝟘 := by
  intro he
  have h := p3ab_circle_inv_law s
  rw [he,mul_zero] at h
  exact TreeR.zero_ne_one h

theorem p3ae_circle_D_zero_iff (s : TreeR QStar) : p3abCircleD s = 𝟘 ↔ s = 𝟙 ∨ s = -𝟙 := by
  constructor
  · intro h
    unfold p3abCircleD at h
    rw [mul_comm] at h
    have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne (p3ae_circle_inv_ne_zero s) h
    exact p3x_sq_one_cases s (eq_of_add_neg_eq_zero hz).symm
  · intro h
    rcases h with h | h
    · rw [h]; exact p3ab_circle_end.2
    · rw [h]; exact p3ab_circle_start.2

theorem p3ae_circle_D_pos (s : TreeR QStar) (h : s*s < 𝟙) : 𝟘 < p3abCircleD s := by
  have hp : 𝟘 < (𝟙 : TreeR QStar) + -(s*s) := (TreeR.pos_iff _).2 h
  have hi := p3ab_circle_inv_law s
  rw [mul_comm] at hi
  have ha := TreeR.apart_of_mul_eq_one hi
  have hz : 𝟘 < p3abCircleInv s := by
    rcases ha with ha | ha
    · exact False.elim (TreeR.not_lt_of_le (p3ab_circle_inv_nonneg s) ha)
    · exact ha
  exact TreeR.mul_pos hp hz

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "F" => p3adOrientationPath o b x ρ
local notation "G" => p3adRealRotation o b x ρ
local notation "T" => p3adParallelJ o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "O" => p3tCofinalOptimal o b x ρ

theorem p3ae_rotation_inactive (m : TreeN → Bool) (h : ∀ n, m n = false) (a d : TreeR QStar) (A : V) : G m a d A = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m a d A) i = c A i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil => exact p3ad_rotation_zero o b x ρ m a d A
    | cons u n =>
      cases u
      change c (G m a d A) (p3gTwice (TreeN.succ n)) = c A (p3gTwice (TreeN.succ n))
      rw [p3ad_rotation_even,h n]; rfl
  · rw [p3ad_rotation_odd,h n]; rfl

theorem p3ae_parallel_equal_bits (σ : TreeN → Bool) (a d : TreeR QStar) (A : V) : T σ σ a d A = Jσ σ A := by
  have h : ∀ n, p3aaParityDebt σ σ (TreeN.succ n) = false := fun n => p3ae_parity_agreement σ σ (TreeN.succ n) (fun _ _ => rfl)
  unfold p3adParallelJ
  rw [p3ae_rotation_inactive o b x ρ _ h a (-d) A,p3ae_rotation_inactive o b x ρ _ h a d (Jσ σ A)]

theorem p3ae_parallel_axis_optimal (σ τ : TreeN → Bool) (a d : TreeR QStar) (hc : a*a+d*d = 𝟙) (hd : d = 𝟘) : O (T σ τ a d) := by
  have ha := hc
  rw [hd,zero_mul,add_zero] at ha
  rcases p3x_sq_one_cases a ha with h | h
  · have he : T σ τ a d = Jσ σ := by
      funext A
      rw [h,hd,p3ad_parallel_start]
    rw [he]; exact p3v_signed_cofinal o b x ρ σ
  · have he : T σ τ a d = Jσ τ := by
      funext A
      rw [h,hd,p3ad_parallel_end]
    rw [he]; exact p3v_signed_cofinal o b x ρ τ

theorem p3ae_parallel_optimal_iff_axis (σ τ : TreeN → Bool) (a d : TreeR QStar) (hc : a*a+d*d = 𝟙)
    (n : TreeN) (hn : σ n ≠ τ n) : O (T σ τ a d) ↔ d = 𝟘 := by
  constructor
  · intro ho
    apply TreeR.eq_of_not_not_eq
    intro hd
    exact p3ae_parallel_not_optimal o b x ρ σ τ a d hc hd n hn ho
  · exact p3ae_parallel_axis_optimal o b x ρ σ τ a d hc

theorem p3ae_parallel_optimal_iff_equal (σ τ : TreeN → Bool) (a d : TreeR QStar) (hc : a*a+d*d = 𝟙)
    (hd : d ≠ 𝟘) : O (T σ τ a d) ↔ σ = τ := by
  constructor
  · intro ho
    funext n
    by_cases h : σ n = τ n
    · exact h
    · exact False.elim (p3ae_parallel_not_optimal o b x ρ σ τ a d hc hd n h ho)
  · intro h
    subst τ
    have he : T σ σ a d = Jσ σ := funext (p3ae_parallel_equal_bits o b x ρ σ a d)
    rw [he]; exact p3v_signed_cofinal o b x ρ σ

theorem p3ae_path_optimal_iff_endpoints (σ τ : TreeN → Bool) (s : TreeR QStar) (n : TreeN) (hn : σ n ≠ τ n) :
    O (F σ τ s) ↔ s = 𝟙 ∨ s = -𝟙 := by
  unfold p3adOrientationPath
  exact (p3ae_parallel_optimal_iff_axis o b x ρ σ τ _ _ (p3ab_circle_unit s) n hn).trans (p3ae_circle_D_zero_iff s)

theorem p3ae_path_optimal_iff_equal (σ τ : TreeN → Bool) (s : TreeR QStar) (h₁ : s ≠ 𝟙) (h₂ : s ≠ -𝟙) :
    O (F σ τ s) ↔ σ = τ := by
  unfold p3adOrientationPath
  apply p3ae_parallel_optimal_iff_equal o b x ρ σ τ _ _ (p3ab_circle_unit s)
  intro h
  rcases (p3ae_circle_D_zero_iff s).1 h with h | h
  · exact h₁ h
  · exact h₂ h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ae_circle_inv_ne_zero
#print axioms LocalStar.Rootless.p3ae_circle_D_zero_iff
#print axioms LocalStar.Rootless.p3ae_circle_D_pos
#print axioms LocalStar.Rootless.p3ae_rotation_inactive
#print axioms LocalStar.Rootless.p3ae_parallel_equal_bits
#print axioms LocalStar.Rootless.p3ae_parallel_axis_optimal
#print axioms LocalStar.Rootless.p3ae_parallel_optimal_iff_axis
#print axioms LocalStar.Rootless.p3ae_parallel_optimal_iff_equal
#print axioms LocalStar.Rootless.p3ae_path_optimal_iff_endpoints
#print axioms LocalStar.Rootless.p3ae_path_optimal_iff_equal
