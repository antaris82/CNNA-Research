import Phase3_0162.GenesisStoredPhaseDisturbance

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "sq" => (fun x : TreeR QStar => x*x)

theorem ff_stored_compression_contrast_bound (a b d : TreeR QStar)
    (hr : sq a + sq b ≤ 𝟙) (hc : sq d + sq b ≤ 𝟙) :
    sq (omegaRealTwo * (a*b)) ≤ sq omegaRealTwo * (𝟙 + -(sq a)) ∧
    sq (omegaRealTwo * (a*b)) ≤ sq omegaRealTwo * (𝟙 + -(sq d)) := by
    have ha : sq a ≤ 𝟙 := by
      have h := TreeR.add_le_add_left (sq a) (omegaReal_square_nonneg b)
      rw [add_zero] at h
      exact TreeR.le_trans h hr
    have hab : sq a * sq b ≤ sq b := by
      have h := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg b) ha
      rw [mul_one,mul_comm (sq b) (sq a)] at h
      exact h
    have h₁ : sq b ≤ 𝟙 + -(sq a) := by
      have h := TreeR.add_le_add_left (-(sq a)) hr
      rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-(sq a)) 𝟙] at h
      exact h
    have h₂ : sq b ≤ 𝟙 + -(sq d) := by
      have h := TreeR.add_le_add_left (-(sq d)) hc
      rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-(sq d)) 𝟙] at h
      exact h
    have hf : sq (omegaRealTwo * (a*b)) = sq omegaRealTwo * (sq a * sq b) := by
      change (omegaRealTwo * (a*b)) * (omegaRealTwo * (a*b)) = _
      simp only [mul_comm,mul_left_comm]
    rw [hf]
    exact ⟨TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg omegaRealTwo) (TreeR.le_trans hab h₁),
      TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg omegaRealTwo) (TreeR.le_trans hab h₂)⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stored_compression_contrast_bound
