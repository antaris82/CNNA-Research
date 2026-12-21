import Phase3_0256.CR91d2748cMarkCoupling

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.MarkCoupling

namespace CNNA.MirrorScale

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
local notation "W" => omegaRealTwo
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable (p : N)

theorem positive (u : V p) (a : K) (ha : a * B p u u = 𝟙+𝟙) : 𝟘 < a := by
    have h : 𝟘 < a * B p u u := by
        rw [ha]
        exact r177Positive_add _ _ TreeR.zero_lt_one TreeR.zero_lt_one
    rcases TreeR.apart_of_apart_mul_right (Or.inr h) with hn|hp
    · exact (TreeR.not_lt_of_le (omegaHaarCompletion_pair_nonneg p u) hn).elim
    · exact c109_pos_of_mul_pos hp h

theorem lower (u v : V p) (a : K) (ha : a * B p u u = 𝟙+𝟙)
    (hv : Q p u v * (W*a) ≤ 𝟙) : 𝟙 ≤ W*a*E p v := by
    have he : u = A p v (D p u v) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            add_left_comm,add_neg_cancel,add_zero]
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (positive p u a ha))
        (p3h_energy_add_bound p v (D p u v))
    rw [← he,← omegaHaarCompletion_pair_self p u,ha,left_distrib,← mul_assoc,← mul_assoc,
        mul_comm a W,mul_comm (W*a) (E p (D p u v))] at h
    have hm := TreeR.add_le_add_right (-𝟙) (TreeR.le_trans h
        (TreeR.add_le_add_left (W*a*E p v) hv))
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hm
    exact hm

theorem choose (u : V p) (a : K) (ha : a * B p u u = 𝟙+𝟙) (k : TreeN) :
    ∃ (v : V p) (b : K), Mix p v ∧ b * B p v v = 𝟙+𝟙 ∧ 𝟙 ≤ (𝟙+𝟙)*a*E p v ∧
        Q p u v ≤ tol k := by
    have h₀ : (𝟘 : K) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
    have h₁ : 𝟘 ≤ W*a :=
        TreeR.le_of_lt (TreeR.mul_pos
            (r177Positive_add _ _ TreeR.zero_lt_one TreeR.zero_lt_one) (positive p u a ha))
    have h₂ : W*a ≤ W*a + 𝟙 := by
        have h := TreeR.add_le_add_left (W*a) h₀
        rw [add_zero] at h
        exact h
    have h₃ : 𝟙 ≤ W*a + 𝟙 := by
        have h := TreeR.add_le_add_right 𝟙 h₁
        rw [zero_add] at h
        exact h
    obtain ⟨v,hv,he⟩ := weighted p u _ (TreeR.le_trans h₀ h₃) k
    have hq : 𝟘 ≤ Q p u v := omegaHaarCompletion_energy_nonneg p _
    have ht : tol k ≤ 𝟙 := by
        rw [← ofQ_one,← eps_zero]
        exact ofQ_le_ofQ (eps_le_eps (TreeN.zero_le k))
    have hm := lower p u v a ha (TreeR.le_trans
        (TreeR.mul_le_mul_of_nonneg_left hq h₂) (TreeR.le_trans he ht))
    have hp := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hm
    obtain ⟨w,hw⟩ := TreeR.exists_inv_of_apart (TreeR.apart_of_apart_mul_right (Or.inr hp))
    refine ⟨v,W*w,hv,?_,hm,?_⟩
    · rw [omegaHaarCompletion_pair_self,mul_assoc,mul_comm w,hw,mul_one]
      rfl
    · have h := TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hq h₃) he
      rw [mul_one] at h
      exact h

end CNNA.MirrorScale
