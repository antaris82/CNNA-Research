import Phase3_0243.CL140NativeMemoryCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperFMemoryCost

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "K" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero

private theorem product_nonneg {a b : F} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a*b := by
    have e := TreeR.mul_le_mul_of_nonneg_left ha hb
    rw [mul_zero] at e
    exact e

private theorem square_increasing {a b : F} (ha : 𝟘 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
    have u := TreeR.mul_le_mul_of_nonneg_left ha hab
    rw [mul_comm a b] at u
    exact TreeR.le_trans u (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans ha hab) hab)

variable (p : N)

theorem required_pair (u v : H p) (k : F) (hk : k ≤ 𝟙)
    (hw : E p (A p u v) ≤ (𝟙 + -k)*(𝟙 + -k)*E p u) :
    k * E p u ≤ -(B p u v) := by
    have hn := TreeR.add_le_add_right (-k) hk
    rw [add_neg_cancel] at hn
    have e := r61C_haarPair_cauchySchwarz p u (A p u v)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at e
    have f := TreeR.le_trans e (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p u) hw)
    rw [mul_comm (E p u),mul_assoc,mul_assoc] at f
    have g : (𝟙 + -k)*E p u*((𝟙 + -k)*E p u) =
            (𝟙 + -k)*((𝟙 + -k)*(E p u*E p u)) := by rw [mul_mul_mul_comm,mul_assoc]
    rw [← g] at f
    have s := r67C_le_of_sq_le _ _ (product_nonneg hn (omegaHaarCompletion_energy_nonneg p u)) f
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_self,right_distrib,
        one_mul,neg_mul] at s
    have t := TreeR.add_le_add_left (-(E p u)) s
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at t
    rw [TreeR.le_def] at t ⊢
    rw [add_comm]
    exact t

theorem required_edit (u v : H p) (k : F) (hk : 𝟘 ≤ k)
    (h : k*E p u ≤ -(B p u v)) : k*k*E p u ≤ E p v := by
    have e := omegaHaarCompletion_energy_nonneg p (A p (S p k u) v)
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p v (S p k u),
        omegaHaarCompletion_pair_self,omegaHaarCompletion_energy_scale,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_self] at e
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hk h
    rw [← mul_assoc,mul_neg] at h₁
    have h₂ := TreeR.add_le_add_right (k * B p u v) h₁
    rw [neg_add_cancel] at h₂
    have h₃ := TreeR.le_trans e (TreeR.add_le_add_right (k * B p u v + E p v) h₂)
    rw [zero_add] at h₃
    have h₄ := TreeR.add_le_add_left (-(k * B p u v)) h₃
    rw [add_zero,← add_assoc,neg_add_cancel,zero_add] at h₄
    exact TreeR.le_trans h₁ h₄

theorem sharp_projection (t : K) (x z : H p) (k : F) (hk : 𝟘 ≤ k) (hm : k ≤ 𝟙)
    (ho : B p x z = 𝟘)
    (hw : E p (P p t (A p x z)) ≤ (𝟙 + -k)*(𝟙 + -k)*E p (P p t x)) :
    k*k*E p (P p t x)*E p x ≤ E p (Q p t x)*E p z := by
    rw [omegaHaarCompletion_reminimize_add] at hw
    have hp := required_pair p _ _ k hm hw
    have hv := required_edit p _ _ k hk hp
    have he := ff_drp_reservoir_orthogonal_cross_balance p t x z ho
    have eq := congrArg (fun w => -(B p (P p t x) (P p t z)) + w) he
    rw [← add_assoc,neg_add_cancel,zero_add,add_zero] at eq
    rw [← eq] at hp
    have hs := square_increasing (product_nonneg hk (omegaHaarCompletion_energy_nonneg p _)) hp
    have cs := r61C_haarPair_cauchySchwarz p (Q p t x) (Q p t z)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at cs
    have hq := TreeR.le_trans hs cs
    rw [mul_mul_mul_comm,← mul_assoc] at hq
    have hu := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p (Q p t x)) hv
    rw [mul_comm (E p (Q p t x)) (k*k*_)] at hu
    rw [omegaHaarCompletion_reminimize_pythagoras p t x,
        omegaHaarCompletion_reminimize_pythagoras p t z,left_distrib,left_distrib,
        add_comm (E p (Q p t x) * E p (P p t z))]
    exact TreeR.add_le_add hq hu

theorem sharp_loss (old target : K) (hd : ∀ v, P p target (P p old v) = Z p)
    (x y : H p) (k : F) (hk : 𝟘 ≤ k) (hm : k ≤ 𝟙)
    (ho : B p x y = 𝟘) (hx : P p old x = Z p)
    (hw : E p (P p target (A p x y)) ≤ (𝟙 + -k)*(𝟙 + -k)*E p (P p target x)) :
    k*k*E p (P p target x)*E p x ≤ E p (Q p target x)*E p (Q p old y) := by
    rw [unretained_part p old target hd] at hw
    exact sharp_projection p target x _ k hk hm (leakage_orthogonal p old x y ho hx) hw

end CNNA.PaperFMemoryCost
