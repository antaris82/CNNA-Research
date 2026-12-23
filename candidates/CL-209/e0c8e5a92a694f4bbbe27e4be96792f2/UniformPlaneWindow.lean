import Phase3_0008.LinearSeries
import Phase3_0070.NamedNormPrecision
import Phase3_0091.PairCertification
import ConsolidatedR67.HaarCompletenessSandwich

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.UniformPlaneWindow
open Energy FTree
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "En" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => r164EdgeProjection
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "two" => omegaRealTwo

variable (p : N) (L : List E)
def tail (x : H p) := D p x (P p L x)
def chart (v x : H p) (a b : F) := A p (S p a v) (S p b x)

theorem tail_chart (v x : H p) (a b : F) :
    tail p L (chart p v x a b) = chart p (tail p L v) (tail p L x) a b := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold tail chart
    rw [omegaHaarCompletion_pair_difference_right,← r164EdgeProjection_selfAdjoint p L,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,← r164EdgeProjection_selfAdjoint p L,
        ← r164EdgeProjection_selfAdjoint p L]
    rw [left_distrib,left_distrib,mul_neg,mul_neg,LocalStar.sub_add_sub_comm]

theorem chart_energy (v x : H p) (h : B p v x = 𝟘) (a b : F) :
    En p (chart p v x a b) = (a*a)*En p v + (b*b)*En p x := by
    unfold chart
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        h,omegaHaarCompletion_pair_comm p x v,h]
    simp only [mul_zero,add_zero,zero_add,← mul_assoc,omegaHaarCompletion_pair_self]

theorem relative_tail (v x : H p) (h : B p v x = 𝟘) (δ a b : F)
    (hv : En p (tail p L v) ≤ δ * En p v)
    (hx : En p (tail p L x) ≤ δ * En p x) :
    En p (tail p L (chart p v x a b)) ≤ (two*δ) * En p (chart p v x a b) := by
    rw [tail_chart, chart_energy p v x h]
    unfold chart
    apply TreeR.le_trans (p3h_energy_add_bound p _ _)
    rw [omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale]
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg a) hv
    have h₂ := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg b) hx
    have h₃ := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₁)
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₂)
    apply TreeR.le_trans h₃
    rw [left_distrib,← mul_assoc (a*a),← mul_assoc (b*b),mul_comm (a*a) δ,mul_comm (b*b) δ]
    simp only [mul_assoc]
    exact TreeR.le_refl _

private theorem small_precision {η : F} (hη : 𝟘 < η) :
    ∃ k : TreeN, TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) *
        TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) ≤ η := by
    obtain ⟨q,hq,hqη⟩ := TreeR.exists_rat_between hη
    have hp : (𝟘:QStar) < q := by
        rw [← TreeR.ofQ_zero] at hq
        exact TreeR.lt_of_ofQ_lt hq
    obtain ⟨k,hk⟩ := TOField.exists_eps_lt hp
    refine ⟨k,TreeR.le_of_lt (TreeR.lt_of_le_of_lt ?_ hqη)⟩
    rw [← TreeR.ofQ_mul]
    apply TreeR.ofQ_le_ofQ
    have h := TOField.mul_le_mul_of_nonneg_left (TOField.eps_nonneg (TreeN.succ k))
        (TOField.eps_le_one (K := QStar) (TreeN.succ k))
    rw [mul_one] at h
    exact TOField.le_trans h (TOField.le_trans (TOField.eps_succ_le k) (TOField.le_of_lt hk))

theorem relative_horizon (v x : H p) (h : B p v x = 𝟘) (δ : F) (hδ : 𝟘 < δ)
    (hv : 𝟘 < En p v) (hx : 𝟘 < En p x) :
    ∃ j : TreeN, ∀ n : TreeN, TreeN.PathLE j n → ∀ a b : F,
        En p (tail p (omegaEdgeExhaustion n) (chart p v x a b)) ≤
            (two*δ) * En p (chart p v x a b) := by
    obtain ⟨kv,hkv⟩ := small_precision (TreeR.mul_pos hδ hv)
    obtain ⟨kx,hkx⟩ := small_precision (TreeR.mul_pos hδ hx)
    obtain ⟨μ,hμ⟩ := p3bt_completion_has_norm_modulus p v
    obtain ⟨ν,hν⟩ := p3bt_completion_has_norm_modulus p x
    refine ⟨μ kv + ν kx,?_⟩
    intro n hn a b
    have h₁ : TreeN.PathLE (μ kv) n := TreeN.le_trans (TreeN.le_add _ _) hn
    have h₂ : TreeN.PathLE (ν kx) n := by
        apply TreeN.le_trans _ hn
        rw [TreeN.add_comm]
        exact TreeN.le_add _ _
    exact relative_tail p (omegaEdgeExhaustion n) v x h δ a b
        (TreeR.le_trans (hμ kv n h₁) hkv) (TreeR.le_trans (hν kx n h₂) hkx)

end LocalStar.Rootless.UniformPlaneWindow
