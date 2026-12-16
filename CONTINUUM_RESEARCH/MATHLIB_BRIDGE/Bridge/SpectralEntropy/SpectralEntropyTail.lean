import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
-- CL-66 (claim bc370835ab1f4e8f9117824cddb5859a): accepted candidate SpectralEntropyTail.lean, body verbatim; integrated as comparison module Bridge.SpectralEntropy.SpectralEntropyTail.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.SpectralEntropy
open scoped BigOperators
noncomputable section

theorem log_le_half {a : ℝ} (ha : 1 ≤ a) : Real.log a ≤ a / 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h := Real.log_le_sub_one_of_pos (div_pos ha0 (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div ha0.ne' (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem log_majorant {p a : ℝ} (hp : 0 ≤ p) (ha : 1 ≤ a) :
    Real.negMulLog p ≤ 2 * p * a + (a⁻¹)^4 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hz : 0 < (a⁻¹)^4 := pow_pos (inv_pos.mpr ha0) _
  rcases hp.eq_or_lt with h | hp0
  · rw [← h, Real.negMulLog_zero, mul_zero, zero_mul, zero_add]
    exact hz.le
  · have hl := Real.log_le_sub_one_of_pos (div_pos hz hp0)
    have h := mul_le_mul_of_nonneg_left hl hp
    have hlog : Real.log ((a⁻¹)^4 / p) = -4 * Real.log a - Real.log p := by
      rw [Real.log_div hz.ne' hp0.ne', Real.log_pow, Real.log_inv]
      ring
    rw [hlog] at h
    have hdiv : p * ((a⁻¹)^4 / p - 1) = (a⁻¹)^4 - p := by field_simp
    rw [hdiv] at h
    unfold Real.negMulLog
    have hl₂ := mul_le_mul_of_nonneg_left (log_le_half ha) (show 0 ≤ 4*p by positivity)
    linarith only [h,hl₂,hp]

theorem cutoff_majorant {p a L : ℝ} (hp : 0 ≤ p) (ha : 1 ≤ a)
    (hL : 0 < L) (hLa : L ≤ a) :
    Real.negMulLog p ≤ (2/L) * (p*a^2) + (1/L^2) * (a⁻¹)^2 := by
  have h₁ : 2*p*a ≤ (2/L)*(p*a^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith only [mul_le_mul_of_nonneg_left hLa (show 0 ≤ 2*p*a by positivity)]
  have hi : a⁻¹ ≤ L⁻¹ := inv_anti₀ hL hLa
  have h₂ : (a⁻¹)^4 ≤ (1/L^2) * (a⁻¹)^2 := by
    have hq : (a⁻¹)^2 ≤ (L⁻¹)^2 := by gcongr
    rw [one_div, ← inv_pow]
    calc
      (a⁻¹)^4 = (a⁻¹)^2 * (a⁻¹)^2 := by ring
      _ ≤ (L⁻¹)^2 * (a⁻¹)^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
  exact (log_majorant hp ha).trans (add_le_add h₁ h₂)

def tailTerm {I : Type*} (p a : I → ℝ) (L : ℝ) (i : I) : ℝ :=
  if L < a i then Real.negMulLog (p i) else 0

theorem entropy_summable {I : Type*} (p a : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ha : ∀ i, 1 ≤ a i)
    (hm : Summable (fun i => p i * (a i)^2)) (hz : Summable (fun i => ((a i)⁻¹)^2)) :
    Summable (fun i => Real.negMulLog (p i)) := by
  have hs := (hm.mul_left ((2 : ℝ) / 1)).add (hz.mul_left ((1 : ℝ) / 1^2))
  exact hs.of_nonneg_of_le (fun i => Real.negMulLog_nonneg (hp i) (hp1 i))
    (fun i => cutoff_majorant (hp i) (ha i) one_pos (ha i))

theorem entropy_tail_bound {I : Type*} (p a : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ha : ∀ i, 1 ≤ a i)
    (hm : Summable (fun i => p i * (a i)^2)) (hz : Summable (fun i => ((a i)⁻¹)^2))
    (L : ℝ) (hL : 0 < L) :
    Summable (tailTerm p a L) ∧
    (∑' i, tailTerm p a L i) ≤ (2/L) * (∑' i, p i * (a i)^2) + (1/L^2) * (∑' i, ((a i)⁻¹)^2) := by
  have h₁ := hm.mul_left (2/L)
  have h₂ := hz.mul_left (1/L^2)
  have hs := h₁.add h₂
  have hn : ∀ i, 0 ≤ tailTerm p a L i := by
    intro i
    unfold tailTerm
    split
    · exact Real.negMulLog_nonneg (hp i) (hp1 i)
    · exact le_rfl
  have hle : ∀ i, tailTerm p a L i ≤ (2/L) * (p i * (a i)^2) + (1/L^2) * ((a i)⁻¹)^2 := by
    intro i
    unfold tailTerm
    split
    · exact cutoff_majorant (hp i) (ha i) hL (le_of_lt (by assumption))
    · have hpi := hp i
      positivity
  have ht := hs.of_nonneg_of_le hn hle
  refine ⟨ht, (ht.tsum_le_tsum hle hs).trans_eq ?_⟩
  rw [h₁.tsum_add h₂, hm.tsum_mul_left, hz.tsum_mul_left]

theorem finite_entropy_error {I : Type*} (p a : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ha : ∀ i, 1 ≤ a i)
    (hm : Summable (fun i => p i * (a i)^2)) (hz : Summable (fun i => ((a i)⁻¹)^2))
    (L : ℝ) (hL : 0 < L) (S : Finset I) (hS : ∀ i, i ∈ S ↔ a i ≤ L) :
    0 ≤ (∑' i, Real.negMulLog (p i)) - ∑ i ∈ S, Real.negMulLog (p i) ∧
    (∑' i, Real.negMulLog (p i)) - (∑ i ∈ S, Real.negMulLog (p i)) ≤
      (2/L) * (∑' i, p i * (a i)^2) + (1/L^2) * (∑' i, ((a i)⁻¹)^2) := by
  classical
  have ⟨ht,htb⟩ := entropy_tail_bound p a hp hp1 ha hm hz L hL
  let f : I → ℝ := fun i => if i ∈ S then Real.negMulLog (p i) else 0
  have hf : HasSum f (∑ i ∈ S, Real.negMulLog (p i)) := by
    have h₀ (i : I) (hi : i ∉ S) : f i = 0 := ite_eq_right hi
    have hsum : ∑ i ∈ S, f i = ∑ i ∈ S, Real.negMulLog (p i) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    exact hsum ▸ hasSum_sum_of_ne_finset_zero h₀
  have e : (fun i => Real.negMulLog (p i)) = fun i => f i + tailTerm p a L i := by
    funext i
    by_cases hi : i ∈ S
    · simp only [f, hi, ite_eq_left, tailTerm, not_lt.mpr ((hS i).mp hi), ite_false, add_zero]
    · have hl : L < a i := lt_of_not_ge (fun h => hi ((hS i).mpr h))
      simp only [f, hi, ite_false, tailTerm, hl, ite_eq_left, zero_add]
  have hh : (∑' i, Real.negMulLog (p i)) - (∑ i ∈ S, Real.negMulLog (p i)) = ∑' i, tailTerm p a L i := by
    have he : (∑' i, Real.negMulLog (p i)) =
        (∑ i ∈ S, Real.negMulLog (p i)) + ∑' i, tailTerm p a L i := by
      conv_lhs => rw [e]
      rw [hf.summable.tsum_add ht, hf.tsum_eq]
    rw [he, add_sub_cancel_left]
  rw [hh]
  refine ⟨tsum_nonneg (fun i => ?_),htb⟩
  unfold tailTerm
  split
  · exact Real.negMulLog_nonneg (hp i) (hp1 i)
  · exact le_rfl

theorem finite_tail_square_loss {I : Type*} (S : Finset I) (p : I → ℝ) (h : ∀ i, 0 ≤ p i) :
    0 ≤ (∑ i ∈ S, p i)^2 - ∑ i ∈ S, (p i)^2 ∧
    (∑ i ∈ S, p i)^2 - (∑ i ∈ S, (p i)^2) ≤ (∑ i ∈ S, p i)^2 := by
  classical
  constructor
  · apply sub_nonneg.mpr
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, zero_pow (by decide : (2 : ℕ) ≠ 0), le_refl]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hterm : 0 ≤ p a * ∑ i ∈ S, p i :=
        mul_nonneg (h a) (Finset.sum_nonneg fun i _ => h i)
      nlinarith only [ih,hterm]
  · exact sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg _)

end
end CNNAComparison.SpectralEntropy
