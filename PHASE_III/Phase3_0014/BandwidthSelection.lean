import Phase3_0013.OrderedPair
import Phase3_0014.DirectedCoupling
import Phase3_0010.DiagonalObstruction
import Phase3_0009.PairDynamics
import Phase3_0009.ProjectionLimits
import Phase3_0009.PairMasks
import Phase3_0011.MatrixUnits
import Rootless_Global.G0j47StrongEnergyLimitUniqueness
import Rootless_Global.G598HaarHalfAnglePlane
import Phase3_0008.PairSpaceLaws
import ConsolidatedR84.SqrtTotal
import TreeAnalysis.RealOrderApartness

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "G" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "ev" => p3gTwice

def p3nBandOne (T : V → V) : Prop :=
  ∀ i j, j ≠ i → j ≠ TreeN.succ i → TreeN.succ j ≠ i → c (T (u i)) j = 𝟘

def p3nResponseWeight (i : TreeN) : TreeR QStar :=
  G (D (TreeN.succ i)) (r181ResponseEval o (p3nDirectedExpr o b x ρ i (TreeN.succ i)) (D i))

theorem p3n_response_weight_pos (i : TreeN) : (𝟘 : TreeR QStar) < p3nResponseWeight o b x ρ i :=
  p3n_directed_forward_pos o b x ρ i (TreeN.succ i) (TreeN.lt_succ_self i)

def p3nResponseAligned (T : V → V) : Prop :=
  ∀ i, 𝟘 ≤ c (T (u i)) (TreeN.succ i) * p3nResponseWeight o b x ρ i

theorem p3n_aligned_forward_nonneg (T : V → V) (h : p3nResponseAligned o b x ρ T) (i : TreeN) :
    𝟘 ≤ c (T (u i)) (TreeN.succ i) := by
  apply TreeR.le_of_not_lt
  intro hn
  have hw := TreeR.mul_lt_mul_of_pos_left (p3n_response_weight_pos o b x ρ i) hn
  rw [mul_comm (p3nResponseWeight o b x ρ i),mul_zero] at hw
  exact TreeR.not_lt_of_le (h i) hw

theorem p3n_skew_coeff (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) (i j : TreeN) :
    c (T (u i)) j = -c (T (u j)) i := by
  rw [p3m_coeff_pair,p3m_coeff_pair,p3m_pair_symm o b x ρ (u j) (T (u i)),hs]

theorem p3n_skew_diagonal (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) (i : TreeN) : c (T (u i)) i = 𝟘 := by
  let a := c (T (u i)) i
  have h : a = -a := p3n_skew_coeff o b x ρ T hs i i
  have hz : omegaRealTwo * a = 𝟘 := by
    rw [omegaRealTwo_mul_eq_add]
    calc
      a+a = a + -a := congrArg (fun z => a+z) h
      _ = 𝟘 := add_neg_cancel _
  have ht : omegaRealTwo ≠ 𝟘 := by
    intro h0
    have h1 := r165Two_half
    rw [h0,zero_mul] at h1
    exact TreeR.zero_ne_one h1
  exact TreeR.eq_zero_of_mul_eq_zero_of_ne ht hz

theorem p3n_single_column (A : V) (k : TreeN) (h : ∀ j, j ≠ k → c A j = 𝟘) : A = Aₛ (c A k) (u k) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro j
  change c A j = c (Aₛ (c A k) (u k)) j
  rw [p3i_coeff_scale]
  by_cases hj : j = k
  · subst j
    rw [p3k_unit_coefficient_self,mul_one]
  · rw [p3j_unit_offdiag o b x ρ j k hj,mul_zero,h j hj]

theorem p3n_unit_column_positive (T : V → V) (hi : ∀ A, E (T A) (T A) = E A A)
    (ha : p3nResponseAligned o b x ρ T) (i : TreeN)
    (hc : ∀ j, j ≠ TreeN.succ i → c (T (u i)) j = 𝟘) : T (u i) = u (TreeN.succ i) := by
  let a := c (T (u i)) (TreeN.succ i)
  have hu : T (u i) = Aₛ a (u (TreeN.succ i)) := p3n_single_column o b x ρ _ _ hc
  have hn := hi (u i)
  rw [hu,p3m_pair_scale_left,p3h_pair_E_scale_right,p3i_pair_unit_energy,mul_one,p3i_pair_unit_energy] at hn
  have h1 : (𝟘 : TreeR QStar) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
  have he : a = 𝟙 := r83C_nonneg_square_root_unique a 𝟙 (p3n_aligned_forward_nonneg o b x ρ T ha i) h1 (hn.trans (one_mul _).symm)
  rw [hu,he,p3h_pair_scale_one]

theorem p3n_band_forward (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) = E A A) (hq : ∀ A, T (T A) = A₋ A)
    (hb : p3nBandOne o b x ρ T) (ha : p3nResponseAligned o b x ρ T) (n : TreeN) : T (u (ev n)) = u (TreeN.succ (ev n)) := by
  induction n with
  | nil =>
    change T (u TreeN.zero) = u (TreeN.succ TreeN.zero)
    apply p3n_unit_column_positive o b x ρ T hi ha
    intro j hj
    by_cases h0 : j = TreeN.zero
    · subst j; exact p3n_skew_diagonal o b x ρ T hs _
    · exact hb TreeN.zero j h0 hj (TreeN.succ_ne_zero j)
  | cons a n ih =>
    cases a
    change T (u (TreeN.succ (TreeN.succ (ev n)))) = u (TreeN.succ (TreeN.succ (TreeN.succ (ev n))))
    let i := ev n
    have hprev : T (u (TreeN.succ i)) = A₋ (u i) := by
      change T (u (TreeN.succ (ev n))) = A₋ (u (ev n))
      rw [← ih,hq]
    apply p3n_unit_column_positive o b x ρ T hi ha
    intro j hj
    by_cases hd : j = TreeN.succ (TreeN.succ i)
    · rw [hd]; exact p3n_skew_diagonal o b x ρ T hs _
    by_cases hp : TreeN.succ j = TreeN.succ (TreeN.succ i)
    · have he := TreeN.succ_injective hp
      rw [he,p3n_skew_coeff o b x ρ T hs,hprev,p3i_coeff_neg,
        p3j_unit_offdiag o b x ρ _ _ (Ne.symm (TreeN.ne_of_lt (TreeN.lt_trans (TreeN.lt_succ_self i) (TreeN.lt_succ_self (TreeN.succ i))))),neg_zero,neg_zero]
    · exact hb _ j hd hj hp

theorem p3n_band_unique (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) = E A A) (hq : ∀ A, T (T A) = A₋ A)
    (hb : p3nBandOne o b x ρ T) (ha : p3nResponseAligned o b x ρ T) (A : V) : T A = J A := by
  refine p3m_ordered_J_unique o b x ρ T ?_ A
  refine ⟨hs,hi,hq,fun n => ⟨𝟙,TreeR.le_of_lt TreeR.zero_lt_one,?_⟩⟩
  rw [p3h_pair_scale_one,p3n_band_forward o b x ρ T hs hi hq hb ha n]

theorem p3n_J_band_one : p3nBandOne o b x ρ J := by
  intro i j _ hj hp
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3i_pair_unit_J_odd,p3j_unit_offdiag o b x ρ _ _ hj]
  · rw [p3m_unit_J_reverse,p3i_coeff_neg,p3j_unit_offdiag o b x ρ _ _ (fun h => hp (congrArg TreeN.succ h)),neg_zero]

theorem p3n_J_response_aligned : p3nResponseAligned o b x ρ J := by
  intro i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3i_pair_unit_J_odd,p3k_unit_coefficient_self,one_mul]
    exact TreeR.le_of_lt (p3n_response_weight_pos o b x ρ _)
  · rw [p3m_unit_J_reverse,p3i_coeff_neg,p3j_unit_offdiag o b x ρ _ _ (Ne.symm (TreeN.ne_of_lt (TreeN.lt_trans (TreeN.lt_succ_self (ev n)) (TreeN.lt_succ_self (TreeN.succ (ev n)))))),neg_zero,zero_mul]
    exact TreeR.le_refl _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3nBandOne
#print axioms LocalStar.Rootless.p3nResponseWeight
#print axioms LocalStar.Rootless.p3n_response_weight_pos
#print axioms LocalStar.Rootless.p3nResponseAligned
#print axioms LocalStar.Rootless.p3n_aligned_forward_nonneg
#print axioms LocalStar.Rootless.p3n_skew_coeff
#print axioms LocalStar.Rootless.p3n_skew_diagonal
#print axioms LocalStar.Rootless.p3n_single_column
#print axioms LocalStar.Rootless.p3n_unit_column_positive
#print axioms LocalStar.Rootless.p3n_band_forward
#print axioms LocalStar.Rootless.p3n_band_unique
#print axioms LocalStar.Rootless.p3n_J_band_one
#print axioms LocalStar.Rootless.p3n_J_response_aligned
