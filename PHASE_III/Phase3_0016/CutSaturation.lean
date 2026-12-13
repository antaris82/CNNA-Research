import Phase3_0016.TransferBounds
import Phase3_0015.PrefixSelection
import Phase3_0009.PairMasks
import Phase3_0010.PresentedClosure
import Rootless_Global.G0j46RealZeroEnergyRigidity
import Rootless_Global.G559HaarCommutatorSkew
import Foundation.RealListSums
import Rootless_Global.G0j40PinnedRealEnergyAlgebra

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3p_sum_zero_point {f : TreeN → TreeR QStar} (I : List TreeN)
    (hn : ∀ i, InL i I → 𝟘 ≤ f i) (hz : SComplex.sumRL I f = 𝟘) (i : TreeN) (hi : InL i I) : f i = 𝟘 := by
  induction I with
  | nil => exact False.elim hi
  | cons j I ih =>
    change f j + SComplex.sumRL I f = 𝟘 at hz
    have hj := hn j (Or.inl rfl)
    have ht := SComplex.sumRL_nonneg I (fun k hk => hn k (Or.inr hk))
    have h1 := TreeR.add_le_add_left (f j) ht
    rw [add_zero,hz] at h1
    have hjz := TreeR.le_antisymm h1 hj
    rcases hi with h | h
    · rw [h]; exact hjz
    · rw [hjz,zero_add] at hz
      exact ih (fun k hk => hn k (Or.inr hk)) hz h

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "t" => p3pTransfer o b x ρ
local notation "S" => SComplex.sumRL
local notation "P" => p3gPrefix

theorem p3p_rectangle_deficit (T : V → V) (I : List TreeN) :
    p3pRectangle o b x ρ T I I + S I (fun i => 𝟙 + -S I (t T i)) = S I (fun _ => 𝟙) := by
  unfold p3pRectangle
  rw [← SComplex.sumRL_add]
  apply SComplex.sumRL_congr
  intro i hi
  rw [add_comm (S I (t T i)) (𝟙 + -S I (t T i)),LocalStar.sub_add_cancel']

theorem p3p_saturated_columns (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (I : List TreeN) (hI : NodupL I) (hsat : p3pRectangle o b x ρ T I I = S I (fun _ => 𝟙))
    (i : TreeN) (hm : InL i I) : S I (t T i) = 𝟙 := by
  have h := p3p_rectangle_deficit o b x ρ T I
  rw [hsat] at h
  have hz : S I (fun j => 𝟙 + -S I (t T j)) = 𝟘 := by
    exact add_left_cancel (show S I (fun _ => 𝟙) + S I (fun j => 𝟙 + -S I (t T j)) = S I (fun _ => 𝟙) + 𝟘 from h.trans (add_zero _).symm)
  have hd := p3p_sum_zero_point I (f := fun j => 𝟙 + -S I (t T j)) (fun j _ => by
    have hh := TreeR.add_le_add_right (-S I (t T j)) (p3p_transfer_column_bound o b x ρ T hi I hI j)
    rw [add_neg_cancel] at hh
    exact hh) hz i hm
  exact ((LocalStar.sub_eq_zero_iff _ _).1 hd).symm

theorem p3p_saturated_cross_zero (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (I : List TreeN) (hI : NodupL I) (hsat : p3pRectangle o b x ρ T I I = S I (fun _ => 𝟙))
    (i j : TreeN) (hm : InL i I) (hj : ¬ InL j I) : c (T (u i)) j = 𝟘 := by
  have hs := p3p_saturated_columns o b x ρ T hi I hI hsat i hm
  have h := p3p_transfer_column_bound o b x ρ T hi (j::I) ⟨hj,hI⟩ i
  change t T i j + S I (t T i) ≤ 𝟙 at h
  rw [hs] at h
  have h' := TreeR.add_le_add_right (-𝟙) h
  rw [add_assoc,add_neg_cancel,add_zero] at h'
  exact (omegaReal_square_eq_zero_iff _).1 (TreeR.le_antisymm h' (p3p_transfer_nonneg o b x ρ T i j))

theorem p3p_saturated_prefix_cross (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (n : TreeN) (hsat : p3pRectangle o b x ρ T (P n) (P n) = S (P n) (fun _ => 𝟙))
    (i j : TreeN) (hin : TreeN.PathLT i n) (hout : ¬ TreeN.PathLT j n) : c (T (u i)) j = 𝟘 :=
  p3p_saturated_cross_zero o b x ρ T hi (P n) (p3g_prefix_nodup n) hsat i j ((p3g_prefix_mem n i).2 hin)
    (fun h => hout ((p3g_prefix_mem n j).1 h))

local notation "M" => (fun n => p3iPairMask o b x ρ (p3iCutMask n))
local notation "R" => p3hPairRealize o b x ρ
local notation "O" => p3hPairZero o b x ρ

theorem p3p_cut_selfAdjoint (n : TreeN) (A B : V) : E (M n A) B = E A (M n B) := by
  unfold p3hPairE
  rw [p3i_pair_mask_realizes_projection,p3i_pair_mask_realizes_projection]
  exact p3j_finite_projection_selfAdjoint o b x ρ (P n) (R A) (R B)

theorem p3p_cut_compat_of_cross (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (n : TreeN) (hz : ∀ i j, TreeN.PathLT i n → ¬ TreeN.PathLT j n → c (T (u i)) j = 𝟘) :
    p3oCutCompatible o b x ρ T n := by
  intro A
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (M n A)) i = c (M n (T A)) i
  have hsk (B : V) : c (T B) i = -E (T (u i)) B := by
    rw [p3m_coeff_pair,hs,neg_neg]
  rw [hsk,← p3p_cut_selfAdjoint o b x ρ n,p3i_pair_mask_coeff]
  by_cases hi : TreeN.PathLT i n
  · have hf : M n (T (u i)) = T (u i) := by
      apply p3h_pair_coefficient_ext o b x ρ
      intro j
      change c (M n (T (u i))) j = c (T (u i)) j
      rw [p3i_pair_mask_coeff]
      by_cases hj : TreeN.PathLT j n
      · rw [show p3iCutMask n j = true from decide_eq_true hj] <;> rfl
      · rw [show p3iCutMask n j = false from decide_eq_false hj,hz i j hi hj] <;> rfl
    rw [hf,show p3iCutMask n i = true from decide_eq_true hi,hsk A] <;> rfl
  · have hf : M n (T (u i)) = O := by
      apply p3h_pair_coefficient_ext o b x ρ
      intro j
      change c (M n (T (u i))) j = c O j
      have h0 : c O j = 𝟘 := by
        unfold p3iPairCoefficient
        rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right]
      rw [p3i_pair_mask_coeff,h0]
      by_cases hj : TreeN.PathLT j n
      · rw [show p3iCutMask n j = true from decide_eq_true hj,p3n_skew_coeff o b x ρ T hs i j,hz j i hj hi,neg_zero] <;> rfl
      · rw [show p3iCutMask n j = false from decide_eq_false hj] <;> rfl
    rw [hf,show p3iCutMask n i = false from decide_eq_false hi]
    change -omegaHaarCompletion_pair o (R O) (R A) = 𝟘
    rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_left,neg_zero]

theorem p3p_saturated_prefix_compatible (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (n : TreeN)
    (hsat : p3pRectangle o b x ρ T (P n) (P n) = S (P n) (fun _ => 𝟙)) : p3oCutCompatible o b x ρ T n :=
  p3p_cut_compat_of_cross o b x ρ T hs n (p3p_saturated_prefix_cross o b x ρ T hi n hsat)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3p_rectangle_deficit
#print axioms LocalStar.Rootless.p3p_saturated_columns
#print axioms LocalStar.Rootless.p3p_saturated_cross_zero
#print axioms LocalStar.Rootless.p3p_saturated_prefix_cross
#print axioms LocalStar.Rootless.p3p_cut_selfAdjoint
#print axioms LocalStar.Rootless.p3p_cut_compat_of_cross
#print axioms LocalStar.Rootless.p3p_saturated_prefix_compatible
