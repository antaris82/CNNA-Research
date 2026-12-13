import Phase3_0017.JSaturation
import Phase3_0017.LayerExpansion
import Phase3_0017.OddRationalKernel
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => SComplex.sumRL
local notation "P" => p3gPrefix

theorem p3q_sum_point_le (I : List TreeN) (hI : NodupL I) (f : TreeN → TreeR QStar)
    (hn : ∀ i, InL i I → 𝟘 ≤ f i) (r : TreeN) (hr : InL r I) : f r ≤ S I f := by
  have hh : S [r] f ≤ S I f := SComplex.sumRL_le_of_subset
    (show NodupL [r] from ⟨fun h => h.elim,True.intro⟩) hI
    (fun i hi => by
      rcases hi with h | h
      · rw [h]; exact hr
      · exact False.elim h) hn
  rw [SComplex.sumRL_single] at hh
  exact hh

theorem p3q_layer_point_lower (I : List TreeN) (hI : NodupL I) (g : TreeN → TreeR QStar) (H : TreeN → TreeN → TreeR QStar)
    (hg : ∀ i, InL i I → 𝟘 ≤ g i) (hH : ∀ i j, InL i I → InL j I → 𝟘 ≤ H i j)
    (r s : TreeN) (hr : InL r I) (hs : InL s I) : (g r*g s)*H r s ≤ p3pLayerScore I g H := by
  have hn (i j : TreeN) (hi : InL i I) (hj : InL j I) : 𝟘 ≤ (g i*g j)*H i j := by
    have h := TreeR.mul_le_mul_of_nonneg_left (hg i hi) (hg j hj)
    rw [mul_zero] at h
    have h' := TreeR.mul_le_mul_of_nonneg_left h (hH i j hi hj)
    rw [mul_zero] at h'
    exact h'
  unfold p3pLayerScore p3pDoubleSum
  exact TreeR.le_trans (p3q_sum_point_le I hI _ (fun j hj => hn r j hr hj) s hs)
    (p3q_sum_point_le I hI _ (fun i hi => SComplex.sumRL_nonneg I (fun j hj => hn i j hi hj)) r hr)

theorem p3q_layer_equal_point (I : List TreeN) (hI : NodupL I) (g : TreeN → TreeR QStar)
    (H K : TreeN → TreeN → TreeR QStar) (hg : ∀ i, InL i I → 𝟘 < g i)
    (hb : ∀ i j, InL i I → InL j I → H i j ≤ K i j)
    (he : p3pLayerScore I g H = p3pLayerScore I g K) (r s : TreeN) (hr : InL r I) (hs : InL s I) : H r s = K r s := by
  have hz := p3p_layer_deficit I g H K
  rw [← he] at hz
  have hzero : p3pLayerScore I g (fun i j => K i j + -H i j) = 𝟘 := add_left_cancel (hz.trans (add_zero _).symm)
  have hn (i j : TreeN) (hi : InL i I) (hj : InL j I) : 𝟘 ≤ K i j + -H i j := by
    have h := TreeR.add_le_add_right (-H i j) (hb i j hi hj)
    rw [add_neg_cancel] at h
    exact h
  have hle := p3q_layer_point_lower I hI g (fun i j => K i j + -H i j) (fun i hi => TreeR.le_of_lt (hg i hi)) hn r s hr hs
  rw [hzero] at hle
  have hp := TreeR.mul_pos (hg r hr) (hg s hs)
  have hge := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) (hn r s hr hs)
  rw [mul_zero] at hge
  have hmul := TreeR.le_antisymm hle hge
  have hne : g r*g s ≠ 𝟘 := fun h => by
    rw [h] at hp
    exact TreeR.not_lt_of_le (TreeR.le_refl _) hp
  exact ((LocalStar.sub_eq_zero_iff _ _).1 (TreeR.eq_zero_of_mul_eq_zero_of_ne hne hmul)).symm

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "t" => p3pTransfer o b x ρ
local notation "H" => p3pRectangle o b x ρ
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "ev" => p3gTwice
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ

def p3qOddBound (T : V → V) : Prop :=
  ∀ n, H T (P (TreeN.succ (ev n))) (P (TreeN.succ (ev n))) ≤ S (P (ev n)) (fun _ => 𝟙)

theorem p3q_J_odd_bound : p3qOddBound o b x ρ J := by
  intro n
  rw [p3q_J_rectangle_odd]
  exact TreeR.le_refl _

theorem p3q_rectangle_compare (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3qOddBound o b x ρ T) (r s : TreeN) :
    H T (P r) (P s) ≤ H J (P r) (P s) := by
  rcases TreeN.lt_or_eq_or_gt r s with h | h | h
  · rw [p3q_J_rectangle_lt o b x ρ r s h]
    exact p3p_rectangle_column_bound o b x ρ T hi _ _ (p3g_prefix_nodup _)
  · subst s
    rcases p3i_index_cases r with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3q_J_rectangle_even]
      exact p3p_rectangle_column_bound o b x ρ T hi _ _ (p3g_prefix_nodup _)
    · rw [p3q_J_rectangle_odd]; exact ho n
  · rw [p3q_J_rectangle_gt o b x ρ r s h]
    exact p3p_rectangle_row_bound o b x ρ T hs hi _ _ (p3g_prefix_nodup _)

theorem p3q_score_layers (T : V → V) (m : TreeN) : p3oPairWeightedScore o b x ρ (P m) T =
    p3pLayerScore (P m) (p3qGap m d) (fun r s => H T (P (TreeN.succ r)) (P (TreeN.succ s))) := by
  rw [← p3p_actual_weighted_score o b x ρ (P m) T]
  exact p3q_actual_layer_identity m d (t T)

theorem p3q_score_optimal_of_odd (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3qOddBound o b x ρ T) (m : TreeN) :
    p3oPairWeightedScore o b x ρ (P m) T ≤ p3oPairWeightedScore o b x ρ (P m) J := by
  rw [p3q_score_layers o b x ρ T m,p3q_score_layers o b x ρ J m]
  exact p3p_layer_bound (P m) (p3qGap m d) _ _
    (fun r hr => TreeR.le_of_lt (p3q_response_gap_positive b x ρ m r ((p3g_prefix_mem _ _).1 hr)))
    (fun r s _ _ => p3q_rectangle_compare o b x ρ T hs hi ho _ _)

theorem p3q_score_equal_rectangles (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3qOddBound o b x ρ T) (m : TreeN)
    (he : p3oPairWeightedScore o b x ρ (P m) T = p3oPairWeightedScore o b x ρ (P m) J)
    (r s : TreeN) (hr : TreeN.PathLT r m) (hss : TreeN.PathLT s m) :
    H T (P (TreeN.succ r)) (P (TreeN.succ s)) = H J (P (TreeN.succ r)) (P (TreeN.succ s)) := by
  rw [p3q_score_layers o b x ρ T m,p3q_score_layers o b x ρ J m] at he
  exact p3q_layer_equal_point (P m) (p3g_prefix_nodup m) (p3qGap m d) _ _
    (fun i hi' => p3q_response_gap_positive b x ρ m i ((p3g_prefix_mem _ _).1 hi'))
    (fun i j _ _ => p3q_rectangle_compare o b x ρ T hs hi ho _ _) he r s ((p3g_prefix_mem _ _).2 hr) ((p3g_prefix_mem _ _).2 hss)

theorem p3q_score_equal_even_cut (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3qOddBound o b x ρ T) (m n : TreeN)
    (he : p3oPairWeightedScore o b x ρ (P m) T = p3oPairWeightedScore o b x ρ (P m) J)
    (hcut : TreeN.PathLE (ev (TreeN.succ n)) m) : p3oCutCompatible o b x ρ T (ev (TreeN.succ n)) := by
  have hr : TreeN.PathLT (TreeN.succ (ev n)) m := TreeN.lt_of_succ_le hcut
  have h := p3q_score_equal_rectangles o b x ρ T hs hi ho m he _ _ hr hr
  change H T (P (ev (TreeN.succ n))) (P (ev (TreeN.succ n))) = H J (P (ev (TreeN.succ n))) (P (ev (TreeN.succ n))) at h
  rw [p3q_J_rectangle_even] at h
  exact p3p_saturated_prefix_compatible o b x ρ T hs hi _ h

theorem p3q_odd_actual_approx_kernel (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) (n k : TreeN) :
    ∃ B : TreeN → TreeN → QStar,
      p3qRationalKernel (P (TreeN.succ (ev n))) B ∧
      ∀ i j, InL i (P (TreeN.succ (ev n))) → InL j (P (TreeN.succ (ev n))) →
        TreeR.RClose (c (T (u i)) j) (TreeR.ofQ (B i j)) (eps k) := by
  obtain ⟨B,hsk,hz,hclose⟩ := p3q_actual_skew_rat_approx o b x ρ (P (TreeN.succ (ev n))) T hs k
  exact ⟨B,p3q_odd_prefix_rational_kernel n B hsk hz,hclose⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3q_sum_point_le
#print axioms LocalStar.Rootless.p3q_layer_point_lower
#print axioms LocalStar.Rootless.p3q_layer_equal_point
#print axioms LocalStar.Rootless.p3qOddBound
#print axioms LocalStar.Rootless.p3q_J_odd_bound
#print axioms LocalStar.Rootless.p3q_rectangle_compare
#print axioms LocalStar.Rootless.p3q_score_layers
#print axioms LocalStar.Rootless.p3q_score_optimal_of_odd
#print axioms LocalStar.Rootless.p3q_score_equal_rectangles
#print axioms LocalStar.Rootless.p3q_score_equal_even_cut
#print axioms LocalStar.Rootless.p3q_odd_actual_approx_kernel
