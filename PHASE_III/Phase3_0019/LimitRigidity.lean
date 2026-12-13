import Phase3_0019.TransferCompletion
import Phase3_0016.DirectedRigidity
import Rootless_Global.G0j49FiniteEdgeEnergyConvergence
import TreeAnalysis.ApproxClosure

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "P" => p3gPrefix
local notation "S" => SComplex.sumRL

theorem p3s_eventual_compare (f g : TreeN → TreeR QStar) (L M : TreeR QStar)
    (hf : TreeR.ConvergesTo f L) (hg : TreeR.ConvergesTo g M) (N : TreeN)
    (h : ∀ n, TreeN.PathLE N n → f n ≤ g n) : L ≤ M := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨Nf,hfN⟩ := hf (TreeN.succ k)
  obtain ⟨Ng,hgN⟩ := hg (TreeN.succ k)
  let n := TreeN.maxN N (TreeN.maxN Nf Ng)
  have hn := TreeN.le_maxN_right N (TreeN.maxN Nf Ng)
  have h1 := (hfN n (TreeN.le_trans (TreeN.le_maxN_left Nf Ng) hn)).2
  have h2 := (hgN n (TreeN.le_trans (TreeN.le_maxN_right Nf Ng) hn)).1
  have h3 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) (h n (TreeN.le_maxN_left _ _))
  have h4 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) h2
  have h5 := TreeR.le_trans h1 (TreeR.le_trans h3 h4)
  rw [add_assoc,← TreeR.ofQ_add,eps_succ_add] at h5
  exact h5

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "W" => p3sScore o b x ρ
local notation "H" => p3pRectangle o b x ρ
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "ev" => p3gTwice

def p3sGap (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (i : TreeN) : TreeR QStar :=
    TreeR.ofQ (p3fIncrementQ b (x::ρ) i) + -TreeR.ofQ (p3fIncrementQ b (x::ρ) (TreeN.succ i))

theorem p3s_gap_pos (i : TreeN) : (𝟘 : TreeR QStar) < p3sGap b x ρ i := by
  have h := TreeR.add_lt_add_right (-d (TreeN.succ i)) (p3n_increment_decreases b x ρ i (TreeN.succ i) (TreeN.lt_succ_self i))
  rw [add_neg_cancel] at h
  exact h

theorem p3s_gap_interior (m i : TreeN) (hi : TreeN.PathLT (TreeN.succ i) m) :
    p3qGap m d i = p3sGap b x ρ i := by
  unfold p3qGap p3qTruncWeight p3sGap
  rw [ite_eq_left (TreeN.lt_trans (TreeN.lt_succ_self i) hi),ite_eq_left hi]

theorem p3s_score_deficit_point (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (m r s : TreeN)
    (hr : TreeN.PathLT (TreeN.succ r) m) (ht : TreeN.PathLT (TreeN.succ s) m) :
    W T m + (p3sGap b x ρ r*p3sGap b x ρ s)*
      (H J (P (TreeN.succ r)) (P (TreeN.succ s)) + -H T (P (TreeN.succ r)) (P (TreeN.succ s))) ≤ W J m := by
  let g := p3qGap m d
  let A := fun i j => H T (P (TreeN.succ i)) (P (TreeN.succ j))
  let B := fun i j => H J (P (TreeN.succ i)) (P (TreeN.succ j))
  let F := fun i j => B i j + -A i j
  have hn : ∀ i j, InL i (P m) → InL j (P m) → 𝟘 ≤ F i j := by
    intro i j _ _
    have h := TreeR.add_le_add_right (-A i j) (p3q_rectangle_compare o b x ρ T hs hi (p3r_odd_bound o b x ρ T hs hi) (TreeN.succ i) (TreeN.succ j))
    change A i j + -A i j ≤ B i j + -A i j at h
    rw [add_neg_cancel] at h
    exact h
  have h := p3q_layer_point_lower (P m) (p3g_prefix_nodup m) g F
    (fun i hmi => TreeR.le_of_lt (p3q_response_gap_positive b x ρ m i ((p3g_prefix_mem _ _).1 hmi))) hn r s
    ((p3g_prefix_mem _ _).2 (TreeN.lt_trans (TreeN.lt_succ_self r) hr))
    ((p3g_prefix_mem _ _).2 (TreeN.lt_trans (TreeN.lt_succ_self s) ht))
  have he := p3p_layer_deficit (P m) g A B
  change p3pLayerScore (P m) g A + p3pLayerScore (P m) g F = p3pLayerScore (P m) g B at he
  have heT : W T m = p3pLayerScore (P m) g A := p3q_score_layers o b x ρ T m
  have heJ : W J m = p3pLayerScore (P m) g B := p3q_score_layers o b x ρ J m
  have h' := TreeR.add_le_add_left (W T m) h
  rw [heT,he,← heJ,← heT] at h'
  change W T m + (p3qGap m d r*p3qGap m d s)*F r s ≤ W J m at h'
  rw [p3s_gap_interior b x ρ m r hr,p3s_gap_interior b x ρ m s ht] at h'
  exact h'

theorem p3s_limit_deficit_point (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (L : TreeR QStar) (hL : TreeR.ConvergesTo (W T) L)
    (r s : TreeN) : L + (p3sGap b x ρ r*p3sGap b x ρ s)*
      (H J (P (TreeN.succ r)) (P (TreeN.succ s)) + -H T (P (TreeN.succ r)) (P (TreeN.succ s))) ≤ p3sJLimit o b x ρ := by
  let D := (p3sGap b x ρ r*p3sGap b x ρ s)*
    (H J (P (TreeN.succ r)) (P (TreeN.succ s)) + -H T (P (TreeN.succ r)) (P (TreeN.succ s)))
  let N := TreeN.succ (TreeN.maxN (TreeN.succ r) (TreeN.succ s))
  apply p3s_eventual_compare (fun m => W T m + D) (W J) (L+D) _
    (TreeR.converges_add hL (omegaRealConverges_constant D)) (p3s_J_limit_converges o b x ρ) N
  intro m hm
  have h1 := TreeN.lt_of_le_of_lt (TreeN.le_maxN_left (TreeN.succ r) (TreeN.succ s)) (TreeN.lt_of_succ_le hm)
  have h2 := TreeN.lt_of_le_of_lt (TreeN.le_maxN_right (TreeN.succ r) (TreeN.succ s)) (TreeN.lt_of_succ_le hm)
  exact p3s_score_deficit_point o b x ρ T hs hi m r s h1 h2

theorem p3s_limit_equal_rectangles (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (hL : TreeR.ConvergesTo (W T) (p3sJLimit o b x ρ)) (r s : TreeN) :
    H T (P (TreeN.succ r)) (P (TreeN.succ s)) = H J (P (TreeN.succ r)) (P (TreeN.succ s)) := by
  let A := H T (P (TreeN.succ r)) (P (TreeN.succ s))
  let B := H J (P (TreeN.succ r)) (P (TreeN.succ s))
  let G := p3sGap b x ρ r*p3sGap b x ρ s
  let L := p3sJLimit o b x ρ
  have h := p3s_limit_deficit_point o b x ρ T hs hi L hL r s
  change L+G*(B+ -A) ≤ L at h
  have h' := TreeR.add_le_add_left (-L) h
  rw [← add_assoc,neg_add_cancel,zero_add] at h'
  have hAB : A ≤ B := p3q_rectangle_compare o b x ρ T hs hi (p3r_odd_bound o b x ρ T hs hi) _ _
  have hn := TreeR.add_le_add_right (-A) hAB
  rw [add_neg_cancel] at hn
  have hp : 𝟘 < G := TreeR.mul_pos (p3s_gap_pos b x ρ r) (p3s_gap_pos b x ρ s)
  have hg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hn
  rw [mul_zero] at hg
  have hz := TreeR.le_antisymm h' hg
  have hne : G ≠ 𝟘 := fun he => by rw [he] at hp; exact TreeR.lt_irrefl _ hp
  exact ((LocalStar.sub_eq_zero_iff _ _).1 (TreeR.eq_zero_of_mul_eq_zero_of_ne hne hz)).symm

theorem p3s_limit_equal_even_cut (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (hL : TreeR.ConvergesTo (W T) (p3sJLimit o b x ρ)) : p3oEvenCutCompatible o b x ρ T := by
  intro n
  cases n with
  | nil =>
    apply p3p_cut_compat_of_cross o b x ρ T hs
    intro i j h _
    exact False.elim (TreeN.not_lt_zero i h)
  | cons u n =>
    cases u
    have h := p3s_limit_equal_rectangles o b x ρ T hs hi hL (TreeN.succ (ev n)) (TreeN.succ (ev n))
    change H T (P (ev (TreeN.succ n))) (P (ev (TreeN.succ n))) = H J (P (ev (TreeN.succ n))) (P (ev (TreeN.succ n))) at h
    rw [p3q_J_rectangle_even] at h
    exact p3p_saturated_prefix_compatible o b x ρ T hs hi _ h

theorem p3s_limit_directed_unique (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (hL : TreeR.ConvergesTo (W T) (p3sJLimit o b x ρ))
    (hd : p3pDirectedCompatible o b x ρ T) (X : V) : T X = J X :=
  p3p_directed_unique o b x ρ T hs (p3s_limit_equal_even_cut o b x ρ T hs hi hL) hd X

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3s_eventual_compare
#print axioms LocalStar.Rootless.p3sGap
#print axioms LocalStar.Rootless.p3s_gap_pos
#print axioms LocalStar.Rootless.p3s_gap_interior
#print axioms LocalStar.Rootless.p3s_score_deficit_point
#print axioms LocalStar.Rootless.p3s_limit_deficit_point
#print axioms LocalStar.Rootless.p3s_limit_equal_rectangles
#print axioms LocalStar.Rootless.p3s_limit_equal_even_cut
#print axioms LocalStar.Rootless.p3s_limit_directed_unique
