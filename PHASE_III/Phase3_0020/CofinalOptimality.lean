import Phase3_0019.ParityObstruction
import Phase3_0020.DirectedContraction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "W" => p3sScore o b x ρ
local notation "P" => p3gPrefix
local notation "H" => p3pRectangle o b x ρ
local notation "ev" => p3gTwice
local notation "t" => p3pTransfer o b x ρ
local notation "S" => SComplex.sumRL
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ

def p3tCofinalOptimal (T : V → V) : Prop := ∀ k N : TreeN, ∃ m : TreeN, TreeN.PathLE N m ∧
  W J m ≤ W T m + TreeR.ofQ (eps (K := QStar) k)

theorem p3t_cofinal_equal_rectangles (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (r s : TreeN) :
    H T (P (TreeN.succ r)) (P (TreeN.succ s)) = H J (P (TreeN.succ r)) (P (TreeN.succ s)) := by
  let A := H T (P (TreeN.succ r)) (P (TreeN.succ s))
  let B := H J (P (TreeN.succ r)) (P (TreeN.succ s))
  let G := p3sGap b x ρ r*p3sGap b x ρ s
  have hzero : G*(B+ -A) ≤ 𝟘 := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    let N := TreeN.succ (TreeN.maxN (TreeN.succ r) (TreeN.succ s))
    obtain ⟨m,hm,hopt⟩ := ho k N
    have hr := TreeN.lt_of_le_of_lt (TreeN.le_maxN_left (TreeN.succ r) (TreeN.succ s)) (TreeN.lt_of_succ_le hm)
    have ht := TreeN.lt_of_le_of_lt (TreeN.le_maxN_right (TreeN.succ r) (TreeN.succ s)) (TreeN.lt_of_succ_le hm)
    have h := p3s_score_deficit_point o b x ρ T hs hi m r s hr ht
    change W T m + G*(B+ -A) ≤ W J m at h
    have hh := TreeR.add_le_add_left (-(W T m)) (TreeR.le_trans h hopt)
    simp only [← add_assoc,neg_add_cancel,zero_add] at hh
    rw [zero_add]
    exact hh
  have hAB : A ≤ B := p3q_rectangle_compare o b x ρ T hs hi (p3r_odd_bound o b x ρ T hs hi) _ _
  have hn := TreeR.add_le_add_right (-A) hAB
  rw [add_neg_cancel] at hn
  have hp : 𝟘 < G := TreeR.mul_pos (p3s_gap_pos b x ρ r) (p3s_gap_pos b x ρ s)
  have hg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hn
  rw [mul_zero] at hg
  have hz := TreeR.le_antisymm hzero hg
  have hne : G ≠ 𝟘 := fun he => by rw [he] at hp; exact TreeR.lt_irrefl _ hp
  exact ((LocalStar.sub_eq_zero_iff _ _).1 (TreeR.eq_zero_of_mul_eq_zero_of_ne hne hz)).symm

theorem p3t_cofinal_equal_even_cut (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) : p3oEvenCutCompatible o b x ρ T := by
  intro n
  cases n with
  | nil =>
    apply p3p_cut_compat_of_cross o b x ρ T hs
    intro i j h _
    exact False.elim (TreeN.not_lt_zero i h)
  | cons a n =>
    cases a
    have h := p3t_cofinal_equal_rectangles o b x ρ T hs hi ho (TreeN.succ (ev n)) (TreeN.succ (ev n))
    change H T (P (ev (TreeN.succ n))) (P (ev (TreeN.succ n))) = H J (P (ev (TreeN.succ n))) (P (ev (TreeN.succ n))) at h
    rw [p3q_J_rectangle_even] at h
    exact p3p_saturated_prefix_compatible o b x ρ T hs hi _ h

theorem p3t_cofinal_partner_transfer (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (n : TreeN) :
    t T (ev n) (TreeN.succ (ev n)) = 𝟙 := by
  let I := P (ev (TreeN.succ n))
  let i := ev n
  let j := TreeN.succ i
  have he := p3t_cofinal_equal_rectangles o b x ρ T hs hi ho j j
  change H T I I = H J I I at he
  rw [p3q_J_rectangle_even] at he
  have hI : NodupL I := p3g_prefix_nodup _
  have hiI : InL i I := (p3g_prefix_mem _ _).2 (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))
  have hjI : InL j I := (p3g_prefix_mem _ _).2 (TreeN.lt_succ_self _)
  have hsat := p3p_saturated_columns o b x ρ T hi I hI he i hiI
  have hc := p3t_cofinal_equal_even_cut o b x ρ T hs hi ho
  have hsum : S [j] (t T i) = S I (t T i) := SComplex.sumRL_sub_carrier
    (show NodupL [j] from ⟨fun h => h.elim,True.intro⟩) hI
    (fun k hk => by
      rcases hk with h | h
      · rw [h]; exact hjI
      · exact h.elim)
    (fun k _ hk => by
      unfold p3pTransfer
      rw [p3o_even_cut_column o b x ρ T hs hc n k (fun h => hk (Or.inl h)),zero_mul])
  rw [SComplex.sumRL_single,hsat] at hsum
  exact hsum

theorem p3t_cofinal_transfer_eq (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (i j : TreeN) :
    t T i j = t J i j := by
  have hc := p3t_cofinal_equal_even_cut o b x ρ T hs hi ho
  by_cases h : j = p3qPartner i
  · subst j
    rw [p3q_J_partner_transfer]
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3q_partner_even]; exact p3t_cofinal_partner_transfer o b x ρ T hs hi ho n
    · rw [p3q_partner_odd,p3p_transfer_symm o b x ρ T hs]
      exact p3t_cofinal_partner_transfer o b x ρ T hs hi ho n
  · rw [p3q_J_transfer_off o b x ρ i j h]
    unfold p3pTransfer
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3q_partner_even] at h
      rw [p3o_even_cut_column o b x ρ T hs hc n j h,zero_mul]
    · rw [p3q_partner_odd] at h
      rw [p3o_odd_cut_column o b x ρ T hs hc n j h,zero_mul]

theorem p3t_score_eq_of_transfers (T : V → V) (ht : ∀ i j, t T i j = t J i j) (n : TreeN) : W T n = W J n := by
  unfold p3sScore
  rw [← p3p_actual_weighted_score o b x ρ (P n) T,← p3p_actual_weighted_score o b x ρ (P n) J]
  unfold p3pWeightedScore p3pDoubleSum
  apply SComplex.sumRL_congr
  intro i hi
  apply SComplex.sumRL_congr
  intro j hj
  dsimp only; rw [ht i j]

theorem p3t_cofinal_iff_transfers (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) :
    p3tCofinalOptimal o b x ρ T ↔ ∀ i j, t T i j = t J i j := by
  constructor
  · intro h i j
    exact p3t_cofinal_transfer_eq o b x ρ T hs hi h i j
  · intro h k N
    refine ⟨N,TreeN.le_refl N,?_⟩
    rw [p3t_score_eq_of_transfers o b x ρ T h N]
    have he := TreeR.add_le_add_left (W J N) (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))
    rw [TreeR.ofQ_zero,add_zero] at he
    exact he

theorem p3t_cofinal_converges (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) :
    TreeR.ConvergesTo (W T) (p3sJLimit o b x ρ) := by
  have he : W T = W J := funext (p3t_score_eq_of_transfers o b x ρ T (p3t_cofinal_transfer_eq o b x ρ T hs hi ho))
  rw [he]
  exact p3s_J_limit_converges o b x ρ

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3tCofinalOptimal
#print axioms LocalStar.Rootless.p3t_cofinal_equal_rectangles
#print axioms LocalStar.Rootless.p3t_cofinal_equal_even_cut
#print axioms LocalStar.Rootless.p3t_cofinal_partner_transfer
#print axioms LocalStar.Rootless.p3t_cofinal_transfer_eq
#print axioms LocalStar.Rootless.p3t_score_eq_of_transfers
#print axioms LocalStar.Rootless.p3t_cofinal_iff_transfers
#print axioms LocalStar.Rootless.p3t_cofinal_converges
