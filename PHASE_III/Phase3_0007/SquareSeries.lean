import Phase3_0007.ChainCoordinates

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

open PolyId

private theorem p3g_alg_sqdist_cert : polyCheck (((PE.var TreeN.zero) + -(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + (-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (PE.var (TreeN.succ TreeN.zero)))) (((PE.var (TreeN.succ TreeN.zero)) + -(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + (-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (PE.var TreeN.zero))) = true := by decide +kernel
private theorem p3g_alg_sqdist (a b c : TreeR QStar) : (a + -c) + (-c + b) = (b + -c) + (-c + a) :=
  polyCheck_sound (ρ := lookup [a,b,c]) p3g_alg_sqdist_cert


def p3gPartial (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (c : TreeN → TreeR QStar) (n : TreeN) : R174Vector o :=
  p3bFiniteLinearSum o (p3gPrefix n) (p3fUnitIncrement o b π) c

def p3gSquareSum (c : TreeN → TreeR QStar) (n : TreeN) : TreeR QStar :=
  SComplex.sumRL (p3gPrefix n) (fun i => c i*c i)

theorem p3g_partial_cross (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : TreeN → TreeR QStar) (n m : TreeN) (h : TreeN.PathLE n m) :
    omegaHaarCompletion_pair o (p3gPartial o b (x::ρ) c m) (p3gPartial o b (x::ρ) c n) = p3gSquareSum c n := by
  unfold p3gPartial p3gSquareSum
  rw [p3b_finite_linear_sum_pair o (p3gPrefix n)]
  apply SComplex.sumRL_congr
  intro i hi
  rw [omegaHaarCompletion_pair_comm o (p3bFiniteLinearSum o (p3gPrefix m) (p3fUnitIncrement o b (x::ρ)) c)
    (p3fUnitIncrement o b (x::ρ) i),p3f_unit_coefficient o b x ρ (p3gPrefix m) (p3g_prefix_nodup m) c i
      ((p3g_prefix_mem m i).mpr (TreeN.lt_of_lt_of_le ((p3g_prefix_mem n i).mp hi) h))]

theorem p3g_partial_sqdist (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : TreeN → TreeR QStar) (n m : TreeN) (h : TreeN.PathLE n m) :
    r73HaarSqDist o (p3gPartial o b (x::ρ) c m) (p3gPartial o b (x::ρ) c n) = p3gSquareSum c m + -p3gSquareSum c n := by
  let A := p3gPartial o b (x::ρ) c m
  let B := p3gPartial o b (x::ρ) c n
  have ha : omegaHaarCompletion_pair o A A = p3gSquareSum c m := p3g_partial_cross o b x ρ c m m (TreeN.le_refl m)
  have hb : omegaHaarCompletion_pair o B B = p3gSquareSum c n := p3g_partial_cross o b x ρ c n n (TreeN.le_refl n)
  have hc : omegaHaarCompletion_pair o A B = p3gSquareSum c n := p3g_partial_cross o b x ρ c n m h
  have hd : omegaHaarCompletion_pair o B A = p3gSquareSum c n := (omegaHaarCompletion_pair_comm o B A).trans hc
  change omegaHaarCompletion_energy o (omegaHaarCompletion_difference o A B) = _
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,ha,hb,hc,hd,add_neg_cancel,neg_zero,add_zero]

theorem p3g_sqdist_symm (o : OmegaNode TreeN.zero) (A B : R174Vector o) : r73HaarSqDist o A B = r73HaarSqDist o B A := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left]
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  rw [omegaHaarCompletion_pair_comm o B A]
  exact p3g_alg_sqdist _ _ _

def p3gSquareTail (c : TreeN → TreeR QStar) (μ : TreeN → TreeN) : Prop :=
  ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE n m →
    p3gSquareSum c m + -p3gSquareSum c n ≤ TreeR.ofQ (eps (K := QStar) k)

theorem p3g_series_cauchy (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : TreeN → TreeR QStar) (μ : TreeN → TreeN) (h : p3gSquareTail c μ) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned o (p3gPartial o b (x::ρ) c n)) μ := by
  apply (r73_haarCauchy_iff_sqDist o _ μ).2
  intro k n m hn hm
  rcases TreeN.lt_or_eq_or_gt n m with hlt | he | hgt
  · rw [p3g_sqdist_symm o,p3g_partial_sqdist o b x ρ c n m (TreeN.le_of_lt hlt)]
    exact h k n m hn (TreeN.le_of_lt hlt)
  · subst m
    rw [p3g_partial_sqdist o b x ρ c n n (TreeN.le_refl n)]
    exact h k n n hn (TreeN.le_refl n)
  · rw [p3g_partial_sqdist o b x ρ c m n (TreeN.le_of_lt hgt)]
    exact h k m n hm (TreeN.le_of_lt hgt)

theorem p3g_named_square_tail_complete (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : TreeN → CSeq QStar) (μ : TreeN → TreeN) (h : p3gSquareTail (fun i => TreeR.mkR (c i)) μ) :
    ∃ L : R174Vector o, OmegaHaarCompletionConverges o (p3gPartial o b (x::ρ) (fun i => TreeR.mkR (c i))) L :=
  p3f_named_series_complete o b (x::ρ) p3gPrefix c μ (p3g_series_cauchy o b x ρ _ μ h)

theorem p3g_pair_eventually_constant (p : OmegaNode TreeN.zero)
    (V : TreeN → OmegaHaarNamedEnergyCompletion p) (L Z : OmegaHaarNamedEnergyCompletion p)
    (hL : OmegaHaarCompletionConverges p V L)
    (c : TreeR QStar) (N : TreeN)
    (hZ : ∀ n, TreeN.PathLE N n → omegaHaarCompletion_pair p Z (V n) = c) : omegaHaarCompletion_pair p Z L = c := by
  obtain ⟨B,hB⟩ := TreeR.archimedean (omegaHaarCompletion_pair p Z Z)
  let C : QStar := natCast B
  have hC : (𝟘 : QStar) ≤ C := TOField.natCast_nonneg B
  have hZB : omegaHaarCompletion_pair p Z Z ≤ TreeR.ofQ C := TreeR.le_of_lt hB
  apply CRing.eq_of_add_neg_eq_zero
  apply (omegaReal_square_eq_zero_iff _).1
  apply TreeR.le_antisymm _ (omegaReal_square_nonneg _)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let j := omegaCylinderTraceModulus C k
  obtain ⟨M,hn⟩ := (r73_haarConverges_iff_sqDist p V L).1 hL j
  let n := TreeN.maxN N M
  let X := omegaHaarCompletion_difference p L (V n)
  have he : omegaHaarCompletion_pair p Z X = omegaHaarCompletion_pair p Z L + -c := by
    unfold X
    rw [omegaHaarCompletion_pair_difference_right,hZ n (TreeN.le_maxN_left _ _)]
  have hc := r61C_haarPair_cauchySchwarz p Z X
  rw [he,omegaHaarCompletion_pair_self p X] at hc
  have hsmall : omegaHaarCompletion_energy p X ≤ TreeR.ofQ (eps (K := QStar) j) := hn n (TreeN.le_maxN_right _ _)
  have h1 := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg p Z) hsmall
  have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)) hZB
  rw [mul_comm (TreeR.ofQ (eps j)) (omegaHaarCompletion_pair p Z Z),mul_comm (TreeR.ofQ (eps j)) (TreeR.ofQ C),← TreeR.ofQ_mul] at h2
  have h3 := omegaCylinderTraceModulus_bound C hC k j (TreeN.le_refl j)
  have h4 : eps (K := QStar) k * eps k ≤ eps k := by
    have hh := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
    rw [mul_one] at hh
    exact hh
  rw [zero_add]
  exact TreeR.le_trans hc (TreeR.le_trans h1 (TreeR.le_trans h2 (TreeR.ofQ_le_ofQ (TOField.le_trans h3 h4))))


theorem p3g_series_limit_coefficient (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : TreeN → TreeR QStar) (L : R174Vector o) (h : OmegaHaarCompletionConverges o (p3gPartial o b (x::ρ) c) L) (i : TreeN) :
    omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) L = c i := by
  apply p3g_pair_eventually_constant o _ L _ h (c i) (TreeN.succ i)
  intro n hn
  exact p3f_unit_coefficient o b x ρ (p3gPrefix n) (p3g_prefix_nodup n) c i ((p3g_prefix_mem n i).mpr (TreeN.lt_of_succ_le hn))

theorem p3g_series_coefficient_unique (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c d : TreeN → TreeR QStar) (L M : R174Vector o)
    (hc : OmegaHaarCompletionConverges o (p3gPartial o b (x::ρ) c) L)
    (hd : OmegaHaarCompletionConverges o (p3gPartial o b (x::ρ) d) M) : L = M ↔ c = d := by
  constructor
  · intro h
    subst M
    funext i
    rw [← p3g_series_limit_coefficient o b x ρ c L hc i,← p3g_series_limit_coefficient o b x ρ d L hd i]
  · intro h
    subst d
    exact omegaHaarCompletion_limit_unique o _ L M hc hd

theorem p3g_ancestor_residual_pair_finite_sum (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (F : List TreeN) (c : TreeN → TreeR QStar) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π))
      (p3bFiniteLinearSum o F (p3fUnitIncrement o b π) c) = 𝟘 := by
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro i hi
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm o
    (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π)) (p3bPathIncrement o b π i),
    p3d_ancestor_residual_pair_increment,mul_zero,mul_zero]

theorem p3g_ancestor_residual_pair_series (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (F : TreeN → List TreeN) (c : TreeN → TreeN → TreeR QStar) (L : R174Vector o)
    (h : OmegaHaarCompletionConverges o (fun n => p3bFiniteLinearSum o (F n) (p3fUnitIncrement o b π) (c n)) L) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π)) L = 𝟘 :=
  p3f_pair_zero_of_strong_limit o _ L _ h (fun n => p3g_ancestor_residual_pair_finite_sum o b π (F n) (c n))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3gPartial
#print axioms LocalStar.Rootless.p3gSquareSum
#print axioms LocalStar.Rootless.p3g_partial_cross
#print axioms LocalStar.Rootless.p3g_partial_sqdist
#print axioms LocalStar.Rootless.p3g_sqdist_symm
#print axioms LocalStar.Rootless.p3gSquareTail
#print axioms LocalStar.Rootless.p3g_series_cauchy
#print axioms LocalStar.Rootless.p3g_named_square_tail_complete
#print axioms LocalStar.Rootless.p3g_pair_eventually_constant
#print axioms LocalStar.Rootless.p3g_series_limit_coefficient
#print axioms LocalStar.Rootless.p3g_series_coefficient_unique
#print axioms LocalStar.Rootless.p3g_ancestor_residual_pair_finite_sum
#print axioms LocalStar.Rootless.p3g_ancestor_residual_pair_series
