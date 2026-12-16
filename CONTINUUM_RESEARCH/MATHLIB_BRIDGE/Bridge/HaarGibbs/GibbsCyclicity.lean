import Bridge.HaarGibbs.GibbsMoments
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate GibbsCyclicity.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.GibbsCyclicity.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators Topology

namespace CNNAComparison.HaarGibbs

open Function Filter

noncomputable section

theorem prefixAdjoint_unit_prefix {q : ℕ} (u : List (Fin q)) (i : WordIndex q) :
    (prefixOp u).adjoint (unitWord (prefixIndex u i)) = unitWord i := by
  ext j
  rw [prefix_adjoint_at]
  by_cases h : j = i
  · subst j
    simp only [unitWord,lp.single_apply_self]
  · have hn : prefixIndex u j ≠ prefixIndex u i := fun h' => h (prefixIndex_injective u h')
    rw [unitWord,unitWord,lp.single_apply_ne _ _ _ hn,lp.single_apply_ne _ _ _ h]

theorem prefixAdjoint_unit_off {q : ℕ} (u : List (Fin q)) (i : WordIndex q)
    (hi : i ∉ Set.range (prefixIndex u)) : (prefixOp u).adjoint (unitWord i) = 0 := by
  ext j
  rw [prefix_adjoint_at,unitWord,lp.single_apply_ne _ _ _ (fun h => hi ⟨j,h⟩)]
  rfl

theorem gibbs_prefix_cyclic {q : ℕ} (r : ℝ) (u : List (Fin q))
    (A : WordHilbert q →L[ℂ] WordHilbert q) :
    gibbs r ((prefixOp u).comp A) = ((r^u.length : ℝ) : ℂ) * gibbs r (A.comp (prefixOp u)) := by
  unfold gibbs
  have hs : Function.support (gibbsTerm r ((prefixOp u).comp A)) ⊆ Set.range (prefixIndex u) := by
    intro i hi
    by_contra hn
    apply hi
    rw [gibbsTerm,inner_unitWord,ContinuousLinearMap.comp_apply,prefixOp_off _ _ _ hn,mul_zero]
  rw [← (prefixIndex_injective u).tsum_eq hs,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [gibbsTerm,gibbsTerm,inner_unitWord,inner_unitWord,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,prefixOp_at,prefix_unitWord,probability_prefix,Complex.ofReal_mul,mul_assoc]

theorem gibbs_adjoint_prefix_cyclic {q : ℕ} (r : ℝ) (u : List (Fin q))
    (A : WordHilbert q →L[ℂ] WordHilbert q) :
    gibbs r (A.comp (prefixOp u).adjoint) =
      ((r^u.length : ℝ) : ℂ) * gibbs r (((prefixOp u).adjoint).comp A) := by
  unfold gibbs
  have hs : Function.support (gibbsTerm r (A.comp (prefixOp u).adjoint)) ⊆ Set.range (prefixIndex u) := by
    intro i hi
    by_contra hn
    apply hi
    rw [gibbsTerm,ContinuousLinearMap.comp_apply,prefixAdjoint_unit_off _ _ hn,map_zero,inner_zero_right,mul_zero]
  rw [← (prefixIndex_injective u).tsum_eq hs,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [gibbsTerm,gibbsTerm,inner_unitWord,inner_unitWord,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,prefixAdjoint_unit_prefix,prefix_adjoint_at,probability_prefix,
    Complex.ofReal_mul,mul_assoc]

theorem gibbs_word_kms_balance {q : ℕ} (r : ℝ) (u v : List (Fin q))
    (A : WordHilbert q →L[ℂ] WordHilbert q) :
    ((r^v.length : ℝ) : ℂ) * gibbs r ((wordMonomial u v).comp A) =
      ((r^u.length : ℝ) : ℂ) * gibbs r (A.comp (wordMonomial u v)) := by
  unfold wordMonomial
  rw [ContinuousLinearMap.comp_assoc,gibbs_prefix_cyclic,← ContinuousLinearMap.comp_assoc,
    gibbs_adjoint_prefix_cyclic,mul_left_comm,ContinuousLinearMap.comp_assoc]

theorem gibbs_vacuum_mass {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) :
    gibbs r (vacuum (q := q)) = 1 - (q : ℂ)*(r : ℂ) := by
  let G := gibbsFunctional hq r hr ht
  change G (vacuum (q := q)) = _
  rw [vacuum,map_sub,map_sum]
  change gibbs r (ContinuousLinearMap.id ℂ _) - ∑ a : Fin q, gibbs r (wordMonomial [a] [a]) = _
  rw [gibbs_identity hq r hr ht]
  simp only [gibbs_monomial hq r hr ht,moment,ite_true,List.length_singleton,pow_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem finite_gibbs_does_not_kill_vacuum {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) :
    0 < (gibbs r (vacuum (q := q))).re := by
  rw [gibbs_vacuum_mass hq r hr ht,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,Complex.ofReal_re,zero_mul,sub_zero]
  exact sub_pos.mpr ht

theorem finite_gibbs_no_vacuum_quotient {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1)
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (Q : (WordHilbert q →L[ℂ] WordHilbert q) →ₗ[ℂ] A) (hv : Q vacuum = 0)
    (φ : A →ₗ[ℂ] ℂ) : ¬ (∀ W, gibbs r W = φ (Q W)) := by
  intro h
  have hh := h vacuum
  rw [hv,map_zero] at hh
  have hp := finite_gibbs_does_not_kill_vacuum hq r hr ht
  rw [hh,Complex.zero_re] at hp
  exact (lt_irrefl _) hp

theorem critical_vacuum_balance (q : ℕ) (hq : 1 < q) :
    Tendsto (fun β : ℝ => (1 : ℝ) - (q : ℝ)*stepFactor q β) (𝓝[>]1) (𝓝 0) := by
  have hc : Continuous (fun β : ℝ => (1 : ℝ) - (q : ℝ)*stepFactor q β) := by
    unfold stepFactor
    fun_prop
  have h := hc.continuousWithinAt (s := Set.Ioi (1 : ℝ)) (x := 1)
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
  change Tendsto _ _ (𝓝 (1 - (q : ℝ)*stepFactor q 1)) at h
  rwa [stepFactor_critical q hq,mul_inv_cancel₀ hn,sub_self] at h

end

end CNNAComparison.HaarGibbs
