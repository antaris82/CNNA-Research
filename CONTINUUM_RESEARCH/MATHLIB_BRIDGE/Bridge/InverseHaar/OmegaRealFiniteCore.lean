
import Bridge.InverseHaar.InverseHaarNativeBinding
import Bridge.InverseHaar.OmegaMeanFreeCore
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealFiniteCore.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealFiniteCore.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless
open LocalStar.Energy LocalStar.Ground

noncomputable section

theorem p96_inL_mem {α : Type} (x : α) (l : List α) :
    ListOps.InL x l ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨False.elim,fun h => (List.not_mem_nil h).elim⟩
  | cons a l ih =>
    change (x = a ∨ ListOps.InL x l) ↔ x ∈ a :: l
    rw [List.mem_cons,ih]

theorem p96_eval_sumL {α : Type} [DecidableEq α] (l : List α)
    (hl : ListOps.NodupL l) (f : α → QStar) :
    rationalValue (LocalStar.sumL l f) = ∑ a ∈ l.toFinset, rationalValue (f a) := by
  induction l with
  | nil => simp only [LocalStar.sumL_nil,rational_zero,List.toFinset_nil,Finset.sum_empty]
  | cons a l ih =>
    change (¬ ListOps.InL a l ∧ ListOps.NodupL l) at hl
    have ha : a ∉ l.toFinset := by
      intro h
      exact hl.1 ((p96_inL_mem a l).mpr (List.mem_toFinset.mp h))
    rw [LocalStar.sumL_cons,rational_add,ih hl.2,List.toFinset_cons,Finset.sum_insert ha]

def p96RealWeight (q : TreeN) (w : Word (Child q)) : ℝ :=
  rationalValue (omegaSectorCylinderWeight q (Word.depth w))

theorem p96_weight_pos (q : TreeN) (hq : (CSR.zero : QStar) < TField.natCast q)
    (w : Word (Child q)) : 0 < p96RealWeight q w := by
  have ha := omegaSectorCylinderWeight_pos q hq (Word.depth w)
  have he := (rational_le CSR.zero _).mp (TOField.le_of_lt ha)
  rw [rational_zero] at he
  refine lt_of_le_of_ne he ?_
  intro hn
  exact (TOField.ne_of_lt ha) (rational_injective (rational_zero.trans hn))

def p96MassCoeff (q : TreeN) (p : FinPot q) (w : Word (Child q)) : ℝ :=
  Real.sqrt (p96RealWeight q w) * rationalValue (p.fn w)

private theorem p96_coeff_zero_off_ball {q : TreeN} (p : FinPot q) (w : Word (Child q))
    (hw : w ∉ (Tfull q p.dep).verts.toFinset) : p96MassCoeff q p w = 0 := by
  have h : ¬ ListOps.InL w (Tfull q p.dep).verts :=
    fun h => hw (List.mem_toFinset.mpr ((p96_inL_mem w _).mp h))
  have hz := p.vanishFrom w (TreeN.succ_le_of_lt (not_mem_Tfull_lt h))
  rw [p96MassCoeff,hz,rational_zero,mul_zero]

def p96RealMassEmbed (q : TreeN) (p : FinPot q) : Coeff (Word (Child q)) :=
  ∑ w ∈ (Tfull q p.dep).verts.toFinset, lp.single 2 w (p96MassCoeff q p w)

theorem p96_real_embed_apply (q : TreeN) (p : FinPot q) (w : Word (Child q)) :
    p96RealMassEmbed q p w = p96MassCoeff q p w := by
  unfold p96RealMassEmbed
  rw [lp.coeFn_sum,Finset.sum_apply]
  classical
  by_cases hw : w ∈ (Tfull q p.dep).verts.toFinset
  · rw [Finset.sum_eq_single w]
    · exact lp.single_apply_self _ _ _
    · intro a ha han
      exact lp.single_apply_ne _ _ _ han.symm
    · exact fun h => (h hw).elim
  · rw [p96_coeff_zero_off_ball p w hw]
    apply Finset.sum_eq_zero
    intro a ha
    exact lp.single_apply_ne _ _ _ (fun h => hw (h ▸ ha))

theorem p96_real_embed_weighted_pair (q : TreeN) (hq : (CSR.zero : QStar) < TField.natCast q)
    (p r : FinPot q) :
    ⟪p96RealMassEmbed q p,p96RealMassEmbed q r⟫_ℝ = rationalValue (omegaHaarWeightedPair p r) := by
  rw [lp.inner_eq_tsum,omegaHaarWeightedPair_on p r p.vanishFrom,
    p96_eval_sumL _ (Tfull q p.dep).nodup]
  rw [tsum_eq_sum (s := (Tfull q p.dep).verts.toFinset)]
  · apply Finset.sum_congr rfl
    intro w _
    rw [p96_real_embed_apply,p96_real_embed_apply]
    rw [RCLike.inner_apply']
    change p96MassCoeff q p w * p96MassCoeff q r w =
      rationalValue ((omegaSectorCylinderWeight q (Word.depth w) * p.fn w) * r.fn w)
    rw [rational_mul,rational_mul,p96MassCoeff,p96MassCoeff]
    calc
      _ = Real.sqrt (p96RealWeight q w) ^ 2 * rationalValue (p.fn w) * rationalValue (r.fn w) := by ring
      _ = _ := by rw [Real.sq_sqrt (p96_weight_pos q hq w).le]; rfl
  · intro w hw
    rw [p96_real_embed_apply,p96_coeff_zero_off_ball p w hw,inner_zero_left]

theorem p96_real_embed_eq_iff (q : TreeN) (hq : (CSR.zero : QStar) < TField.natCast q)
    (p r : FinPot q) : p96RealMassEmbed q p = p96RealMassEmbed q r ↔ FinPot.Eqv p r := by
  constructor
  · intro h w
    have hc := congrArg (fun x : Coeff (Word (Child q)) => x w) h
    rw [p96_real_embed_apply,p96_real_embed_apply,p96MassCoeff,p96MassCoeff] at hc
    exact rational_injective (mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (p96_weight_pos q hq w))) hc)
  · intro h
    ext w
    rw [p96_real_embed_apply,p96_real_embed_apply,p96MassCoeff,p96MassCoeff,h w]

theorem p96_real_spectral_word (q : TreeN) (p : FinPot q) (c : Child q) (u : Word (Child q)) :
    p96RealMassEmbed q (omegaHaarSpectralPot p) (c::u) =
      eig (count q : ℝ) (count (Word.depth u)) * p96RealMassEmbed q p (c::u) := by
  rw [p96_real_embed_apply,p96_real_embed_apply,p96MassCoeff,p96MassCoeff]
  change Real.sqrt (p96RealWeight q (c::u)) *
      rationalValue (omegaHaarEnergyRate q (Word.depth u) * p.fn (c::u)) = _
  rw [rational_mul,native_rate]
  ring

theorem p96_real_inverse_word (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (p : FinPot (TreeN.succ b)) (c : Child (TreeN.succ b)) (u : Word (Child (TreeN.succ b))) :
    p96RealMassEmbed (TreeN.succ b) (p3coInverseSpectralPot p) (c::u) =
      inverseValue (count (TreeN.succ b)) (count (Word.depth u)) *
        p96RealMassEmbed (TreeN.succ b) p (c::u) := by
  rw [p96_real_embed_apply,p96_real_embed_apply,p96MassCoeff,p96MassCoeff]
  change Real.sqrt (p96RealWeight (TreeN.succ b) (c::u)) *
      rationalValue (TField.inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) * p.fn (c::u)) = _
  rw [rational_mul,native_inverse_rate b (Word.depth u) hb]
  ring

def p96RealMeanFreeCore (q : TreeN) := {p : FinPot q // OmegaHaarFiniteBalanced p ∧ p.fn [] = CSR.zero}

def p96RealMeanFreeCompletion (q : TreeN) : Submodule ℝ (Coeff (Word (Child q))) :=
  (Submodule.span ℝ (Set.range (fun p : p96RealMeanFreeCore q => p96RealMassEmbed q p.val))).topologicalClosure

def p96RealMeanFreeEmbed (q : TreeN) (p : p96RealMeanFreeCore q) : p96RealMeanFreeCompletion q :=
  ⟨p96RealMassEmbed q p.val, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self p))⟩

theorem p96_real_meanFree_embed_inner (q : TreeN) (hq : (CSR.zero : QStar) < TField.natCast q)
    (p r : p96RealMeanFreeCore q) :
    ⟪p96RealMeanFreeEmbed q p,p96RealMeanFreeEmbed q r⟫_ℝ =
      rationalValue (omegaHaarWeightedPair p.val r.val) :=
  p96_real_embed_weighted_pair q hq p.val r.val

end

end CNNAComparison.InverseHaar
