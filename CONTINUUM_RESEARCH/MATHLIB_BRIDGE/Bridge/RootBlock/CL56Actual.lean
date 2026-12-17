import Bridge.RootBlock.CL56Gram
import Bridge.RealEvaluation
import Bridge.FiniteIndexPort
import Phase3_0099.RankFamilyBridge
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/4e2a7a463acf4fa5b9948ef91b1a21ea/CL56Actual.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56Actual.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped BigOperators
open LocalStar LocalStar.Rootless Energy FTree Ground
open CSR CRing TField TOField TreeR
open CNNAComparison

namespace CL56

noncomputable section

abbrev arity (b : TreeN) : ℕ := IndexPort.count (r248Arity b)
abbrev nminus (b : TreeN) : ℕ := IndexPort.count (TreeN.succ b)
abbrev kids (b : TreeN) : Type := Child (r248Arity b)

private theorem evaluated_natCast (b : TreeN) :
    rationalValue (TField.natCast (K := QStar) b) = (IndexPort.count b : ℝ) := by
  induction b with
  | nil =>
    change rationalValue (𝟘 : QStar) = ((0 : ℕ) : ℝ)
    simpa only [Nat.cast_zero] using rational_zero
  | cons a b ih =>
    cases a
    change rationalValue ((𝟙 : QStar) + TField.natCast b) = ((IndexPort.count b + 1 : ℕ) : ℝ)
    rw [rational_add, rational_one, ih, Nat.cast_add, Nat.cast_one, _root_.add_comm]

private theorem evaluated_inv_m (b : TreeN) :
    rationalValue (TField.inv (r249M b)) = ((nminus b : ℕ) : ℝ)⁻¹ := by
  have e := congrArg rationalValue (TField.inv_mul_cancel'
    (TField.natCast_succ_ne_zero (K := QStar) b))
  rw [rational_mul,rational_one,evaluated_natCast] at e
  rw [← one_div]
  apply (eq_div_iff (by change ((IndexPort.count b + 1 : ℕ) : ℝ) ≠ 0; positivity : (nminus b : ℝ) ≠ 0)).2
  exact e

def eta (o : OmegaNode TreeN.zero) (b : TreeN) (j : Fin (arity b)) : R174Vector o :=
  r249Eta o b [IndexPort.decode j]

theorem eta_pair (o : OmegaNode TreeN.zero) (b : TreeN) (i j : Fin (arity b)) :
    realValue (omegaHaarCompletion_pair o (eta o b i) (eta o b j)) = gram (arity b : ℝ) i j := by
  have hm : (arity b : ℝ) - 1 = (nminus b : ℝ) := by
    change (((nminus b + 1 : ℕ)) : ℝ) - 1 = _
    rw [Nat.cast_add, Nat.cast_one, _root_.add_sub_cancel_right]
  have hn : (nminus b : ℝ) ≠ 0 := by
    change ((IndexPort.count b + 1 : ℕ) : ℝ) ≠ 0
    positivity
  simp only [eta, p3cw_eta_root_pair,real_ofQ,gram,hm]
  by_cases h : i = j
  · subst j
    rw [r249_amp_selected,rational_one,ite_eq_left rfl]
    have hp : (arity b : ℝ) = (nminus b : ℝ) + 1 := by exact_mod_cast (rfl : arity b = nminus b + 1)
    rw [hp]
    field_simp
    ring
  · have h' : IndexPort.decode j ≠ (IndexPort.decode i : kids b) := by
      intro e
      exact h ((IndexPort.encode_decode i).symm.trans ((congrArg IndexPort.encode e.symm).trans
        (IndexPort.encode_decode j)))
    rw [r249_amp_other b _ _ h',rational_neg,evaluated_inv_m,ite_eq_right h,zero_div,zero_sub,one_div]

theorem eta_rank_one (o : OmegaNode TreeN.zero) (b : TreeN) (c : kids b) (x : R174Vector o) :
    r181ResponseEval o (p3kAncestorRankExpr o b c []) x =
      omegaHaarCompletion_scale o (omegaHaarCompletion_pair o (r249Eta o b [c]) x) (r249Eta o b [c]) := by
  have h := p3cw_eta_rank_normalized o b c []
  rw [p3cw_eta_root_pair,r249_amp_selected,TreeR.ofQ_one,CSR.mul_one] at h
  rw [p3cw_eta_rank_actual,h,CSR.one_mul]

def rootProj (o : OmegaNode TreeN.zero) (b : TreeN) (c : kids b) (x : R174Vector o) :
    R174Vector o := r181ResponseEval o (p3kAncestorRankExpr o b c []) x

theorem actual_pair_commutator (o : OmegaNode TreeN.zero) (b : TreeN)
    (i j : kids b) (x : R174Vector o) :
    let vi := r249Eta o b [i]
    let vj := r249Eta o b [j]
    let B := omegaHaarCompletion_pair o
    let S := omegaHaarCompletion_scale o
    omegaHaarCompletion_difference o (rootProj o b i (rootProj o b j x))
        (rootProj o b j (rootProj o b i x)) =
      omegaHaarCompletion_difference o (S (B vj x * B vi vj) vi) (S (B vi x * B vi vj) vj) := by
  dsimp only
  simp only [rootProj,eta_rank_one,omegaHaarCompletion_pair_scale_right]
  rw [omegaHaarCompletion_pair_comm o (r249Eta o b [j]) (r249Eta o b [i])]

def weightedEta (o : OmegaNode TreeN.zero) (b : TreeN) :
    (n : ℕ) → (Fin n → Fin (arity b)) → (Fin n → ℝ) → R174Vector o
  | 0, _, _ => omegaHaarCompletion_zero o
  | n+1, f, a => omegaHaarCompletion_add o
      (omegaHaarCompletion_scale o (realInput (a 0)) (eta o b (f 0)))
      (weightedEta o b n (fun i => f i.succ) (fun i => a i.succ))

theorem weighted_eta_pair (o : OmegaNode TreeN.zero) (b : TreeN) (n : ℕ)
    (f : Fin n → Fin (arity b)) (a : Fin n → ℝ) (i : Fin (arity b)) :
    realValue (omegaHaarCompletion_pair o (eta o b i) (weightedEta o b n f a)) =
      ∑ j, gram (arity b : ℝ) i (f j) * a j := by
  induction n with
  | zero =>
    rw [weightedEta,omegaHaarCompletion_pair_zero_right,real_zero,Fin.sum_univ_zero]
  | succ n ih =>
    rw [weightedEta,omegaHaarCompletion_pair_add_right,real_add,omegaHaarCompletion_pair_scale_right,
      real_mul,realInput_spec,eta_pair,ih,Fin.sum_univ_succ]
    rw [_root_.mul_comm (a 0)]

theorem weighted_eta_left (o : OmegaNode TreeN.zero) (b : TreeN) (n : ℕ)
    (f : Fin n → Fin (arity b)) (a : Fin n → ℝ) (x : R174Vector o) :
    realValue (omegaHaarCompletion_pair o (weightedEta o b n f a) x) =
      ∑ j, a j * realValue (omegaHaarCompletion_pair o (eta o b (f j)) x) := by
  induction n with
  | zero =>
    rw [weightedEta,omegaHaarCompletion_pair_zero_left,real_zero,Fin.sum_univ_zero]
  | succ n ih =>
    rw [weightedEta,omegaHaarCompletion_pair_add_left,real_add,omegaHaarCompletion_pair_scale_left,
      real_mul,realInput_spec,ih,Fin.sum_univ_succ]

theorem actual_full_kernel (o : OmegaNode TreeN.zero) (b : TreeN)
    (a : Fin (arity b) → ℝ) :
    weightedEta o b (arity b) id a = omegaHaarCompletion_zero o ↔
      ∃ t : ℝ, ∀ i, a i = t := by
  have hp : 1 < arity b := by
    change 1 < IndexPort.count b + 1 + 1
    omega
  constructor
  · intro h
    apply (gram_kernel_full hp a).1
    intro i
    have e := weighted_eta_pair o b (arity b) id a i
    rw [h,omegaHaarCompletion_pair_zero_right,real_zero] at e
    exact e.symm
  · intro h
    let u := weightedEta o b (arity b) id a
    have hp0 : omegaHaarCompletion_pair o u u = 𝟘 := by
      apply real_injective
      rw [real_zero]
      change realValue (omegaHaarCompletion_pair o (weightedEta o b (arity b) id a) u) = 0
      rw [weighted_eta_left]
      apply Finset.sum_eq_zero
      intro i _
      change a i * realValue (omegaHaarCompletion_pair o (eta o b i)
        (weightedEta o b (arity b) id a)) = 0
      rw [weighted_eta_pair]
      simp only [id_eq]
      rw [(gram_kernel_full hp a).2 h i]
      exact MulZeroClass.mul_zero _
    have hz := (omegaHaarCompletion_pair_self_zero o u).1 hp0
    have hzero := (omegaHaarCompletion_pair_self_zero o (omegaHaarCompletion_zero o)).1
      (omegaHaarCompletion_pair_zero_right o (omegaHaarCompletion_zero o))
    exact omegaHaarNamedEnergyCompletion_pinned_injective o (hz.trans hzero.symm)

def lowerLabel (b : TreeN) (i : Fin (nminus b)) : Fin (arity b) :=
  ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩

theorem lowerLabel_inj (b : TreeN) : Function.Injective (lowerLabel b) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin (arity b) => j.val) h)

theorem actual_deleted_independent (o : OmegaNode TreeN.zero) (b : TreeN)
    (a : Fin (nminus b) → ℝ)
    (h : weightedEta o b (nminus b) (lowerLabel b) a = omegaHaarCompletion_zero o) : a = 0 := by
  apply gram_kernel_deleted
  intro i
  have e := weighted_eta_pair o b (nminus b) (lowerLabel b) a (lowerLabel b i)
  rw [h,omegaHaarCompletion_pair_zero_right,real_zero] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold gram
  rw [show (arity b : ℝ) = (nminus b : ℝ) + 1 by exact_mod_cast (rfl : arity b = nminus b + 1)]
  by_cases h' : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right h',ite_eq_right (fun e => h' (lowerLabel_inj b e))]

end
end CL56
