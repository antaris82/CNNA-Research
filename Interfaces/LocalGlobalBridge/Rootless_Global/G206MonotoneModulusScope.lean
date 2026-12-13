import Rootless_Global.G201CofinalTraceCompletion
import TreeAnalysis.SupremumScope
import Rootless_Global.G0wEdgeUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaRationalBoundedMonotoneHasModulus : Prop :=
  ∀ f : TreeN → QStar,
    (∀ i j, TreeN.PathLE i j → f i ≤ f j) →
    (∃ b : QStar, ∀ i, f i ≤ b) →
    ∃ μ, TOField.IsModulus f μ

theorem omega_lpo_of_rational_bounded_monotone_modulus
    (H : OmegaRationalBoundedMonotoneHasModulus) : TreeR.LPO := by
  intro p
  let f : TreeN → QStar := fun n => TreeR.foundInd p n
  have hm : ∀ i j, TreeN.PathLE i j → f i ≤ f j := by
    intro i j hij
    exact TreeR.foundInd_mono p hij
  have hb : ∀ i, f i ≤ 𝟙 := by
    intro i
    change TreeR.foundInd p i ≤ 𝟙
    unfold TreeR.foundInd
    cases p (TreeQ.findFirst p i) with
    | true => exact TOField.le_refl _
    | false => exact TOField.zero_le_one
  obtain ⟨μ, hμ⟩ := H f hm ⟨𝟙, hb⟩
  let k := TreeN.succ TreeN.zero
  let N := μ k
  cases hn : p (TreeQ.findFirst p N) with
  | true => exact Or.inl ⟨TreeQ.findFirst p N, hn⟩
  | false =>
    apply Or.inr
    intro n
    apply TreeR.bool_false_of_ne_true
    intro hp
    let m := TreeN.maxN N n
    have hmval : f m = 𝟙 := by
      change TreeR.foundInd p m = 𝟙
      unfold TreeR.foundInd
      rw [TreeR.found_of_true hp (TreeN.le_maxN_right N n)]
      rfl
    have hNval : f N = 𝟘 := by
      change TreeR.foundInd p N = 𝟘
      unfold TreeR.foundInd
      rw [hn]
      rfl
    have hc := hμ k m N (TreeN.le_maxN_left N n) (TreeN.le_refl N)
    rw [hmval, hNval, neg_zero, add_zero, TOField.abs_of_zero_le TOField.zero_le_one] at hc
    have hlt : eps (K := QStar) k < 𝟙 := by
      change eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙
      rw [← eps_zero]
      exact eps_succ_lt TreeN.zero
    exact TOField.not_lt_of_le hc hlt

def omegaDelayedTerminals (p : TreeN → Bool)
    (v : OmegaNode TreeN.zero) (c : TreeN) (n : TreeN) : List (OmegaNode TreeN.zero) :=
  if p (TreeQ.findFirst p n) then [v, omegaStep TreeN.zero v c] else [v]

theorem omegaDelayedTerminals_anchor (p : TreeN → Bool)
    (v : OmegaNode TreeN.zero) (c n : TreeN) :
    InL v (omegaDelayedTerminals p v c n) := by
  unfold omegaDelayedTerminals
  split <;> exact Or.inl rfl

theorem omegaDelayedTerminals_nested (p : TreeN → Bool)
    (v : OmegaNode TreeN.zero) (c n m : TreeN) (hnm : TreeN.PathLE n m) :
    ∀ x, InL x (omegaDelayedTerminals p v c n) →
      InL x (omegaDelayedTerminals p v c m) := by
  intro x hx
  unfold omegaDelayedTerminals at hx ⊢
  cases hn : p (TreeQ.findFirst p n) with
  | false =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hx
    cases hx with
    | inl h => subst x; split <;> exact Or.inl rfl
    | inr h => exact False.elim h
  | true =>
    have hm : p (TreeQ.findFirst p m) = true :=
      TreeR.found_of_true hn (TreeN.le_trans (TreeR.findFirst_le_self p n) hnm)
    simp only [hn, hm, ↓reduceIte] at hx ⊢
    exact hx

def omegaDelayedCutData (v : OmegaNode TreeN.zero) (c : TreeN) :
    OmegaNode TreeN.zero → QStar := omegaPrimitiveCutPotential v c 𝟘 𝟙

theorem omegaDelayedCutData_bounded (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaEnergyBound TreeN.zero (omegaDelayedCutData v c) 𝟙 := by
  have h := omegaPrimitiveCutPotential_energyBound v c (𝟘 : QStar) 𝟙
  change omegaEnergyBound TreeN.zero (omegaDelayedCutData v c) ((𝟘 + -𝟙) * (𝟘 + -𝟙)) at h
  rw [zero_add, neg_mul_neg, one_mul] at h
  exact h

def omegaDelayedCutChain (p : TreeN → Bool) (v : OmegaNode TreeN.zero) (c : TreeN) :
    OmegaFreeTerminalChain :=
  omegaSolvedTerminalChain v (omegaDelayedTerminals p v c)
    (omegaDelayedTerminals_anchor p v c) (omegaDelayedTerminals_nested p v c)
    (omegaDelayedCutData v c)

theorem omegaDelayedCutChain_energy (p : TreeN → Bool)
    (v : OmegaNode TreeN.zero) (c n : TreeN) :
    (omegaDelayedCutChain p v c).energy n = TreeR.foundInd p n := by
  have hr := (omegaDelayedCutChain p v c).optimal n
  change OmegaFiniteFreeResponse (omegaDelayedTerminals p v c n)
    (omegaDelayedCutData v c) ((omegaDelayedCutChain p v c).potential n)
    ((omegaDelayedCutChain p v c).energy n) at hr
  unfold omegaDelayedTerminals at hr
  unfold TreeR.foundInd
  cases hn : p (TreeQ.findFirst p n) with
  | false =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hr
    change (omegaDelayedCutChain p v c).energy n = 𝟘
    have hconst : ∀ x, InL x [v] → omegaDelayedCutData v c x = 𝟘 := by
      intro x hx
      cases hx with
      | inl h =>
        subst x
        exact omegaPrimitiveCutPotential_trace_parent v c 𝟘 𝟙
      | inr h => exact False.elim h
    exact (omegaPrimitiveFreeResponse_const_unique [v] ⟨v, Or.inl rfl⟩
      (omegaDelayedCutData v c) _ 𝟘 _ hconst hr).2
  | true =>
    simp only [hn, ↓reduceIte] at hr
    change (omegaDelayedCutChain p v c).energy n = 𝟙
    have he := omegaFiniteFreeResponse_primitiveEdge_energy v c
      (omegaDelayedCutData v c) _ _ hr
    unfold omegaDelayedCutData at he
    rw [omegaPrimitiveCutPotential_trace_parent, omegaPrimitiveCutPotential_trace_child,
      zero_add, neg_mul_neg, one_mul] at he
    exact he

theorem omegaFoundInd_modulus_decides
    (p : TreeN → Bool) (μ : TreeN → TreeN)
    (hμ : TOField.IsModulus (TreeR.foundInd (K := QStar) p) μ) :
    (∃ n, p n = true) ∨ (∀ n, p n = false) := by
  let k := TreeN.succ TreeN.zero
  let N := μ k
  cases hn : p (TreeQ.findFirst p N) with
  | true => exact Or.inl ⟨TreeQ.findFirst p N, hn⟩
  | false =>
    apply Or.inr
    intro n
    apply TreeR.bool_false_of_ne_true
    intro hp
    let m := TreeN.maxN N n
    have hmval : TreeR.foundInd (K := QStar) p m = 𝟙 := by
      unfold TreeR.foundInd
      rw [TreeR.found_of_true hp (TreeN.le_maxN_right N n)]
      rfl
    have hNval : TreeR.foundInd (K := QStar) p N = 𝟘 := by
      unfold TreeR.foundInd
      rw [hn]
      rfl
    have hc := hμ k m N (TreeN.le_maxN_left N n) (TreeN.le_refl N)
    rw [hmval, hNval, neg_zero, add_zero, TOField.abs_of_zero_le TOField.zero_le_one] at hc
    have hlt : eps (K := QStar) k < 𝟙 := by
      change eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙
      rw [← eps_zero]
      exact eps_succ_lt TreeN.zero
    exact TOField.not_lt_of_le hc hlt

theorem omegaDelayedCutChain_modulus_decides
    (p : TreeN → Bool) (v : OmegaNode TreeN.zero) (c : TreeN)
    (μ : TreeN → TreeN)
    (hμ : TOField.IsModulus (omegaDelayedCutChain p v c).energy μ) :
    (∃ n, p n = true) ∨ (∀ n, p n = false) := by
  apply omegaFoundInd_modulus_decides p μ
  intro k m n hm hn
  have he := hμ k m n hm hn
  rw [omegaDelayedCutChain_energy p v c m, omegaDelayedCutChain_energy p v c n] at he
  exact he

theorem omegaDelayedCutChain_modulus_of_decision
    (p : TreeN → Bool) (v : OmegaNode TreeN.zero) (c : TreeN)
    (hdec : (∃ n, p n = true) ∨ (∀ n, p n = false)) :
    ∃ μ, TOField.IsModulus (omegaDelayedCutChain p v c).energy μ := by
  cases hdec with
  | inl h =>
    obtain ⟨N,hN⟩ := h
    refine ⟨fun _ => N, ?_⟩
    intro k m n hm hn
    rw [omegaDelayedCutChain_energy p v c m, omegaDelayedCutChain_energy p v c n]
    unfold TreeR.foundInd
    rw [TreeR.found_of_true hN hm, TreeR.found_of_true hN hn]
    change abs ((𝟙 : QStar) + -𝟙) ≤ eps k
    rw [add_neg_cancel, TOField.abs_zero]
    exact eps_nonneg k
  | inr h =>
    refine ⟨fun _ => TreeN.zero, ?_⟩
    intro k m n _ _
    rw [omegaDelayedCutChain_energy p v c m, omegaDelayedCutChain_energy p v c n]
    unfold TreeR.foundInd
    rw [h (TreeQ.findFirst p m), h (TreeQ.findFirst p n)]
    change abs ((𝟘 : QStar) + -𝟘) ≤ eps k
    rw [neg_zero, add_zero, TOField.abs_zero]
    exact eps_nonneg k

theorem omegaDelayedCutChain_modulus_iff_decision
    (p : TreeN → Bool) (v : OmegaNode TreeN.zero) (c : TreeN) :
    (∃ μ, TOField.IsModulus (omegaDelayedCutChain p v c).energy μ) ↔
      (∃ n, p n = true) ∨ (∀ n, p n = false) := by
  constructor
  · intro h
    obtain ⟨μ,hμ⟩ := h
    exact omegaDelayedCutChain_modulus_decides p v c μ hμ
  · exact omegaDelayedCutChain_modulus_of_decision p v c

theorem omegaDelayedCutChain_all_moduli_iff_lpo
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    (∀ p, ∃ μ, TOField.IsModulus (omegaDelayedCutChain p v c).energy μ) ↔ TreeR.LPO := by
  constructor
  · intro h p
    exact (omegaDelayedCutChain_modulus_iff_decision p v c).mp (h p)
  · intro h p
    exact (omegaDelayedCutChain_modulus_iff_decision p v c).mpr (h p)

def OmegaNestedBoundedResponseModulus : Prop :=
  ∀ (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar),
    omegaBoundedEnergy TreeN.zero g →
    ∃ μ, TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ

theorem omega_lpo_of_all_nested_bounded_response_moduli
    (H : OmegaNestedBoundedResponseModulus)
    (v : OmegaNode TreeN.zero) (c : TreeN) : TreeR.LPO := by
  intro p
  have hb : omegaBoundedEnergy TreeN.zero (omegaDelayedCutData v c) :=
    ⟨𝟙, omegaDelayedCutData_bounded v c⟩
  obtain ⟨μ,hμ⟩ := H v (omegaDelayedTerminals p v c)
    (omegaDelayedTerminals_anchor p v c) (omegaDelayedTerminals_nested p v c)
    (omegaDelayedCutData v c) hb
  exact omegaDelayedCutChain_modulus_decides p v c μ hμ

end Rootless
end LocalStar
