import Rootless_Global.G221CofinalFirstHitInterface
import Rootless_Global.G0tPrimitiveEdgeCut
import TreeAnalysis.PathMax

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- The search fuel never undershoots the found position. -/
theorem omegaFindFirst_le (p : TreeN → Bool) :
    ∀ f : TreeN, TreeN.PathLE (TreeQ.findFirst p f) f
  | [] => TreeN.le_refl _
  | c :: f => by
      change TreeN.PathLE
        (cond (p (TreeQ.findFirst p f)) (TreeQ.findFirst p f) (c :: f)) (c :: f)
      cases p (TreeQ.findFirst p f) with
      | true =>
          exact TreeN.le_trans (omegaFindFirst_le p f)
            (TreeN.le_of_lt (TreeN.lt_cons_self c f))
      | false => exact TreeN.le_refl _

/-- Two least hits of the same Boolean sequence coincide. -/
theorem omegaLeastHit_unique (p : TreeN → Bool) (a b : TreeN)
    (ha : p a = true) (hla : ∀ m, TreeN.PathLT m a → p m = false)
    (hb : p b = true) (hlb : ∀ m, TreeN.PathLT m b → p m = false) :
    a = b := by
  match TreeN.compare a b with
  | TreeN.Trichotomy.lt h =>
      have := hlb a h
      rw [ha] at this
      exact nomatch this
  | TreeN.Trichotomy.eq h => exact h
  | TreeN.Trichotomy.gt h =>
      have := hla b h
      rw [hb] at this
      exact nomatch this

/-- Spine level of a node: the nonnegative part of its spine base. -/
def omegaSpineLevel (x : OmegaNode TreeN.zero) : TreeN := (omegaBase x).pos

/-- The unit cut across the `k`-th forward spine edge. -/
def omegaSpineUnitCut (k : TreeN) : OmegaNode TreeN.zero → QStar :=
  omegaPrimitiveCutPotential (OmegaNode.spine (TreeZ.ofN k)) TreeN.zero 𝟘 𝟙

theorem omegaSpineUnitCut_cone_level (k : TreeN) (x : OmegaNode TreeN.zero)
    (h : OmegaInCone TreeN.zero
      (omegaStep TreeN.zero (OmegaNode.spine (TreeZ.ofN k)) TreeN.zero) x) :
    TreeN.PathLT k (omegaSpineLevel x) := by
  have hs : omegaStep TreeN.zero (OmegaNode.spine (TreeZ.ofN k)) TreeN.zero =
      OmegaNode.spine (TreeZ.ofN (TreeN.succ k)) := by
    change (if h : TreeN.zero = TreeN.zero then
      OmegaNode.spine (TreeZ.ofN k + TreeZ.oneZ)
        else OmegaNode.side (TreeZ.ofN k) TreeN.zero h []) = _
    rw [dite_eq_left rfl, ← TreeN.add_one, TreeZ.ofN_add]
    rfl
  rw [hs] at h
  have hle := (omegaSpineCone_iff_base_le _ x).mp h
  have hfin : TreeN.PathLE (TreeN.succ k) (omegaSpineLevel x) := by
    cases TreeZ.nonNeg_or_neg_nonNeg (omegaBase x) with
    | inl hn =>
        rw [TreeZ.nonNeg_eq hn] at hle
        exact TreeZ.le_of_ofN_le hle
    | inr hn =>
        have hz : TreeZ.LE (omegaBase x) (TreeZ.ofN TreeN.zero) := by
          change TreeZ.NonNeg (TreeZ.zeroZ + -(omegaBase x))
          rw [TreeZ.zero_add']
          exact hn
        exact TreeN.le_trans
          (TreeZ.le_of_ofN_le (TreeZ.le_trans hle hz))
          (TreeN.zero_le _)
  exact TreeN.lt_of_lt_of_le (TreeN.lt_succ_self k) hfin

/-- First-hit potential: computed pointwise from `p` with a search bounded
    by the node's own spine level. No decision about `∃ k, p k` is used. -/
def omegaFirstHitData (p : TreeN → Bool) (x : OmegaNode TreeN.zero) : QStar :=
  cond (p (TreeQ.findFirst p (omegaSpineLevel x)))
    (omegaSpineUnitCut (TreeQ.findFirst p (omegaSpineLevel x)) x) 𝟘

theorem omegaFirstHitData_of_silent (p : TreeN → Bool)
    (x : OmegaNode TreeN.zero)
    (h : p (TreeQ.findFirst p (omegaSpineLevel x)) = false) :
    omegaFirstHitData p x = 𝟘 := by
  unfold omegaFirstHitData
  rw [h]
  rfl

/-- As soon as ANY hit exists, the first-hit potential IS the unit cut
    across the spine edge of the least hit. -/
theorem omegaFirstHitData_eq_cut (p : TreeN → Bool) (t : TreeN)
    (ht : p t = true) :
    omegaFirstHitData p = omegaSpineUnitCut (TreeQ.findFirst p t) := by
  funext x
  have hstar := TreeQ.findFirst_true ht
  have hsl := (TreeQ.findFirst_spec p t).1
  have hx := TreeQ.findFirst_spec p (omegaSpineLevel x)
  unfold omegaFirstHitData
  cases hj : p (TreeQ.findFirst p (omegaSpineLevel x)) with
  | true =>
      have he := omegaLeastHit_unique p _ _ hj hx.1 hstar hsl
      change omegaSpineUnitCut (TreeQ.findFirst p (omegaSpineLevel x)) x = _
      rw [he]
  | false =>
      change (𝟘 : QStar) = _
      have hout : ¬ OmegaInCone TreeN.zero
          (omegaStep TreeN.zero
            (OmegaNode.spine (TreeZ.ofN (TreeQ.findFirst p t))) TreeN.zero) x := by
        intro hc
        have hlt := omegaSpineUnitCut_cone_level _ x hc
        cases hx.2 with
        | inl htrue =>
            rw [hj] at htrue
            exact nomatch htrue
        | inr heq =>
            have := hx.1 (TreeQ.findFirst p t) (by rw [heq]; exact hlt)
            rw [hstar] at this
            exact nomatch this
      exact (omegaPrimitiveCutPotential_outside _ _ 𝟘 𝟙 x hout).symm

private theorem omegaUnitDrop_sq : ((𝟘 : QStar) + -𝟙) * (𝟘 + -𝟙) = 𝟙 := by
  rw [zero_add, neg_mul, mul_neg, neg_neg, one_mul]

/-- Either a hit is exhibited, or the first-hit potential has zero energy
    on the given finite edge list. Finite search only. -/
theorem omegaFirstHitData_energy_dichotomy (p : TreeN → Bool) :
    ∀ F : List (OmegaOrientedEdge TreeN.zero),
      (∃ t, p t = true) ∨
        omegaEnergyOn TreeN.zero (omegaFirstHitData p) F = 𝟘
  | [] => Or.inr rfl
  | e :: F => by
      cases omegaFirstHitData_energy_dichotomy p F with
      | inl h => exact Or.inl h
      | inr hF =>
          cases h1 : p (TreeQ.findFirst p (omegaSpineLevel e.1)) with
          | true => exact Or.inl ⟨_, h1⟩
          | false =>
              cases h2 : p (TreeQ.findFirst p
                  (omegaSpineLevel (omegaStep TreeN.zero e.1 e.2))) with
              | true => exact Or.inl ⟨_, h2⟩
              | false =>
                  apply Or.inr
                  change omegaEdgeCost TreeN.zero (omegaFirstHitData p) e +
                    omegaEnergyOn TreeN.zero (omegaFirstHitData p) F = 𝟘
                  rw [hF]
                  unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
                  rw [omegaFirstHitData_of_silent p e.1 h1,
                    omegaFirstHitData_of_silent p _ h2,
                    neg_zero, add_zero, add_zero, mul_zero]

/-- The first-hit potential has primitive energy at most one, for EVERY
    Boolean sequence and without a supplied gradient-support list. -/
theorem omegaFirstHitData_energyBound (p : TreeN → Bool) :
    omegaEnergyBound TreeN.zero (omegaFirstHitData p) 𝟙 := by
  intro F hF
  cases omegaFirstHitData_energy_dichotomy p F with
  | inl h =>
      obtain ⟨t, ht⟩ := h
      rw [omegaFirstHitData_eq_cut p t ht]
      have hb := omegaPrimitiveCutPotential_energyBound
        (OmegaNode.spine (TreeZ.ofN (TreeQ.findFirst p t))) TreeN.zero 𝟘 𝟙 F hF
      rw [omegaUnitDrop_sq] at hb
      exact hb
  | inr h =>
      rw [h]
      exact TOField.zero_le_one

/-- Search fuel of a finite terminal list: the largest spine level. -/
def omegaSpineLevelFuel : List (OmegaNode TreeN.zero) → TreeN
  | [] => TreeN.zero
  | x :: xs => TreeN.maxN (omegaSpineLevel x) (omegaSpineLevelFuel xs)

theorem omegaSpineLevelFuel_spec :
    ∀ (xs : List (OmegaNode TreeN.zero)) (x : OmegaNode TreeN.zero),
      InL x xs → TreeN.PathLE (omegaSpineLevel x) (omegaSpineLevelFuel xs)
  | [], _, h => h.elim
  | y :: ys, x, h => by
      change TreeN.PathLE (omegaSpineLevel x)
        (TreeN.maxN (omegaSpineLevel y) (omegaSpineLevelFuel ys))
      cases h with
      | inl he =>
          rw [he]
          exact TreeN.le_maxN_left _ _
      | inr hr =>
          exact TreeN.le_trans (omegaSpineLevelFuel_spec ys x hr)
            (TreeN.le_maxN_right _ _)

theorem omegaFirstHitData_silent_on_terminals (p : TreeN → Bool)
    (xs : List (OmegaNode TreeN.zero))
    (h : p (TreeQ.findFirst p (omegaSpineLevelFuel xs)) = false)
    (x : OmegaNode TreeN.zero) (hx : InL x xs) :
    omegaFirstHitData p x = 𝟘 := by
  apply omegaFirstHitData_of_silent
  apply TreeR.bool_false_of_ne_true
  intro hj
  have hfuel := TreeQ.findFirst_spec p (omegaSpineLevelFuel xs)
  have hall : ∀ m, TreeN.PathLE m (omegaSpineLevelFuel xs) → p m = false := by
    intro m hm
    cases hfuel.2 with
    | inl htrue =>
        rw [h] at htrue
        exact nomatch htrue
    | inr heq =>
        cases TreeN.eq_or_lt_of_le hm with
        | inl e =>
            rw [e, ← heq]
            exact h
        | inr hl =>
            exact hfuel.1 m (by rw [heq]; exact hl)
  have hle : TreeN.PathLE (TreeQ.findFirst p (omegaSpineLevel x))
      (omegaSpineLevelFuel xs) :=
    TreeN.le_trans (omegaFindFirst_le p _) (omegaSpineLevelFuel_spec xs x hx)
  have := hall _ hle
  rw [hj] at this
  exact nomatch this

/-- **The first-hit encoding exists for EVERY terminal schedule.** -/
def omegaCofinalFirstHitEncoding
    (terminals : TreeN → List (OmegaNode TreeN.zero)) :
    OmegaCofinalFirstHitEncoding terminals where
  data := omegaFirstHitData
  fuel := fun n => omegaSpineLevelFuel (terminals n)
  bounded := fun p => ⟨𝟙, omegaFirstHitData_energyBound p⟩
  silent := fun p n h x hx =>
    omegaFirstHitData_silent_on_terminals p (terminals n) h x hx
  hit := by
    intro p k hk
    refine ⟨OmegaNode.spine (TreeZ.ofN (TreeQ.findFirst p k)), TreeN.zero, ?_⟩
    rw [omegaFirstHitData_eq_cut p k hk]
    unfold omegaEdgeCost omegaSpineUnitCut
    rw [omegaPrimitiveCutPotential_drop]
    exact omegaUnitDrop_sq

/-- **Unconditional cofinal LPO reduction.** For any nested, node-cofinal
    finite terminal schedule on Ω: if every bounded-energy potential has a
    Cauchy modulus for its free-response energies, then LPO holds. -/
theorem omegaCofinalModuli_imply_LPO
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (H : ∀ g, omegaBoundedEnergy TreeN.zero g →
      ∃ μ, TOField.IsModulus
        (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ) :
    TreeR.LPO :=
  omegaCofinalModuli_imply_LPO_of_firstHitEncoding anchor terminals ha
    hnested hcofinal (omegaCofinalFirstHitEncoding terminals) H

end Rootless
end LocalStar

