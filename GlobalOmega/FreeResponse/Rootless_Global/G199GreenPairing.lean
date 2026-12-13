import Rootless_Global.G197GreenDistanceDiagonal

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaGreen_current_test_scale
    (a : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (u v : OmegaNode TreeN.zero → QStar) (c : QStar) :
    omegaIndependentBoundaryCurrentValue a vs ha u (fun x => c * v x) =
      c * omegaIndependentBoundaryCurrentValue a vs ha u v := by
  rw [omegaCurrentValue_symmetric a vs ha u (fun x => c * v x),
    omegaCurrentValue_scale_source a vs ha v u c,
    omegaCurrentValue_symmetric a vs ha v u]

theorem omegaGreenUnitColumn_current_test
    (a t : OmegaNode TreeN.zero) (hne : a ≠ t)
    (vs : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [a, t] → InL x vs)
    (h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue a vs (hsub a (Or.inl rfl))
      (omegaGreenUnitColumn a t) h = h t + -h a := by
  let k : OmegaNode TreeN.zero → QStar := fun x =>
    h a * omegaTerminalImpulse a x + h t * omegaTerminalImpulse t x
  have htrace : ∀ x, InL x [a,t] → h x = k x := by
    intro x hx
    cases hx with
    | inl hxa =>
      subst x
      change h a = h a * omegaTerminalImpulse a a + h t * omegaTerminalImpulse t a
      rw [omegaTerminalImpulse_self, omegaTerminalImpulse_other t a hne,
        mul_one, mul_zero, add_zero]
    | inr hx =>
      cases hx with
      | inl hxt =>
        subst x
        change h t = h a * omegaTerminalImpulse a t + h t * omegaTerminalImpulse t t
        rw [omegaTerminalImpulse_other a t (Ne.symm hne), omegaTerminalImpulse_self,
          mul_zero, mul_one, zero_add]
      | inr hx => exact False.elim hx
  have hpair : omegaIndependentBoundaryCurrentValue a [a,t] (Or.inl rfl)
      (omegaGreenUnitColumn a t) h =
      omegaIndependentBoundaryCurrentValue a [a,t] (Or.inl rfl)
      (omegaGreenUnitColumn a t) k :=
    omegaCurrentValue_test_trace_congr a [a,t] (Or.inl rfl) _ h k htrace
  have hlin := omegaCurrentValue_linear_test a [a,t] (Or.inl rfl)
    (omegaGreenUnitColumn a t) (fun x => h a * omegaTerminalImpulse a x)
    (omegaTerminalImpulse t) (h t)
  have hid : ∀ x, InL x [a,t] → InL x [a,t] := fun _ hx => hx
  have hsmall : omegaIndependentBoundaryCurrentValue a [a,t] (Or.inl rfl)
      (omegaGreenUnitColumn a t) h = h t + -h a := by
    rw [hpair, hlin]
    have hscale := omegaGreen_current_test_scale a [a,t] (Or.inl rfl)
      (omegaGreenUnitColumn a t) (omegaTerminalImpulse a) (h a)
    rw [hscale,
      omegaGreenUnitColumn_current_anchor a t hne [a,t] hid,
      omegaGreenUnitColumn_current_target a t hne [a,t] hid,
      mul_one, mul_neg, mul_one, add_comm]
  have href : omegaIndependentBoundaryCurrentValue a vs (hsub a (Or.inl rfl))
      (omegaGreenUnitColumn a t) h =
      omegaIndependentBoundaryCurrentValue a [a,t] (Or.inl rfl)
      (omegaGreenUnitColumn a t) h := by
    unfold omegaGreenUnitColumn
    have hs1 := omegaCurrentValue_scale_source a vs (hsub a (Or.inl rfl))
      (omegaComputedPairPotential a t (omegaTerminalImpulse t)) h (natCast (omegaComputedDistance a t))
    have hs2 := omegaCurrentValue_scale_source a [a,t] (Or.inl rfl)
      (omegaComputedPairPotential a t (omegaTerminalImpulse t)) h (natCast (omegaComputedDistance a t))
    rw [hs1, hs2,
      omegaCurrentValue_refinement_eq a [a,t] vs (Or.inl rfl) hsub
        (omegaTerminalImpulse t) h (omegaComputedPairPotential a t (omegaTerminalImpulse t))
        (omegaComputedPairEnergy a t (omegaTerminalImpulse t))
        (omegaComputedPair_isFreeResponse a t (omegaTerminalImpulse t))]
    have ht : ∀ x, InL x [a,t] →
        omegaTerminalImpulse t x = omegaComputedPairPotential a t (omegaTerminalImpulse t) x := by
      intro x hx
      exact ((omegaComputedPair_isFreeResponse a t (omegaTerminalImpulse t)).1 x hx).symm
    have hc : omegaIndependentBoundaryCurrentValue a [a,t] (Or.inl rfl) (omegaTerminalImpulse t) h =
        omegaIndependentBoundaryCurrentValue a [a,t] (Or.inl rfl)
          (omegaComputedPairPotential a t (omegaTerminalImpulse t)) h := by
      rw [omegaCurrentValue_symmetric a [a,t] (Or.inl rfl) (omegaTerminalImpulse t) h,
        omegaCurrentValue_symmetric a [a,t] (Or.inl rfl)
          (omegaComputedPairPotential a t (omegaTerminalImpulse t)) h]
      exact omegaCurrentValue_test_trace_congr a [a,t] (Or.inl rfl) h _ _ ht
    rw [hc]
  rw [href, hsmall]

theorem omegaGreenUnitColumn_reciprocity
    (a i j : OmegaNode TreeN.zero) (hai : a ≠ i) (haj : a ≠ j) :
    omegaGreenUnitColumn a i j = omegaGreenUnitColumn a j i := by
  let vs : List (OmegaNode TreeN.zero) := [a, i, j]
  have hi : ∀ x, InL x [a,i] → InL x vs := by
    intro x hx
    cases hx with
    | inl h => exact Or.inl h
    | inr hx =>
      cases hx with
      | inl h => exact Or.inr (Or.inl h)
      | inr h => exact False.elim h
  have hj : ∀ x, InL x [a,j] → InL x vs := by
    intro x hx
    cases hx with
    | inl h => exact Or.inl h
    | inr hx =>
      cases hx with
      | inl h => exact Or.inr (Or.inr (Or.inl h))
      | inr h => exact False.elim h
  have h1 := omegaGreenUnitColumn_current_test a i hai vs hi (omegaGreenUnitColumn a j)
  have h2 := omegaGreenUnitColumn_current_test a j haj vs hj (omegaGreenUnitColumn a i)
  rw [omegaGreenUnitColumn_anchor_zero a j haj, neg_zero, add_zero] at h1
  rw [omegaGreenUnitColumn_anchor_zero a i hai, neg_zero, add_zero] at h2
  have hs := omegaCurrentValue_symmetric a vs (hi a (Or.inl rfl))
    (omegaGreenUnitColumn a i) (omegaGreenUnitColumn a j)
  exact h2.symm.trans (hs.symm.trans h1)

theorem omegaGreenUnitColumn_self_pairing_distance
    (a t : OmegaNode TreeN.zero) (hne : a ≠ t)
    (vs : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [a,t] → InL x vs) :
    omegaIndependentBoundaryCurrentValue a vs (hsub a (Or.inl rfl))
      (omegaGreenUnitColumn a t) (omegaGreenUnitColumn a t) =
        natCast (omegaComputedDistance a t) := by
  rw [omegaGreenUnitColumn_current_test a t hne vs hsub,
    omegaGreenUnitColumn_anchor_zero a t hne, neg_zero, add_zero,
    omegaGreenUnitColumn_diagonal_distance a t hne]

theorem omegaGreenUnitColumn_cross_pairing
    (a i j : OmegaNode TreeN.zero) (hai : a ≠ i) (haj : a ≠ j)
    (vs : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [a,i] → InL x vs) :
    omegaIndependentBoundaryCurrentValue a vs (hsub a (Or.inl rfl))
      (omegaGreenUnitColumn a i) (omegaGreenUnitColumn a j) =
        omegaGreenUnitColumn a i j := by
  rw [omegaGreenUnitColumn_current_test a i hai vs hsub,
    omegaGreenUnitColumn_anchor_zero a j haj, neg_zero, add_zero,
    omegaGreenUnitColumn_reciprocity a i j hai haj]

end Rootless
end LocalStar
