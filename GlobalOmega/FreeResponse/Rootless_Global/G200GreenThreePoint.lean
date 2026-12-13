import Rootless_Global.G199GreenPairing
import Rootless_Global.G175AnchorFreeDtNAndDualEmbedding

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaGreen_difference_current
    (a i j : OmegaNode TreeN.zero) (hai : a ≠ i) (haj : a ≠ j) (hji : j ≠ i)
    (vs : List (OmegaNode TreeN.zero))
    (hi : ∀ x, InL x [a,i] → InL x vs)
    (hj : ∀ x, InL x [a,j] → InL x vs)
    (hjiSub : ∀ x, InL x [j,i] → InL x vs)
    (test : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue a vs (hi a (Or.inl rfl))
      (fun x => omegaGreenUnitColumn a i x + (-𝟙) * omegaGreenUnitColumn a j x) test =
    omegaIndependentBoundaryCurrentValue a vs (hi a (Or.inl rfl))
      (omegaGreenUnitColumn j i) test := by
  rw [omegaCurrentValue_linear_source,
    omegaGreenUnitColumn_current_test a i hai vs hi,
    omegaGreenUnitColumn_current_test a j haj vs hj,
    neg_mul, one_mul, CRing.sub_sub_sub_cancel]
  have hanch := omegaIndependentBoundaryCurrentValue_anchor_independent
    a j vs (hi a (Or.inl rfl)) (hjiSub j (Or.inl rfl))
    (omegaGreenUnitColumn j i) test
  rw [hanch, omegaGreenUnitColumn_current_test j i hji vs hjiSub]


theorem omegaGreen_difference_voltage
    (a i j : OmegaNode TreeN.zero) (hai : a ≠ i) (haj : a ≠ j) (hji : j ≠ i) :
    (omegaGreenUnitColumn a i i + -omegaGreenUnitColumn a j i) +
      -(omegaGreenUnitColumn a i j + -omegaGreenUnitColumn a j j) =
    natCast (omegaComputedDistance j i) := by
  let orig : List (OmegaNode TreeN.zero) := [a,i,j]
  let vs := FTree.dedupL orig
  have ha : InL a vs := (FTree.mem_dedupL orig a).mpr (Or.inl rfl)
  have hv_i : InL i vs := (FTree.mem_dedupL orig i).mpr (Or.inr (Or.inl rfl))
  have hv_j : InL j vs := (FTree.mem_dedupL orig j).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hi : ∀ x, InL x [a,i] → InL x vs := by
    intro x hx
    cases hx with
    | inl hx => subst x; exact ha
    | inr hx =>
      cases hx with
      | inl hx => subst x; exact hv_i
      | inr hx => exact False.elim hx
  have hj : ∀ x, InL x [a,j] → InL x vs := by
    intro x hx
    cases hx with
    | inl hx => subst x; exact ha
    | inr hx =>
      cases hx with
      | inl hx => subst x; exact hv_j
      | inr hx => exact False.elim hx
  have hjiSub : ∀ x, InL x [j,i] → InL x vs := by
    intro x hx
    cases hx with
    | inl hx => subst x; exact hv_j
    | inr hx =>
      cases hx with
      | inl hx => subst x; exact hv_i
      | inr hx => exact False.elim hx
  let U : OmegaNode TreeN.zero → QStar := fun x =>
    omegaGreenUnitColumn a i x + (-𝟙) * omegaGreenUnitColumn a j x
  let V := omegaGreenUnitColumn j i
  have hcurr : ∀ v, InL v vs → v ≠ a →
      omegaIndependentBoundaryCurrentValue a vs ha U (omegaTerminalImpulse v) =
      omegaIndependentBoundaryCurrentValue a vs ha V (omegaTerminalImpulse v) := by
    intro v _ _
    exact omegaGreen_difference_current a i j hai haj hji vs hi hj hjiSub _
  have hg := omegaCurrentValue_nonanchor_equal_gauge a vs ha
    (FTree.nodup_dedupL orig) U V hcurr
  have hUa : U a = 𝟘 := by
    change omegaGreenUnitColumn a i a + (-𝟙) * omegaGreenUnitColumn a j a = 𝟘
    rw [omegaGreenUnitColumn_anchor_zero a i hai,
      omegaGreenUnitColumn_anchor_zero a j haj, mul_zero, add_zero]
  have hUi : U i = V i + -V a := by
    have he := hg i hv_i
    rw [hUa, neg_mul, one_mul, neg_mul, one_mul, zero_add] at he
    have h := CRing.eq_add_of_sub_eq he
    calc
      U i = -V a + V i := h
      _ = V i + -V a := add_comm _ _
  have hUj : U j = V j + -V a := by
    have he := hg j hv_j
    rw [hUa, neg_mul, one_mul, neg_mul, one_mul, zero_add] at he
    have h := CRing.eq_add_of_sub_eq he
    calc
      U j = -V a + V j := h
      _ = V j + -V a := add_comm _ _
  have hh : U i + -U j = natCast (omegaComputedDistance j i) := by
    rw [hUi, hUj, CRing.sub_sub_sub_cancel,
      omegaGreenUnitColumn_terminal_drop j i hji]
  change (omegaGreenUnitColumn a i i + (-𝟙) * omegaGreenUnitColumn a j i) +
    -(omegaGreenUnitColumn a i j + (-𝟙) * omegaGreenUnitColumn a j j) = _ at hh
  rw [neg_mul, one_mul, neg_mul, one_mul] at hh
  exact hh

theorem omegaGreen_three_distance_double_distinct
    (a i j : OmegaNode TreeN.zero) (hai : a ≠ i) (haj : a ≠ j) (hji : j ≠ i) :
    (omegaGreenUnitColumn a i j + omegaGreenUnitColumn a i j) +
        natCast (omegaComputedDistance j i) =
      natCast (omegaComputedDistance a i) + natCast (omegaComputedDistance a j) := by
  have h := omegaGreen_difference_voltage a i j hai haj hji
  rw [omegaGreenUnitColumn_diagonal_distance a i hai,
    omegaGreenUnitColumn_diagonal_distance a j haj,
    ← omegaGreenUnitColumn_reciprocity a i j hai haj,
    LocalStar.neg_sub_eq, LocalStar.sub_add_sub_comm] at h
  have he := CRing.eq_add_of_sub_eq h
  calc
    (omegaGreenUnitColumn a i j + omegaGreenUnitColumn a i j) +
        natCast (omegaComputedDistance j i) =
      natCast (omegaComputedDistance j i) + (omegaGreenUnitColumn a i j + omegaGreenUnitColumn a i j) :=
        add_comm _ _
    _ = natCast (omegaComputedDistance a i) + natCast (omegaComputedDistance a j) := he.symm

theorem omegaGreen_three_distance_distinct
    (a i j : OmegaNode TreeN.zero) (hai : a ≠ i) (haj : a ≠ j) (hji : j ≠ i) :
    omegaGreenUnitColumn a i j = inv (𝟙 + 𝟙) *
      (natCast (omegaComputedDistance a i) + natCast (omegaComputedDistance a j) +
        -natCast (omegaComputedDistance j i)) := by
  have h := omegaGreen_three_distance_double_distinct a i j hai haj hji
  have hd : omegaGreenUnitColumn a i j + omegaGreenUnitColumn a i j =
      natCast (omegaComputedDistance a i) + natCast (omegaComputedDistance a j) +
        -natCast (omegaComputedDistance j i) := by
    calc
      omegaGreenUnitColumn a i j + omegaGreenUnitColumn a i j =
          ((omegaGreenUnitColumn a i j + omegaGreenUnitColumn a i j) +
            natCast (omegaComputedDistance j i)) + -natCast (omegaComputedDistance j i) :=
        (CRing.add_sub_cancel_right _ _).symm
      _ = _ := congrArg (fun z : QStar => z + -natCast (omegaComputedDistance j i)) h
  have hdouble : omegaGreenUnitColumn a i j + omegaGreenUnitColumn a i j =
      (𝟙 + 𝟙) * omegaGreenUnitColumn a i j := (LocalStar.two_mul' _).symm
  rw [← hd, hdouble]
  exact (LocalStar.inv_mul_mul_self (LocalStar.two_ne_zero' (K := QStar))).symm

theorem omegaComputedDistance_self_zero (u : OmegaNode TreeN.zero) :
    omegaComputedDistance u u = TreeN.zero := by
  let p : OmegaConfluentPath u u :=
    ⟨u, TreeN.zero, TreeN.zero, rfl, rfl, fun _ hu _ => hu⟩
  rw [omegaComputedDistance_certificateIndependent u u p]
  rfl

theorem omegaGreenUnitColumn_self_zero (u x : OmegaNode TreeN.zero) :
    omegaGreenUnitColumn u u x = 𝟘 := by
  unfold omegaGreenUnitColumn
  rw [omegaComputedDistance_self_zero]
  change (𝟘 : QStar) * omegaComputedPairPotential u u (omegaTerminalImpulse u) x = 𝟘
  exact zero_mul _

theorem omegaGreen_three_distance
    (a i j : OmegaNode TreeN.zero) :
    omegaGreenUnitColumn a i j = inv (𝟙 + 𝟙) *
      (natCast (omegaComputedDistance a i) + natCast (omegaComputedDistance a j) +
        -natCast (omegaComputedDistance i j)) := by
  by_cases hai : a = i
  · subst i
    rw [omegaGreenUnitColumn_self_zero, omegaComputedDistance_self_zero]
    change (𝟘 : QStar) = inv (𝟙 + 𝟙) *
      (𝟘 + natCast (omegaComputedDistance a j) + -natCast (omegaComputedDistance a j))
    rw [zero_add, add_neg_cancel, mul_zero]
  · by_cases haj : a = j
    · subst j
      rw [omegaGreenUnitColumn_anchor_zero a i hai, omegaComputedDistance_self_zero,
        omegaComputedDistance_symmetric a i]
      change (𝟘 : QStar) = inv (𝟙 + 𝟙) *
        (natCast (omegaComputedDistance a i) + 𝟘 + -natCast (omegaComputedDistance a i))
      rw [add_zero, add_neg_cancel, mul_zero]
    · by_cases hji : j = i
      · subst j
        rw [omegaGreenUnitColumn_diagonal_distance a i hai, omegaComputedDistance_self_zero]
        change (natCast (omegaComputedDistance a i) : QStar) = inv (𝟙 + 𝟙) *
          (natCast (omegaComputedDistance a i) + natCast (omegaComputedDistance a i) + -𝟘)
        rw [neg_zero, add_zero]
        have hd : (natCast (omegaComputedDistance a i) : QStar) +
            natCast (omegaComputedDistance a i) =
          (𝟙 + 𝟙) * natCast (omegaComputedDistance a i) := (LocalStar.two_mul' _).symm
        rw [hd]
        exact (LocalStar.inv_mul_mul_self (LocalStar.two_ne_zero' (K := QStar))).symm
      · rw [← omegaComputedDistance_symmetric i j]
        exact omegaGreen_three_distance_distinct a i j hai haj hji

end Rootless
end LocalStar
