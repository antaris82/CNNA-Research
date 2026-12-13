import Rootless_Global.G178PairReducedDtNInverse
import Rootless_Global.G117IndependentDualNaturality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCurrentValue_refinement_eq
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hsub : ∀ v, InL v vs → InL v ws)
    (g h U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    omegaIndependentBoundaryCurrentValue anchor ws (hsub anchor ha) U h =
      omegaIndependentBoundaryCurrentValue anchor vs ha g h := by
  apply omegaIndependentBoundaryCurrentValue_unique anchor ws
    (hsub anchor ha) U h
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h)
  exact (omegaIndependentFlux_refinement_iff anchor vs ws ha hsub g h U E
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h) hU).mp
    (omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h)

theorem omegaCurrentValue_refined_new_terminal_zero
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hsub : ∀ v, InL v vs → InL v ws)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (x : OmegaNode TreeN.zero) (hx : ¬ InL x vs) :
    omegaIndependentBoundaryCurrentValue anchor ws (hsub anchor ha) U
      (omegaTerminalImpulse x) = 𝟘 := by
  rw [omegaCurrentValue_refinement_eq anchor vs ws ha hsub g
    (omegaTerminalImpulse x) U E hU]
  apply omegaCurrentValue_constant_test_zero anchor vs ha g
    (omegaTerminalImpulse x) 𝟘
  intro z hz
  apply omegaTerminalImpulse_other x z
  intro hzx
  apply hx
  rw [← hzx]
  exact hz

theorem omegaComputedPair_refined_new_terminal_zero
    (u v : OmegaNode TreeN.zero)
    (ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [u, v] → InL x ws)
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (hx : ¬ InL x [u, v]) :
    omegaIndependentBoundaryCurrentValue u ws (hsub u (Or.inl rfl))
      (omegaComputedPairPotential u v g) (omegaTerminalImpulse x) = 𝟘 :=
  omegaCurrentValue_refined_new_terminal_zero u [u, v] ws (Or.inl rfl)
    hsub g (omegaComputedPairPotential u v g) (omegaComputedPairEnergy u v g)
    (omegaComputedPair_isFreeResponse u v g) x hx


theorem omegaPairReducedConductance_eq_inverse_distance
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v) :
    omegaPairFastDtNDiagonal u v =
      inv (natCast (omegaComputedDistance u v) : QStar) := by
  unfold omegaPairFastDtNDiagonal omegaComputedPairEnergy
  rw [ite_eq_right hne]
  unfold omegaConfluentSeriesEnergy omegaComputedDistance
  rw [omegaTerminalImpulse_self,
    omegaTerminalImpulse_other u v (Ne.symm hne), neg_zero, add_zero,
    one_mul, mul_one]

theorem omegaPairReducedVoltage_eq_distance_mul
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v) (current : QStar) :
    omegaPairReducedVoltage u v current =
      natCast (omegaComputedDistance u v) * current := by
  have hdist : (natCast (omegaComputedDistance u v) : QStar) ≠ 𝟘 := by
    apply LocalStar.ne_zero_of_pos
    exact omegaConfluentDistance_cast_pos u v (omegaComputedConfluentPath u v) hne
  apply (omegaPairReducedVoltage_unique u v hne
    (natCast (omegaComputedDistance u v) * current) current ?_).symm
  rw [omegaPairReducedConductance_eq_inverse_distance u v hne]
  exact LocalStar.inv_mul_mul_self hdist


theorem omegaComputedPair_refined_endpoint_current
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v)
    (ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [u, v] → InL x ws) :
    omegaIndependentBoundaryCurrentValue u ws (hsub u (Or.inl rfl))
      (omegaComputedPairPotential u v (omegaTerminalImpulse v))
      (omegaTerminalImpulse v) =
        inv (natCast (omegaComputedDistance u v) : QStar) := by
  rw [omegaCurrentValue_refinement_eq u [u, v] ws (Or.inl rfl) hsub
    (omegaTerminalImpulse v) (omegaTerminalImpulse v)
    (omegaComputedPairPotential u v (omegaTerminalImpulse v))
    (omegaComputedPairEnergy u v (omegaTerminalImpulse v))
    (omegaComputedPair_isFreeResponse u v (omegaTerminalImpulse v))]
  change omegaFiniteDtNMatrix u [u, v] (Or.inl rfl) v v = _
  rw [← omegaPairFastDtNEntry_correct u v v v,
    (omegaPairDtN_four_entries u v hne).2.2.2,
    omegaPairReducedConductance_eq_inverse_distance u v hne]


theorem omegaCurrentValue_symmetric
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g h =
      omegaIndependentBoundaryCurrentValue anchor vs ha h g := by
  apply (omegaIndependentBoundaryCurrentValue_unique anchor vs ha h g
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h) ?_).symm
  exact omegaIndependentFlux_symmetric anchor vs ha g h
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h)
    (omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h)

theorem omegaCurrentValue_scale_source
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (a : QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha (fun x => a * g x) h =
      a * omegaIndependentBoundaryCurrentValue anchor vs ha g h := by
  rw [omegaCurrentValue_symmetric anchor vs ha (fun x => a * g x) h,
    omegaCurrentValue_symmetric anchor vs ha g h]
  have hlinear := omegaCurrentValue_linear_test anchor vs ha h
    (fun _ => 𝟘) g a
  have hpoint : (fun x => (𝟘 : QStar) + a * g x) =
      (fun x => a * g x) := by
    funext x
    rw [zero_add]
  have hzero : omegaIndependentBoundaryCurrentValue anchor vs ha h
      (fun _ => 𝟘) = 𝟘 :=
    omegaCurrentValue_constant_test_zero anchor vs ha h (fun _ => 𝟘) 𝟘
      (fun _ _ => rfl)
  rw [hpoint, hzero, zero_add] at hlinear
  exact hlinear

theorem omegaComputedPair_refined_unit_endpoint_current
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v)
    (ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [u, v] → InL x ws) :
    omegaIndependentBoundaryCurrentValue u ws (hsub u (Or.inl rfl))
      (fun x => natCast (omegaComputedDistance u v) *
        omegaComputedPairPotential u v (omegaTerminalImpulse v) x)
      (omegaTerminalImpulse v) = 𝟙 := by
  have hdist : (natCast (omegaComputedDistance u v) : QStar) ≠ 𝟘 := by
    apply LocalStar.ne_zero_of_pos
    exact omegaConfluentDistance_cast_pos u v (omegaComputedConfluentPath u v) hne
  rw [omegaCurrentValue_scale_source,
    omegaComputedPair_refined_endpoint_current u v hne ws hsub]
  exact LocalStar.mul_inv_self hdist


theorem omegaComputedPair_refined_unit_new_terminal_zero
    (u v : OmegaNode TreeN.zero)
    (ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [u, v] → InL x ws)
    (x : OmegaNode TreeN.zero) (hx : ¬ InL x [u, v]) :
    omegaIndependentBoundaryCurrentValue u ws (hsub u (Or.inl rfl))
      (fun z => natCast (omegaComputedDistance u v) *
        omegaComputedPairPotential u v (omegaTerminalImpulse v) z)
      (omegaTerminalImpulse x) = 𝟘 := by
  rw [omegaCurrentValue_scale_source,
    omegaComputedPair_refined_new_terminal_zero u v ws hsub
      (omegaTerminalImpulse v) x hx, mul_zero]

theorem omegaComputedPair_refined_unit_anchor_current
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v)
    (ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ x, InL x [u, v] → InL x ws) :
    omegaIndependentBoundaryCurrentValue u ws (hsub u (Or.inl rfl))
      (fun z => natCast (omegaComputedDistance u v) *
        omegaComputedPairPotential u v (omegaTerminalImpulse v) z)
      (omegaTerminalImpulse u) = -𝟙 := by
  have hdist : (natCast (omegaComputedDistance u v) : QStar) ≠ 𝟘 := by
    apply LocalStar.ne_zero_of_pos
    exact omegaConfluentDistance_cast_pos u v (omegaComputedConfluentPath u v) hne
  rw [omegaCurrentValue_scale_source,
    omegaCurrentValue_refinement_eq u [u, v] ws (Or.inl rfl) hsub
      (omegaTerminalImpulse v) (omegaTerminalImpulse u)
      (omegaComputedPairPotential u v (omegaTerminalImpulse v))
      (omegaComputedPairEnergy u v (omegaTerminalImpulse v))
      (omegaComputedPair_isFreeResponse u v (omegaTerminalImpulse v))]
  change (natCast (omegaComputedDistance u v) : QStar) *
    omegaFiniteDtNMatrix u [u, v] (Or.inl rfl) v u = -𝟙
  rw [← omegaPairFastDtNEntry_correct u v v u,
    (omegaPairDtN_four_entries u v hne).2.2.1,
    omegaPairReducedConductance_eq_inverse_distance u v hne,
    mul_neg, LocalStar.mul_inv_self hdist]

end Rootless
end LocalStar
