import Rootless_Global.G176TwoTerminalFastResponseBridge
import Rootless_Global.G120BoundaryGaugeDescent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The computed boundary current depends only on the terminal trace of
    the test field, including for globally different extensions. -/
theorem omegaCurrentValue_test_trace_congr
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h k : OmegaNode TreeN.zero → QStar)
    (hhk : ∀ x, InL x vs → h x = k x) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g h =
      omegaIndependentBoundaryCurrentValue anchor vs ha g k := by
  have hB := omegaIndependentBoundaryFlux_trace_congr anchor vs g h k
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h) hhk
    (omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h)
  exact (omegaIndependentBoundaryCurrentValue_unique anchor vs ha g k
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h) hB).symm

/-- The numerical, already defined QStar-valued current is linear in
    the test trace, not just the relational current of G114. -/
theorem omegaCurrentValue_linear_test
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h k : OmegaNode TreeN.zero → QStar) (a : QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g
      (fun x => h x + a * k x) =
    omegaIndependentBoundaryCurrentValue anchor vs ha g h +
      a * omegaIndependentBoundaryCurrentValue anchor vs ha g k := by
  have hB := omegaIndependentFlux_linear_test anchor vs ha g h k a
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h)
    (omegaIndependentBoundaryCurrentValue anchor vs ha g k)
    (omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h)
    (omegaIndependentBoundaryCurrentValue_correct anchor vs ha g k)
  exact (omegaIndependentBoundaryCurrentValue_unique anchor vs ha g
    (fun x => h x + a * k x)
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h +
      a * omegaIndependentBoundaryCurrentValue anchor vs ha g k) hB)

/-- A constant terminal test carries no net primitive current. -/
theorem omegaCurrentValue_constant_test_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (a : QStar)
    (hh : ∀ x, InL x vs → h x = a) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g h = 𝟘 :=
  omegaIndependentBoundaryCurrentValue_unique anchor vs ha g h 𝟘
    (omegaIndependentFlux_constant_test_zero anchor vs ha g h a hh)

/-- Two distinct terminal impulses partition unity ON THE TWO TERMINALS.
    This makes no claim about their sum on the entire infinite Ω-tree. -/
theorem omegaPairImpulse_sum_terminal_constant
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v) :
    ∀ x, InL x [u, v] →
      omegaTerminalImpulse u x + omegaTerminalImpulse v x = 𝟙 := by
  intro x hx
  cases hx with
  | inl hu =>
      rw [hu]
      change (if u = u then (𝟙 : QStar) else 𝟘) +
        (if u = v then 𝟙 else 𝟘) = 𝟙
      rw [ite_eq_left rfl, ite_eq_right hne, add_zero]
  | inr hx =>
      cases hx with
      | inl hv =>
          rw [hv]
          have hvu : v ≠ u := fun h => hne h.symm
          change (if v = u then (𝟙 : QStar) else 𝟘) +
            (if v = v then 𝟙 else 𝟘) = 𝟙
          rw [ite_eq_right hvu, ite_eq_left rfl, zero_add]
      | inr hn => exact hn.elim

/-- Each row of the actual two-terminal DtN matrix sums to zero.
    The first argument 'source' is deliberately arbitrary. -/
theorem omegaPairCurrent_rowsum
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue u [u, v] (Or.inl rfl) g
        (omegaTerminalImpulse u) +
      omegaIndependentBoundaryCurrentValue u [u, v] (Or.inl rfl) g
        (omegaTerminalImpulse v) = 𝟘 := by
  have hlinear := omegaCurrentValue_linear_test u [u, v]
    (Or.inl rfl) g (omegaTerminalImpulse u) (omegaTerminalImpulse v) 𝟙
  have hpoint :
      (fun x => omegaTerminalImpulse u x +
        (𝟙 : QStar) * omegaTerminalImpulse v x) =
      (fun x => omegaTerminalImpulse u x + omegaTerminalImpulse v x) := by
    funext x
    rw [one_mul]
  rw [hpoint, one_mul] at hlinear
  have hconst : omegaIndependentBoundaryCurrentValue u [u, v]
      (Or.inl rfl) g
      (fun x => omegaTerminalImpulse u x + omegaTerminalImpulse v x) = 𝟘 := by
    calc
      omegaIndependentBoundaryCurrentValue u [u, v] (Or.inl rfl) g
          (fun x => omegaTerminalImpulse u x + omegaTerminalImpulse v x) =
        omegaIndependentBoundaryCurrentValue u [u, v] (Or.inl rfl) g
          (fun _ => 𝟙) :=
          omegaCurrentValue_test_trace_congr u [u, v] (Or.inl rfl)
            g _ _ (omegaPairImpulse_sum_terminal_constant u v hne)
      _ = 𝟘 := omegaCurrentValue_constant_test_zero u [u, v]
        (Or.inl rfl) g (fun _ => 𝟙) 𝟙 (fun _ _ => rfl)
  rw [hconst] at hlinear
  exact hlinear.symm

/-- Fast two-terminal matrix entries need not evaluate the G172 recursion. -/
def omegaPairFastDtNEntry
    (u v x y : OmegaNode TreeN.zero) : QStar :=
  omegaPairFastCurrent u v (omegaTerminalImpulse x) (omegaTerminalImpulse y)

theorem omegaPairFastDtNEntry_correct
    (u v x y : OmegaNode TreeN.zero) :
    omegaPairFastDtNEntry u v x y =
      omegaFiniteDtNMatrix u [u, v] (Or.inl rfl) x y :=
  omegaPairFastCurrent_eq_general u v (omegaTerminalImpulse x)
    (omegaTerminalImpulse y)

/-- The two-terminal DtN matrix is a rank-one Laplacian block,
    relative to the actual computed scalar diagonal; no grounding. -/
theorem omegaPairDtN_four_entries
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v) :
    let c := omegaPairFastDtNDiagonal u v
    omegaPairFastDtNEntry u v u u = c ∧
    omegaPairFastDtNEntry u v u v = -c ∧
    omegaPairFastDtNEntry u v v u = -c ∧
    omegaPairFastDtNEntry u v v v = c := by
  have hrowu := omegaPairCurrent_rowsum u v hne (omegaTerminalImpulse u)
  have hrowv := omegaPairCurrent_rowsum u v hne (omegaTerminalImpulse v)
  have hsym : omegaPairFastDtNEntry u v v u =
      omegaPairFastDtNEntry u v u v := by
    rw [omegaPairFastDtNEntry_correct, omegaPairFastDtNEntry_correct]
    exact omegaFiniteDtNMatrix_symmetric u [u, v] (Or.inl rfl) v u
      (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have hdiag : omegaPairFastDtNEntry u v u u =
      omegaPairFastDtNDiagonal u v := by
    rw [omegaPairFastDtNEntry_correct]
    exact (omegaPairFastDtNDiagonal_correct u v).symm
  have hsumu : omegaPairFastDtNEntry u v u u +
      omegaPairFastDtNEntry u v u v = 𝟘 := by
    rw [omegaPairFastDtNEntry_correct, omegaPairFastDtNEntry_correct]
    exact hrowu
  have hsumv : omegaPairFastDtNEntry u v v u +
      omegaPairFastDtNEntry u v v v = 𝟘 := by
    rw [omegaPairFastDtNEntry_correct, omegaPairFastDtNEntry_correct]
    exact hrowv
  have hoff : omegaPairFastDtNEntry u v u v =
      -omegaPairFastDtNDiagonal u v := by
    calc
      omegaPairFastDtNEntry u v u v =
          (-omegaPairFastDtNEntry u v u u +
            omegaPairFastDtNEntry u v u u) +
              omegaPairFastDtNEntry u v u v := by
        rw [neg_add_cancel, zero_add]
      _ = -omegaPairFastDtNEntry u v u u +
            (omegaPairFastDtNEntry u v u u +
              omegaPairFastDtNEntry u v u v) := add_assoc _ _ _
      _ = -omegaPairFastDtNEntry u v u u + 𝟘 := by rw [hsumu]
      _ = -omegaPairFastDtNDiagonal u v := by rw [add_zero, hdiag]
  have hvv : omegaPairFastDtNEntry u v v v =
      omegaPairFastDtNDiagonal u v := by
    calc
      omegaPairFastDtNEntry u v v v =
          (-omegaPairFastDtNEntry u v v u +
            omegaPairFastDtNEntry u v v u) +
              omegaPairFastDtNEntry u v v v := by
        rw [neg_add_cancel, zero_add]
      _ = -omegaPairFastDtNEntry u v v u +
            (omegaPairFastDtNEntry u v v u +
              omegaPairFastDtNEntry u v v v) := add_assoc _ _ _
      _ = -omegaPairFastDtNEntry u v v u + 𝟘 := by rw [hsumv]
      _ = -(-omegaPairFastDtNDiagonal u v) := by rw [add_zero, hsym, hoff]
      _ = omegaPairFastDtNDiagonal u v := neg_neg _
  exact ⟨hdiag, hoff, hsym.trans hoff, hvv⟩

end Rootless
end LocalStar
