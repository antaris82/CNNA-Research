import Rootless_Global.G191GreenUnitCurrentSuperposition

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The primitive terminal impulse is exactly the point indicator from the
    project's finite-sum library; no parallel indicator is introduced. -/
theorem omegaTerminalImpulse_eq_pt
    (v x : OmegaNode TreeN.zero) :
    omegaTerminalImpulse v x = pt v x := by
  by_cases h : x = v
  · subst x
    rw [omegaTerminalImpulse_self, pt_self]
  · rw [omegaTerminalImpulse_other v x h, pt_ne h]

/-- Exact interpolation on a duplicate-free list. The equality is only
    asserted on its terminal vertices, not on the whole infinite tree. -/
theorem omegaTerminalImpulse_spans_trace
    (vs : List (OmegaNode TreeN.zero)) (hn : NodupL vs)
    (h : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (hx : InL x vs) :
    sumL vs (fun v => h v * omegaTerminalImpulse v x) = h x := by
  have he :
      sumL vs (fun v => h v * omegaTerminalImpulse v x) =
        sumL vs (fun v => h v * pt x v) :=
    sumL_congr (fun v _ => by rw [omegaTerminalImpulse_eq_pt, pt_comm])
  rw [he]
  exact sumL_mul_pt hn hx h

/-- A finite list of tests can be brought out of the actual, computed
    boundary-current functional using G177's test-linearity. -/
theorem omegaCurrentValue_test_impulse_sum
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g coeff : OmegaNode TreeN.zero → QStar)
    (ts : List (OmegaNode TreeN.zero)) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g
        (fun x => sumL ts (fun v => coeff v * omegaTerminalImpulse v x)) =
      sumL ts (fun v => coeff v *
        omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v)) := by
  induction ts with
  | nil =>
      change omegaIndependentBoundaryCurrentValue anchor vs ha g (fun _ => 𝟘) = 𝟘
      exact omegaCurrentValue_constant_test_zero anchor vs ha g
        (fun _ => 𝟘) 𝟘 (fun _ _ => rfl)
  | cons v rest ih =>
      have hswap :
          (fun x => sumL (v :: rest)
            (fun w => coeff w * omegaTerminalImpulse w x)) =
          (fun x => sumL rest
            (fun w => coeff w * omegaTerminalImpulse w x) +
              coeff v * omegaTerminalImpulse v x) := by
        funext x
        change coeff v * omegaTerminalImpulse v x +
          sumL rest (fun w => coeff w * omegaTerminalImpulse w x) = _
        exact add_comm _ _
      rw [hswap, omegaCurrentValue_linear_test, ih]
      change sumL rest (fun w => coeff w *
          omegaIndependentBoundaryCurrentValue anchor vs ha g
            (omegaTerminalImpulse w)) +
        coeff v * omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v) =
        coeff v * omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v) +
        sumL rest (fun w => coeff w *
          omegaIndependentBoundaryCurrentValue anchor vs ha g
            (omegaTerminalImpulse w))
      exact add_comm _ _

/-- For a finite, duplicate-free terminal list, vanishing current on
    every terminal impulse implies vanishing against EVERY test trace.
    This is the nontrivial missing premise in applying G123. -/
theorem omegaCurrentValue_impulse_complete
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g : OmegaNode TreeN.zero → QStar)
    (hz : ∀ v, InL v vs →
      omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v) = 𝟘)
    (h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g h = 𝟘 := by
  calc
    omegaIndependentBoundaryCurrentValue anchor vs ha g h =
      omegaIndependentBoundaryCurrentValue anchor vs ha g
        (fun x => sumL vs (fun v => h v * omegaTerminalImpulse v x)) :=
          omegaCurrentValue_test_trace_congr anchor vs ha g h _
            (fun x hx => (omegaTerminalImpulse_spans_trace vs hn h x hx).symm)
    _ = sumL vs (fun v => h v *
          omegaIndependentBoundaryCurrentValue anchor vs ha g
            (omegaTerminalImpulse v)) :=
      omegaCurrentValue_test_impulse_sum anchor vs ha g h vs
    _ = 𝟘 := by
      apply sumL_eq_zero
      intro v hv
      rw [hz v hv, mul_zero]

/-- G123's radical criterion, now derived from a finite family of concrete
    impulse tests. This is a gauge claim, NOT equality of global functions. -/
theorem omegaCurrentValue_impulse_zero_constant_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g : OmegaNode TreeN.zero → QStar)
    (hz : ∀ v, InL v vs →
      omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v) = 𝟘) :
    ∀ v, InL v vs → g v = g anchor := by
  have hzero := omegaCurrentValue_impulse_complete anchor vs ha hn g hz g
  have hf := omegaIndependentBoundaryCurrentValue_correct anchor vs ha g g
  rw [hzero] at hf
  exact omegaIndependentFlux_zero_diagonal_constant_trace anchor vs ha g hf

/-- Matching currents on the terminal impulse tests separates two
    boundary traces modulo their common constant (not pointwise on Ω). -/
theorem omegaCurrentValue_impulse_equal_gauge
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g h : OmegaNode TreeN.zero → QStar)
    (heq : ∀ v, InL v vs →
      omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v) =
        omegaIndependentBoundaryCurrentValue anchor vs ha h
          (omegaTerminalImpulse v)) :
    ∀ v, InL v vs →
      g v + (-𝟙) * h v = g anchor + (-𝟙) * h anchor := by
  let d : OmegaNode TreeN.zero → QStar := fun v => g v + (-𝟙) * h v
  have hz : ∀ v, InL v vs →
      omegaIndependentBoundaryCurrentValue anchor vs ha d
        (omegaTerminalImpulse v) = 𝟘 := by
    intro v hv
    change omegaIndependentBoundaryCurrentValue anchor vs ha
      (fun x => g x + (-𝟙) * h x) (omegaTerminalImpulse v) = 𝟘
    rw [omegaCurrentValue_linear_source, heq v hv,
      neg_mul, one_mul, add_neg_cancel]
  have hd := omegaCurrentValue_impulse_zero_constant_trace anchor vs ha hn d hz
  exact hd

/-- Two equally anchored boundary traces are exactly equal as soon as
    their terminal-impulse currents agree. -/
theorem omegaCurrentValue_impulse_equal_anchored
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g h : OmegaNode TreeN.zero → QStar)
    (hg : g anchor = 𝟘) (hh : h anchor = 𝟘)
    (heq : ∀ v, InL v vs →
      omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v) =
        omegaIndependentBoundaryCurrentValue anchor vs ha h
          (omegaTerminalImpulse v)) :
    ∀ v, InL v vs → g v = h v := by
  have hGauge := omegaCurrentValue_impulse_equal_gauge anchor vs ha hn g h heq
  intro v hv
  have hd : g v + -h v = 𝟘 := by
    have eq := hGauge v hv
    rw [hg, hh] at eq
    change g v + (-𝟙) * h v = (𝟘 : QStar) + (-𝟙) * 𝟘 at eq
    rw [neg_mul, one_mul, mul_zero, add_zero] at eq
    exact eq
  calc
    g v = (g v + -h v) + h v :=
      (LocalStar.sub_add_cancel' (g v) (h v)).symm
    _ = 𝟘 + h v := congrArg (fun q : QStar => q + h v) hd
    _ = h v := zero_add _

/-- Impulse functions form a partition of unity ON the enumerated
    terminals, provided that they are not duplicated. -/
theorem omegaTerminalImpulse_partition_on_terminals
    (vs : List (OmegaNode TreeN.zero)) (hn : NodupL vs)
    (x : OmegaNode TreeN.zero) (hx : InL x vs) :
    sumL vs (fun v => omegaTerminalImpulse v x) = 𝟙 := by
  calc
    sumL vs (fun v => omegaTerminalImpulse v x) =
        sumL vs (fun v => (𝟙 : QStar) * omegaTerminalImpulse v x) := by
      apply sumL_congr
      intro v _
      exact (one_mul _).symm
    _ = sumL vs (fun v => (𝟙 : QStar) * pt x v) := by
      apply sumL_congr
      intro v _
      rw [omegaTerminalImpulse_eq_pt, pt_comm]
    _ = 𝟙 := sumL_mul_pt hn hx (fun _ => 𝟙)

/-- Charge neutrality of any concrete finite DtN output. Since the
    terminal impulses sum to the constant-one trace, all terminal
    currents sum to zero. -/
theorem omegaCurrentValue_terminal_total_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g : OmegaNode TreeN.zero → QStar) :
    sumL vs (fun v =>
      omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v)) = 𝟘 := by
  have hs := omegaCurrentValue_test_impulse_sum anchor vs ha g
    (fun _ => 𝟙) vs
  have hunit :
      (fun x => sumL vs (fun v => (𝟙 : QStar) * omegaTerminalImpulse v x)) =
      (fun x => sumL vs (fun v => omegaTerminalImpulse v x)) := by
    funext x
    apply sumL_congr
    intro v _
    exact one_mul _
  rw [hunit] at hs
  have hconstant :
      omegaIndependentBoundaryCurrentValue anchor vs ha g
        (fun x => sumL vs (fun v => omegaTerminalImpulse v x)) =
      omegaIndependentBoundaryCurrentValue anchor vs ha g (fun _ => 𝟙) := by
    apply omegaCurrentValue_test_trace_congr
    intro x hx
    exact omegaTerminalImpulse_partition_on_terminals vs hn x hx
  have hzero := omegaCurrentValue_constant_test_zero anchor vs ha g
    (fun _ => 𝟙) 𝟙 (fun _ _ => rfl)
  have hsum :
      sumL vs (fun v => (𝟙 : QStar) *
        omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v)) = 𝟘 := by
    rw [← hs, hconstant]
    exact hzero
  calc
    sumL vs (fun v =>
      omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v)) =
      sumL vs (fun v => (𝟙 : QStar) *
        omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v)) := by
        apply sumL_congr
        intro v _
        exact (one_mul _).symm
    _ = 𝟘 := hsum

/-- Vanishing at all NONANCHOR terminals forces the anchor current to
    vanish as well, by neutrality; no current is silently discarded. -/
theorem omegaCurrentValue_nonanchor_zero_anchor
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g : OmegaNode TreeN.zero → QStar)
    (hz : ∀ v, InL v vs → v ≠ anchor →
      omegaIndependentBoundaryCurrentValue anchor vs ha g
        (omegaTerminalImpulse v) = 𝟘) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g
      (omegaTerminalImpulse anchor) = 𝟘 := by
  let a : QStar := omegaIndependentBoundaryCurrentValue anchor vs ha g
    (omegaTerminalImpulse anchor)
  have hsum :
      sumL vs (fun v =>
        omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v)) = a := by
    calc
      sumL vs (fun v =>
        omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v)) =
        sumL vs (fun v => a * pt anchor v) := by
          apply sumL_congr
          intro v hv
          by_cases he : v = anchor
          · subst v
            rw [pt_self, mul_one]
          · rw [hz v hv he, pt_ne he, mul_zero]
      _ = a := sumL_mul_pt hn ha (fun _ => a)
  have htotal := omegaCurrentValue_terminal_total_zero anchor vs ha hn g
  rw [hsum] at htotal
  exact htotal

/-- The nonanchor currents alone are a complete coordinate system for
    the boundary dual, modulo the constant potential gauge. -/
theorem omegaCurrentValue_nonanchor_equal_gauge
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g h : OmegaNode TreeN.zero → QStar)
    (heq : ∀ v, InL v vs → v ≠ anchor →
      omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v) =
        omegaIndependentBoundaryCurrentValue anchor vs ha h
          (omegaTerminalImpulse v)) :
    ∀ v, InL v vs →
      g v + (-𝟙) * h v = g anchor + (-𝟙) * h anchor := by
  let d : OmegaNode TreeN.zero → QStar := fun v => g v + (-𝟙) * h v
  have hnon : ∀ v, InL v vs → v ≠ anchor →
      omegaIndependentBoundaryCurrentValue anchor vs ha d
        (omegaTerminalImpulse v) = 𝟘 := by
    intro v hv hne
    change omegaIndependentBoundaryCurrentValue anchor vs ha
      (fun x => g x + (-𝟙) * h x) (omegaTerminalImpulse v) = 𝟘
    rw [omegaCurrentValue_linear_source, heq v hv hne,
      neg_mul, one_mul, add_neg_cancel]
  have hanchor := omegaCurrentValue_nonanchor_zero_anchor anchor vs ha hn d hnon
  have hall : ∀ v, InL v vs →
      omegaIndependentBoundaryCurrentValue anchor vs ha d
        (omegaTerminalImpulse v) = 𝟘 := by
    intro v hv
    by_cases he : v = anchor
    · subst v
      exact hanchor
    · exact hnon v hv he
  exact omegaCurrentValue_impulse_zero_constant_trace anchor vs ha hn d hall

/-- Inverse uniqueness: matching the nonanchor currents of two zero-anchored
    traces suffices for exact equality on all terminals. -/
theorem omegaCurrentValue_nonanchor_equal_anchored
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (hn : NodupL vs) (g h : OmegaNode TreeN.zero → QStar)
    (hg : g anchor = 𝟘) (hh : h anchor = 𝟘)
    (heq : ∀ v, InL v vs → v ≠ anchor →
      omegaIndependentBoundaryCurrentValue anchor vs ha g
          (omegaTerminalImpulse v) =
        omegaIndependentBoundaryCurrentValue anchor vs ha h
          (omegaTerminalImpulse v)) :
    ∀ v, InL v vs → g v = h v := by
  have hGauge := omegaCurrentValue_nonanchor_equal_gauge
    anchor vs ha hn g h heq
  intro v hv
  have hd : g v + -h v = 𝟘 := by
    have eq := hGauge v hv
    rw [hg, hh] at eq
    change g v + (-𝟙) * h v = (𝟘 : QStar) + (-𝟙) * 𝟘 at eq
    rw [neg_mul, one_mul, mul_zero, add_zero] at eq
    exact eq
  calc
    g v = (g v + -h v) + h v :=
      (LocalStar.sub_add_cancel' (g v) (h v)).symm
    _ = 𝟘 + h v := congrArg (fun q : QStar => q + h v) hd
    _ = h v := zero_add _

end Rootless
end LocalStar
