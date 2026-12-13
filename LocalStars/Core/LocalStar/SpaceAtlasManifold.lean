module

public import LocalStar.CompletionLifting
public import LocalStar.PrefixUniformCompletion
public import LocalStar.RealTopologyBridge

@[expose] public section

/-!
# Task 30 — structural atlas: energy/scalar transfer and manifold status of the boundaries

This module only **combines existing kernel-checked theorems** (and the new Task 30 modules) into
single statements that make the classification of the structural atlas checkable.  No new
carrier, number system or topology is introduced.

* `energy_scalar_transfer` — for a positive form with an evaluation bound and a potential with
  value `1` somewhere: modulus-free or modulated unrestricted completeness of the energy
  completion `Comp Q` forces unrestricted completeness of the scalar line `TreeR QStar`; finitely
  supported choice gives tracked completeness; `ChoiceNN` upgrades modulated to modulus-free
  completeness.  (`energy_needs_scalar`: contrapositive.)  No unconditional completeness claim.
* `boundary_atlas` — for an alphabet with decidable equality and two distinct letters (in
  particular `Child b`, `b ≥ 2`): no isolated points, not connected, no zero-dimensional chart, no
  chart into the real line **provided** the balls around `0` are connected (the conditional no-go,
  reduced to the origin by `intervalsConnected_iff_origin`), and compact iff the fan principle.
* `omega_not_locally_compact` — the omega-branching boundary is nowhere locally compact.
* `unary_boundary_atlas` — `b = 1`: a single ray, compact, an isolated point with a global chart to
  the one-point space; `b = 0`: no ray at all.
-/

open CSR CRing TField TOField FinSum ListOps TreeR Topology
open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace SpaceAtlas

open Energy RayUniform

variable {b : TreeN}

/-- **Energy completion versus scalar completeness** (combination of existing theorems). -/
theorem energy_scalar_transfer {Q : PosForm b} {r : TreeN} (hE : Q.EvalBound r) (v : FinPot b)
    {x0 : Word (Child b)} (hv : v.fn x0 = 𝟙) :
    (CompModFreeComplete Q → TreeR.UnrestrictedCompleteness QStar) ∧
    (CompComplete Q → TreeR.UnrestrictedCompleteness QStar) ∧
    (CompComplete Q ↔ CompCauchyApprox Q) ∧
    (FinPotChoice b → CompCompleteMod Q) ∧
    (TreeR.ChoiceNN → CompComplete Q → CompModFreeComplete Q) :=
  ⟨fun h => scalarComplete_of_compComplete hE v hv (complete_of_modFree h),
    scalarComplete_of_compComplete hE v hv,
    ⟨complete_iff_approx.1, complete_iff_approx.2⟩,
    complete_of_finPotChoice,
    modFree_of_choiceNN⟩

/-- Contrapositive: a refutation of scalar completeness would refute energy completeness. -/
theorem energy_needs_scalar {Q : PosForm b} {r : TreeN} (hE : Q.EvalBound r) (v : FinPot b)
    {x0 : Word (Child b)} (hv : v.fn x0 = 𝟙) (hs : ¬ TreeR.UnrestrictedCompleteness QStar) :
    ¬ CompComplete Q ∧ ¬ CompModFreeComplete Q :=
  ⟨fun h => hs ((energy_scalar_transfer hE v hv).2.1 h),
    fun h => hs ((energy_scalar_transfer hE v hv).1 h)⟩

/-- **Boundary atlas** for an alphabet with at least two decidable letters. -/
theorem boundary_atlas {α : Type} [DecidableEq α] [TwoLetters α] :
    (∀ r : Ray α, ¬ (Ray.prefixTopology α).IsolatedPoint r) ∧
    ¬ (Ray.prefixTopology α).Connected (fun _ => True) ∧
    (∀ c : Chart (Ray.prefixTopology α) pointTopology, (∃ x, c.U x) → False) ∧
    (∀ (K : Type) [TOField K], (∀ k : TreeN, (realTopology K).Connected (Ball 𝟘 k)) →
      ∀ c : Chart (Ray.prefixTopology α) (realTopology K), (∃ x, c.U x) → False) ∧
    (∀ (enum : List α), (∀ a, InL a enum) →
      ((Ray.prefixTopology α).Compact (fun _ => True) ↔ FanPrinciple α)) :=
  ⟨Ray.not_isolated, Ray.boundary_disconnected, fun c hx => Ray.no_zero_dim_chart c hx,
    fun _ _ h c hx => no_chart_into_real (intervalsConnected_iff_origin.2 h) c hx,
    fun enum henum => compact_iff_fan enum henum TwoLetters.l0⟩

/-- The omega-branching boundary is nowhere locally compact (existing theorem). -/
theorem omega_not_locally_compact (r : Ray TreeN) :
    ¬ (Ray.prefixTopology TreeN).LocallyCompactAt r :=
  Ray.not_locallyCompactAt r

/-- **Arities zero and one.** -/
theorem unary_boundary_atlas :
    (Ray (Child TreeN.zero) → False) ∧
    (∃ r : Ray (Child TreeN.one), ∀ r', r' = r) ∧
    (Ray.prefixTopology (Child TreeN.one)).Compact (fun _ => True) ∧
    (∀ r : Ray (Child TreeN.one), (Ray.prefixTopology (Child TreeN.one)).IsolatedPoint r) ∧
    (∀ x, Ray.unaryChart.U x) :=
  ⟨ray_b0_empty, Ray.unary_singleton, compact_b1, Ray.unary_isolated, Ray.unary_zero_manifold⟩

end SpaceAtlas

end LocalStar

end
