-- R75C (Claude): separation of named Haar classes by all local stage traces.
-- Section 1 = R74_StageTraceFibers.lean verbatim (host-checked; #print lines removed,
-- one extra import for G707). Section 2 is new.
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G707HaarDirectedResponseConvergence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

-- R74: exact finite-stage fibers; not a global isometry or a full Hilbert completeness theorem.
theorem r74_trace_eq_iff_stage_eq (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r73HaarLocalTrace p a A = r73HaarLocalTrace p a B ↔
      omegaHaarCompletion_sectorStage p a A = omegaHaarCompletion_sectorStage p a B := by
  constructor
  · intro h
    apply Subtype.ext
    apply omegaHaarFormEmbed_injective
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
    change omegaHaarFormEmbed
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
      (omegaHaarCompletion_sectorStage p a A).val =
      omegaHaarFormEmbed
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
      (omegaHaarCompletion_sectorStage p a B).val at h
    exact h
  · intro h
    unfold r73HaarLocalTrace
    rw [h]

theorem r74_trace_eq_implies_projection_eq (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (h : r73HaarLocalTrace p a A = r73HaarLocalTrace p a B) :
    omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p a B := by
  have hs := (r74_trace_eq_iff_stage_eq p a A B).mp h
  unfold omegaHaarCompletion_reminimize
  rw [hs]

theorem r74_trace_injective_on_projection_fixed (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (hA : omegaHaarCompletion_reminimize p a A = A)
    (hB : omegaHaarCompletion_reminimize p a B = B)
    (ht : r73HaarLocalTrace p a A = r73HaarLocalTrace p a B) : A = B := by
  have he := r74_trace_eq_implies_projection_eq p a A B ht
  exact hA.symm.trans (he.trans hB)

theorem r74_all_traces_eq_iff_all_stages_eq (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    (∀ a : OmegaHaarAnchorIndex, r73HaarLocalTrace p a A = r73HaarLocalTrace p a B) ↔
      (∀ a : OmegaHaarAnchorIndex,
        omegaHaarCompletion_sectorStage p a A = omegaHaarCompletion_sectorStage p a B) := by
  constructor
  · intro h a
    exact (r74_trace_eq_iff_stage_eq p a A B).mp (h a)
  · intro h a
    exact (r74_trace_eq_iff_stage_eq p a A B).mpr (h a)

theorem r74_all_traces_eq_implies_all_projections_eq (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ a : OmegaHaarAnchorIndex, r73HaarLocalTrace p a A = r73HaarLocalTrace p a B) :
    ∀ a : OmegaHaarAnchorIndex,
      omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p a B := by
  intro a
  exact r74_trace_eq_implies_projection_eq p a A B (h a)

end Rootless
end LocalStar

namespace LocalStar
namespace Rootless

/-! ### R75C: the directed projection family separates named Haar classes -/

/-- If all concrete stage projections of `A` and `B` agree, then `A = B`.
Proof: `P_a (A - B) = 0` for every anchor, so every residual of `A - B` is
`A - B` itself; G707 makes residual energies eventually `≤ eps k`, hence
`E(A - B) = 0`, and positive definiteness gives `A = B`.  No choice. -/
theorem r75C_eq_of_all_projections_eq (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ a : OmegaHaarAnchorIndex,
      omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p a B) :
    A = B := by
  let D := omegaHaarCompletion_difference p A B
  have hPD : ∀ a, (omegaHaarNamedEnergyCompletion_pinned p
      (omegaHaarCompletion_reminimize p a D)).potential = fun _ => 𝟘 := by
    intro a
    change (omegaHaarNamedEnergyCompletion_pinned p
      (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_difference p A B))).potential = _
    rw [omegaHaarCompletion_reminimize_difference, h a, omegaHaarCompletion_difference_pinned]
    funext v
    exact add_neg_cancel _
  have hres : ∀ a, omegaHaarCompletion_residual p a D = D := by
    intro a
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    apply omegaPinnedReal_ext
    intro v
    rw [omegaHaarCompletion_residual_pinned, hPD a]
    show _ + -(𝟘 : TreeR QStar) = _
    rw [neg_zero, add_zero]
  have hsmall : ∀ k, omegaHaarCompletion_energy p D ≤ TreeR.ofQ (eps (K := QStar) k) := by
    intro k
    obtain ⟨a, ha⟩ := r185Directed_response_energy p D k
    have hk := ha a (omegaHaarAnchorLE_refl a)
    rw [hres a] at hk
    exact hk
  have hle : omegaHaarCompletion_energy p D ≤ 𝟘 := by
    rw [TreeR.le_def]
    apply TreeR.rnonneg_of_forall_add_eps
    intro k
    have hk := hsmall k
    rw [TreeR.le_def] at hk
    rw [zero_add, add_comm]
    exact hk
  have hE : omegaHaarCompletion_energy p D = 𝟘 :=
    TreeR.le_antisymm hle (omegaHaarCompletion_energy_nonneg p D)
  have hz := (omegaHaarCompletion_energy_zero_iff p D).mp hE
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  have hv := congrArg (fun X : OmegaPinnedRealEnergyCarrier p => X.potential v) hz
  change (omegaHaarNamedEnergyCompletion_pinned p
    (omegaHaarCompletion_difference p A B)).potential v = 𝟘 at hv
  rw [omegaHaarCompletion_difference_pinned] at hv
  change (omegaHaarNamedEnergyCompletion_pinned p A).potential v +
    -(omegaHaarNamedEnergyCompletion_pinned p B).potential v = 𝟘 at hv
  rw [← add_zero ((omegaHaarNamedEnergyCompletion_pinned p A).potential v),
    ← neg_add_cancel ((omegaHaarNamedEnergyCompletion_pinned p B).potential v),
    ← add_assoc, hv, zero_add]

/-- **Separation by local traces**: a named Haar class is determined by the
family of all its local weighted stage traces. -/
theorem r75C_eq_of_all_traces_eq (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ a : OmegaHaarAnchorIndex, r73HaarLocalTrace p a A = r73HaarLocalTrace p a B) :
    A = B :=
  r75C_eq_of_all_projections_eq p A B
    (r74_all_traces_eq_implies_all_projections_eq p A B h)

/-- Equivalently: the joint trace map is injective. -/
theorem r75C_traces_separate (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    (∀ a : OmegaHaarAnchorIndex, r73HaarLocalTrace p a A = r73HaarLocalTrace p a B) ↔ A = B :=
  ⟨r75C_eq_of_all_traces_eq p A B, fun h _ => by rw [h]⟩

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r75C_eq_of_all_projections_eq
#print axioms LocalStar.Rootless.r75C_eq_of_all_traces_eq
#print axioms LocalStar.Rootless.r75C_traces_separate
