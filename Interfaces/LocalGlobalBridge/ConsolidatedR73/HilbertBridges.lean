import ConsolidatedR58.HaarStrongClosedOfChoice
import Rootless_Global.G707HaarDirectedResponseConvergence
import Rootless_Global.G568HaarResponseCovariance
import ConsolidatedR61.HaarCauchySchwarz
import Rootless_Global.G551HaarCompletionReminimization
import Rootless_Global.G480HaarRealCylinderTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

/-! R73 exploratory research: squared energy distance and anchor-independent pairing.
    This file is a HOST CANDIDATE, not a kernel-checked module. -/

def r73HaarSqDist (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) : TreeR QStar :=
  omegaHaarCompletion_energy p (omegaHaarCompletion_difference p A B)

theorem r73_sqDist_nonneg (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    𝟘 ≤ r73HaarSqDist p A B :=
  omegaHaarCompletion_energy_nonneg p _

/-! Exactly the project-internal, supplied-modulus energy Cauchy notion,
    not a claim of completeness for arbitrary quotient-class sequences. -/
theorem r73_haarCauchy_iff_sqDist (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ ↔
      ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE (μ k) m →
        r73HaarSqDist p (A n) (A m) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  constructor
  · intro h k n m hn hm
    unfold r73HaarSqDist
    apply (omegaHaarCompletion_energy_exact p
      (omegaHaarCompletion_difference p (A n) (A m))).2
    intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    rw [omegaHaarCompletion_difference_pinned]
    exact h k n m hn hm F hF
  · intro h k n m hn hm F hF
    have he : omegaRealEnergyOn
        (fun v => (omegaHaarNamedEnergyCompletion_pinned p (A n)).potential v +
          -(omegaHaarNamedEnergyCompletion_pinned p (A m)).potential v) F ≤
        omegaHaarCompletion_energy p (omegaHaarCompletion_difference p (A n) (A m)) := by
      rw [← omegaHaarCompletion_difference_pinned]
      exact (omegaHaarCompletion_energy_exact p
        (omegaHaarCompletion_difference p (A n) (A m))).1 _ ⟨F,hF,rfl⟩
    exact TreeR.le_trans he (h k n m hn hm)

/-! Squared energy distance detects exactly the strong convergence of G548. -/
theorem r73_haarConverges_iff_sqDist (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (L : OmegaHaarNamedEnergyCompletion p) :
    OmegaHaarCompletionConverges p A L ↔
      ∀ k : TreeN, ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
        r73HaarSqDist p L (A n) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  constructor
  · intro h k
    obtain ⟨N,hN⟩ := h k
    refine ⟨N,fun n hn => ?_⟩
    unfold r73HaarSqDist
    apply (omegaHaarCompletion_energy_exact p
      (omegaHaarCompletion_difference p L (A n))).2
    intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    rw [omegaHaarCompletion_difference_pinned]
    exact hN n hn F hF
  · intro h k
    obtain ⟨N,hN⟩ := h k
    refine ⟨N,fun n hn F hF => ?_⟩
    have he : omegaRealEnergyOn
        (fun v => (omegaHaarNamedEnergyCompletion_pinned p L).potential v +
          -(omegaHaarNamedEnergyCompletion_pinned p (A n)).potential v) F ≤
        omegaHaarCompletion_energy p (omegaHaarCompletion_difference p L (A n)) := by
      rw [← omegaHaarCompletion_difference_pinned]
      exact (omegaHaarCompletion_energy_exact p
        (omegaHaarCompletion_difference p L (A n))).1 _ ⟨F,hF,rfl⟩
    exact TreeR.le_trans he (hN n hn)

/-! Change of gauge/anchor is an isometry for BOTH the form and squared distance. -/
theorem r73_haarPair_rebase (p t : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair t (omegaHaarCompletion_rebase p t A)
      (omegaHaarCompletion_rebase p t B) = omegaHaarCompletion_pair p A B := by
  unfold omegaHaarCompletion_pair
  rw [← omegaHaarCompletion_rebase_add p t A B,
    omegaHaarCompletion_energy_rebase p t (omegaHaarCompletion_add p A B),
    omegaHaarCompletion_energy_rebase p t A,
    omegaHaarCompletion_energy_rebase p t B]

theorem r73_sqDist_rebase (p t : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r73HaarSqDist t (omegaHaarCompletion_rebase p t A)
      (omegaHaarCompletion_rebase p t B) = r73HaarSqDist p A B := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_rebase_difference p t A B,
    omegaHaarCompletion_energy_rebase p t (omegaHaarCompletion_difference p A B)]

/-! Every actually constructed stage projector contracts the squared energy distance. -/
theorem r73_sqDist_reminimize_le (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r73HaarSqDist p (omegaHaarCompletion_reminimize p a A)
      (omegaHaarCompletion_reminimize p a B) ≤ r73HaarSqDist p A B := by
  unfold r73HaarSqDist
  exact omegaHaarCompletion_reminimize_nonexpansive p a A B

/-! Continuity of the *concrete* projection, no arbitrary closed subspace assumption. -/
theorem r73_reminimize_strongContinuous (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (L : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarCompletionConverges p A L) :
    OmegaHaarCompletionConverges p (fun n => omegaHaarCompletion_reminimize p a (A n))
      (omegaHaarCompletion_reminimize p a L) := by
  apply (r73_haarConverges_iff_sqDist p _ _).2
  have h' := (r73_haarConverges_iff_sqDist p A L).1 h
  intro k
  obtain ⟨N,hN⟩ := h' k
  exact ⟨N,fun n hn => TreeR.le_trans (r73_sqDist_reminimize_le p a L (A n)) (hN n hn)⟩

/-! A Cauchy sequence remains Cauchy under each concrete stage projector. -/
theorem r73_reminimize_preservesCauchy (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN)
    (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ) :
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a (A n))) μ := by
  apply (r73_haarCauchy_iff_sqDist p _ μ).2
  have h' := (r73_haarCauchy_iff_sqDist p A μ).1 h
  intro k n m hn hm
  exact TreeR.le_trans (r73_sqDist_reminimize_le p a (A n) (A m)) (h' k n m hn hm)


/-! This deliberately removes the INPUT modulus only under an explicit countable
    choice hypothesis; no unconditional Hilbert completeness is asserted. -/
def r73HaarCauchyNoMod (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∀ k : TreeN, ∃ N : TreeN, ∀ n m : TreeN,
    TreeN.PathLE N n → TreeN.PathLE N m →
      r73HaarSqDist p (A n) (A m) ≤ TreeR.ofQ (eps (K := QStar) k)

theorem r73_haarCompleteNoMod_of_choice (p : OmegaNode TreeN.zero)
    (hc : TreeR.ChoiceNN) (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (h : r73HaarCauchyNoMod p A) :
    ∃ L : OmegaHaarNamedEnergyCompletion p, OmegaHaarCompletionConverges p A L := by
  obtain ⟨μ,hμ⟩ := hc
    (fun k N => ∀ n m : TreeN, TreeN.PathLE N n → TreeN.PathLE N m →
      r73HaarSqDist p (A n) (A m) ≤ TreeR.ofQ (eps (K := QStar) k)) h
  exact r56_haarNamed_complete_of_choice p hc A μ
    ((r73_haarCauchy_iff_sqDist p A μ).2 hμ)

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r73_sqDist_nonneg
#print axioms LocalStar.Rootless.r73_haarCauchy_iff_sqDist
#print axioms LocalStar.Rootless.r73_haarConverges_iff_sqDist
#print axioms LocalStar.Rootless.r73_haarPair_rebase
#print axioms LocalStar.Rootless.r73_sqDist_rebase
#print axioms LocalStar.Rootless.r73_sqDist_reminimize_le
#print axioms LocalStar.Rootless.r73_reminimize_strongContinuous
#print axioms LocalStar.Rootless.r73_reminimize_preservesCauchy


open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

/-! R73. The actual local carrier is OmegaHaarCompletion (succ (succ a.b)) hq.
    This is an explicit trace of an already NAMED global Haar class, not an
    isometry or a surjection onto the local completion. Kernel check pending. -/
def r73HaarLocalTrace (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    OmegaHaarCompletion (TreeN.succ (TreeN.succ a.b))
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) :=
  omegaHaarFormEmbed
    (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
    (omegaHaarCompletion_sectorStage p a A).val

theorem r73HaarLocalTrace_correct (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    OmegaRealCylinderTraceOf
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root
      (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p A) a.root).potential
      (r73HaarLocalTrace p a A) := by
  change OmegaHaarStageTrace a.root a.b
    (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p A) a.root).potential
    (omegaHaarCompletion_sectorStage p a A)
  exact omegaHaarCompletion_sectorStage_trace p a A

theorem r73HaarLocalTrace_unique (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p)
    (x : OmegaHaarCompletion (TreeN.succ (TreeN.succ a.b))
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))))
    (hx : OmegaRealCylinderTraceOf
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root
      (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p A) a.root).potential x) :
    x = r73HaarLocalTrace p a A :=
  omegaRealCylinderTrace_unique
    (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root _ _ _ hx
    (r73HaarLocalTrace_correct p a A)

/-! Different pinning of the same global class yields the same local trace. -/
theorem r73HaarLocalTrace_rebase (p t : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    r73HaarLocalTrace t a (omegaHaarCompletion_rebase p t A) =
      r73HaarLocalTrace p a A := by
  have hx := omegaHaarCompletion_sectorStage_trace p a A
  have hy := omegaHaarCompletion_sectorStage_trace t a (omegaHaarCompletion_rebase p t A)
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_comp] at hy
  have he := omegaHaarStageTrace_unique a _ _ _ hx hy
  exact congrArg (fun x : OmegaHaarBalancedStage a.b =>
    omegaHaarFormEmbed
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) x.val) he.symm

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r73HaarLocalTrace_correct
#print axioms LocalStar.Rootless.r73HaarLocalTrace_unique
#print axioms LocalStar.Rootless.r73HaarLocalTrace_rebase

#print axioms LocalStar.Rootless.r73HaarSqDist
#print axioms LocalStar.Rootless.r73HaarLocalTrace

#print axioms LocalStar.Rootless.r73HaarCauchyNoMod
#print axioms LocalStar.Rootless.r73_haarCompleteNoMod_of_choice
