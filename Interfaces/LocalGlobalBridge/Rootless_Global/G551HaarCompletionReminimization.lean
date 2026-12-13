import Rootless_Global.G547HaarCompletionEmbedding
import Rootless_Global.G549HaarCompletionEnergyAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarStageTrace_unique (a : OmegaHaarAnchorIndex) (U : OmegaNode TreeN.zero → TreeR QStar)
    (x y : OmegaHaarBalancedStage a.b) (hx : OmegaHaarStageTrace a.root a.b U x)
    (hy : OmegaHaarStageTrace a.root a.b U y) : x = y := by
  apply Subtype.ext
  apply omegaHaarFormEmbed_injective (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
  exact omegaRealCylinderTrace_unique (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root U _ _ hx hy

def omegaHaarNamedReminimize (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedStage :=
  let B := omegaHaarNamedEnergyRebase p a.root A
  let U := (omegaHaarNamedEnergyLimit a.root B).potential
  let D := omegaHaarNamedEnergyLimit_truncation a.root B
  let hq := natCast_pos (K := QStar) (TreeN.zero_lt_succ (TreeN.succ a.b))
  let hp := le_of_lt (omegaHaarBranching_sub_one_pos a.b)
  omegaHaarNamedStage_ofBalancedMC a
    (omegaPrimitiveTruncation_formMC a.b a.root hq hp (omegaHaarBranching_sub_one_pos a.b) U D)
    (omegaPrimitiveTruncation_formMC_balanced a.b a.root hq hp (omegaHaarBranching_sub_one_pos a.b) U D)

theorem omegaHaarNamedReminimize_stage_trace (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaHaarStageTrace a.root a.b (omegaPinnedRealRebase (omegaHaarNamedEnergyLimit p A) a.root).potential
      (omegaHaarNamedReminimize p a A).stage := by
  rw [← omegaHaarNamedEnergyLimit_rebase p a.root A]
  exact omegaPrimitiveTruncation_formMC_trace a.b a.root (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) (omegaHaarBranching_sub_one_pos a.b) _
    (omegaHaarNamedEnergyLimit_truncation a.root (omegaHaarNamedEnergyRebase p a.root A))

def omegaHaarCompletion_sectorStage (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    OmegaHaarNamedEnergyCompletion p → OmegaHaarBalancedStage a.b :=
  Quotient.lift (fun A => (omegaHaarNamedReminimize p a A).stage) (by
    intro A B h
    have he := (omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h
    have ht := omegaHaarNamedReminimize_stage_trace p a A
    rw [he] at ht
    exact omegaHaarStageTrace_unique a _ _ _ ht (omegaHaarNamedReminimize_stage_trace p a B))

theorem omegaHaarCompletion_sectorStage_trace (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    OmegaHaarStageTrace a.root a.b (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p A) a.root).potential
      (omegaHaarCompletion_sectorStage p a A) := by
  induction A using Quotient.ind with
  | _ X => exact omegaHaarNamedReminimize_stage_trace p a X

def omegaHaarCompletion_reminimize (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a (omegaHaarCompletion_sectorStage p a A))

theorem omegaHaarCompletion_reminimize_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a A) =
      omegaHaarGlobalUnion_pinned p (omegaHaarGlobalUnion_include a (omegaHaarCompletion_sectorStage p a A)) :=
  omegaHaarCompletion_includeUnion_pinned p _

theorem omegaHaarCompletion_reminimize_energy (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a A) =
      omegaHaarStageEnergy a.b (omegaHaarCompletion_sectorStage p a A) := by
  apply TreeR.lub_unique (omegaHaarCompletion_energy_exact p (omegaHaarCompletion_reminimize p a A))
  rw [omegaHaarCompletion_reminimize_pinned]
  exact omegaHaarGlobalGauge_energyInvariant p (omegaHaarGlobalUnion_include a (omegaHaarCompletion_sectorStage p a A))

theorem omegaHaarCompletion_reminimize_energy_le (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a A) ≤ omegaHaarCompletion_energy p A := by
  rw [omegaHaarCompletion_reminimize_energy]
  apply omegaHaarStageTrace_energy_le a.root a.b _ _ (omegaHaarCompletion_sectorStage_trace p a A)
  intro F hF
  rw [omegaPinnedRealRebase_energyOn]
  exact (omegaHaarCompletion_energy_exact p A).1 _ ⟨F,hF,rfl⟩

theorem omegaHaarCompletion_reminimize_rebase (p t : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_reminimize p a A) =
      omegaHaarCompletion_reminimize t a (omegaHaarCompletion_rebase p t A) := by
  have hx := omegaHaarCompletion_sectorStage_trace p a A
  have hy := omegaHaarCompletion_sectorStage_trace t a (omegaHaarCompletion_rebase p t A)
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_comp] at hy
  have he := omegaHaarStageTrace_unique a _ _ _ hx hy
  apply omegaHaarNamedEnergyCompletion_pinned_injective t
  rw [omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_reminimize_pinned,
    omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_rebase,he]

theorem omegaHaarCompletion_reminimize_probe_lower (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a A) +
      omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyCompletion_pinned p A).potential v +
        -(omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a A)).potential v) F ≤
      omegaHaarCompletion_energy p A := by
  let U := omegaHaarNamedEnergyCompletion_pinned p A
  let x := omegaHaarCompletion_sectorStage p a A
  let W := omegaHaarGlobalUnion_include a x
  have h := omegaHaarStageTrace_energy_lower a.root a.b (omegaPinnedRealRebase U a.root).potential x
    (omegaHaarCompletion_sectorStage_trace p a A) (omegaHaarCompletion_energy p A)
    (fun G hG => by rw [omegaPinnedRealRebase_energyOn]; exact (omegaHaarCompletion_energy_exact p A).1 _ ⟨G,hG,rfl⟩) F hF
  rw [omegaHaarCompletion_reminimize_energy,omegaHaarCompletion_reminimize_pinned]
  change omegaHaarStageEnergy a.b x + omegaRealEnergyOn (fun v => U.potential v + -(omegaHaarGlobalUnion_pinned p W).potential v) F ≤ _
  rw [← omegaPinnedRealRebase_difference_energyOn U (omegaHaarGlobalUnion_pinned p W) a.root F,
    omegaHaarGlobalUnion_pinned_rebase,omegaHaarGlobalPinned_differenceEnergy]
  exact h

theorem omegaHaarCompletion_reminimize_energy_eq_iff (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a A) = omegaHaarCompletion_energy p A ↔
      omegaHaarCompletion_reminimize p a A = A := by
  constructor
  · intro he
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    apply Eq.symm
    apply (omegaPinnedReal_differenceZeroEnergy_iff_eq _ _).mp
    intro F hF
    have h := omegaHaarCompletion_reminimize_probe_lower p a A F hF
    rw [he] at h
    have hh := TreeR.add_le_add_left (-omegaHaarCompletion_energy p A) h
    rw [← add_assoc,neg_add_cancel,zero_add] at hh
    exact hh
  · intro h
    rw [h]

end Rootless
end LocalStar
