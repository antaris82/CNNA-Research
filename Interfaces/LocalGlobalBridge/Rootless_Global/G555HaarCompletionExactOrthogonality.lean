import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G552HaarCompletionProjectionLaws

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarCompletion_residual (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (A : OmegaHaarNamedEnergyCompletion p) :
    OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p A (omegaHaarCompletion_neg p (omegaHaarCompletion_reminimize p a A))

theorem omegaHaarCompletion_residual_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (A : OmegaHaarNamedEnergyCompletion p) :
    (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_residual p a A)).potential =
      fun v => (omegaHaarNamedEnergyCompletion_pinned p A).potential v + -(omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a A)).potential v := by
  unfold omegaHaarCompletion_residual
  rw [omegaHaarCompletion_add_pinned,omegaHaarCompletion_neg_pinned] <;> rfl

theorem omegaHaarCompletion_energy_exact_of_drops (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ e, omegaRealEdgeDrop U e = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p A).potential e) :
    TreeR.IsLUB (OmegaRealSampleEnergySet U) (omegaHaarCompletion_energy p A) := by
  have he := omegaHaarCompletion_energy_exact p A
  constructor
  · intro t ht
    obtain ⟨F,hF,rfl⟩ := ht
    rw [omegaRealEnergyOn_eq_of_drops _ _ h F]
    exact he.1 _ ⟨F,hF,rfl⟩
  · intro M hM
    apply he.2
    intro t ht
    obtain ⟨F,hF,rfl⟩ := ht
    rw [← omegaRealEnergyOn_eq_of_drops _ _ h F]
    exact hM _ ⟨F,hF,rfl⟩

theorem omegaHaarCompletion_stage_residual_energy (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (x : OmegaHaarBalancedStage a.b) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_add p (omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x))
      (omegaHaarCompletion_residual p a A)) =
      omegaHaarCompletion_energy p (omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x)) +
      omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a A) := by
  let U := omegaHaarNamedEnergyCompletion_pinned p A
  let y := omegaHaarCompletion_sectorStage p a A
  let V := fun v => (omegaPinnedRealRebase U a.root).potential v + -omegaHaarStagePotential a.root a.b y v
  let W := omegaHaarStagePotential a.root a.b x
  let D := omegaHaarCompletion_residual p a A
  let B := omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x)
  have hn : OmegaSelectedRealMeanSquareNull a.root (TreeN.succ (TreeN.succ a.b)) V :=
    omegaHaarStageTrace_residual_null a.root a.b _ y (omegaHaarCompletion_sectorStage_trace p a A)
  have hd : ∀ e, omegaRealEdgeDrop V e = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p D).potential e := by
    intro e
    dsimp only [D,V]
    rw [omegaHaarCompletion_residual_pinned,omegaRealEdgeDrop_sub,omegaRealEdgeDrop_sub,
      omegaPinnedRealRebase_edgeDrop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
    all_goals rfl
  have hs : ∀ e, omegaRealEdgeDrop W e = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p B).potential e := by
    intro e
    dsimp only [B]
    rw [omegaHaarCompletion_includeUnion_pinned,omegaHaarGlobalUnion_pinned_edge]
    all_goals rfl
  have hM := omegaHaarCompletion_energy_exact_of_drops p D V hd
  have h := omegaHaarRealLift_globalNull_exact a.b a.root (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) (omegaHaarBranching_sub_one_pos a.b)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val V hn (omegaHaarCompletion_energy p D) hM
  rw [x.property] at h
  change TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => W v + V v)) (omegaHaarStageEnergy a.b x + omegaHaarCompletion_energy p D) at h
  have hsum : ∀ e, omegaRealEdgeDrop (fun v => W v + V v) e =
      omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_add p B D)).potential e := by
    intro e
    rw [omegaHaarCompletion_add_pinned]
    change omegaRealEdgeDrop (fun v => W v + V v) e = omegaRealEdgeDrop (fun v =>
      (omegaHaarNamedEnergyCompletion_pinned p B).potential v + (omegaHaarNamedEnergyCompletion_pinned p D).potential v) e
    rw [omegaRealEdgeDrop_add W V e,hs e,hd e]
    exact (omegaRealEdgeDrop_add _ _ e).symm
  have he := TreeR.lub_unique (omegaHaarCompletion_energy_exact_of_drops p (omegaHaarCompletion_add p B D) _ hsum) h
  change omegaHaarCompletion_energy p (omegaHaarCompletion_add p B D) = omegaHaarCompletion_energy p B + omegaHaarCompletion_energy p D
  rw [omegaHaarCompletion_energy_includeUnion]
  exact he

theorem omegaHaarCompletion_stage_residual_pair_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (x : OmegaHaarBalancedStage a.b) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x))
      (omegaHaarCompletion_residual p a A) = 𝟘 := by
  unfold omegaHaarCompletion_pair
  rw [omegaHaarCompletion_stage_residual_energy]
  let E := omegaHaarCompletion_energy p (omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x))
  let M := omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a A)
  change TreeR.ofQ omegaHalfQ * (((E+M) + -E) + -M) = 𝟘
  rw [add_right_comm E M (-E),add_neg_cancel,zero_add,add_neg_cancel,mul_zero]

theorem omegaHaarCompletion_reminimize_residual_pair_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a B) (omegaHaarCompletion_residual p a A) = 𝟘 :=
  omegaHaarCompletion_stage_residual_pair_zero p a A (omegaHaarCompletion_sectorStage p a B)

theorem omegaHaarCompletion_residual_decompose (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_residual p a A) = A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_add_pinned]
  apply omegaPinnedReal_ext
  intro v
  change (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a A)).potential v +
    (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_residual p a A)).potential v = _
  rw [omegaHaarCompletion_residual_pinned]
  dsimp only
  exact (add_comm _ _).trans (LocalStar.sub_add_cancel' _ _)

theorem omegaHaarCompletion_reminimize_pythagoras (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) : omegaHaarCompletion_energy p A =
      omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a A) + omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a A) := by
  have h := omegaHaarCompletion_stage_residual_energy p a A (omegaHaarCompletion_sectorStage p a A)
  change omegaHaarCompletion_energy p (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_residual p a A)) = _ at h
  rw [omegaHaarCompletion_residual_decompose] at h
  exact h

theorem omegaHaarCompletion_reminimize_selfAdjoint (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a A) B = omegaHaarCompletion_pair p A (omegaHaarCompletion_reminimize p a B) := by
  calc
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a A)
      (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a B) (omegaHaarCompletion_residual p a B)) := by rw [omegaHaarCompletion_residual_decompose]
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_reminimize p a B) := by
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_reminimize_residual_pair_zero,add_zero]
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_residual p a A)) (omegaHaarCompletion_reminimize p a B) := by
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_comm p (omegaHaarCompletion_residual p a A),
        omegaHaarCompletion_reminimize_residual_pair_zero,add_zero]
    _ = _ := by rw [omegaHaarCompletion_residual_decompose]

end Rootless
end LocalStar
