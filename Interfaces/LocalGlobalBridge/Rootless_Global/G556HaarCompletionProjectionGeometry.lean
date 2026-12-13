import Rootless_Global.G555HaarCompletionExactOrthogonality

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarCompletion_difference (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p A (omegaHaarCompletion_neg p B)

theorem omegaHaarCompletion_difference_pinned (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A B)).potential =
      fun v => (omegaHaarNamedEnergyCompletion_pinned p A).potential v + -(omegaHaarNamedEnergyCompletion_pinned p B).potential v := by
  unfold omegaHaarCompletion_difference
  rw [omegaHaarCompletion_add_pinned,omegaHaarCompletion_neg_pinned] <;> rfl

theorem omegaHaarCompletion_pair_neg_right (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A (omegaHaarCompletion_neg p B) = -omegaHaarCompletion_pair p A B := by
  have h := omegaHaarCompletion_pair_converges p A (omegaHaarCompletion_neg p B)
  rw [omegaHaarCompletion_neg_pinned] at h
  let U := (omegaHaarNamedEnergyCompletion_pinned p A).potential
  let V := (omegaHaarNamedEnergyCompletion_pinned p B).potential
  have he : (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U (fun v => -V v)) =
      fun n => -omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V :=
    funext (fun n => omegaRealPrimitiveCross_neg_right (omegaEdgeExhaustion n) U V)
  change TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U (fun v => -V v)) _ at h
  rw [he] at h
  exact TreeR.limit_unique h (TreeR.converges_neg (omegaHaarCompletion_pair_converges p A B))

theorem omegaHaarCompletion_pair_ext (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ C, omegaHaarCompletion_pair p C A = omegaHaarCompletion_pair p C B) : A = B := by
  let D := omegaHaarCompletion_difference p A B
  have hz : omegaHaarCompletion_pair p D D = 𝟘 := by
    change omegaHaarCompletion_pair p D (omegaHaarCompletion_add p A (omegaHaarCompletion_neg p B)) = 𝟘
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,h D,add_neg_cancel]
  have hed := (omegaHaarCompletion_pair_self_zero p D).mp hz
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  have hv := congrArg (fun U : OmegaPinnedRealEnergyCarrier p => U.potential v) hed
  change (omegaHaarNamedEnergyCompletion_pinned p D).potential v = 𝟘 at hv
  dsimp only [D] at hv
  rw [omegaHaarCompletion_difference_pinned] at hv
  dsimp only at hv
  have he := congrArg (fun t : TreeR QStar => t + (omegaHaarNamedEnergyCompletion_pinned p B).potential v) hv
  change ((omegaHaarNamedEnergyCompletion_pinned p A).potential v + -(omegaHaarNamedEnergyCompletion_pinned p B).potential v) +
    (omegaHaarNamedEnergyCompletion_pinned p B).potential v = 𝟘 + (omegaHaarNamedEnergyCompletion_pinned p B).potential v at he
  rw [LocalStar.sub_add_cancel',zero_add] at he
  exact he

theorem omegaHaarCompletion_reminimize_scale (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_scale p r A) =
      omegaHaarCompletion_scale p r (omegaHaarCompletion_reminimize p a A) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  calc
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a C) (omegaHaarCompletion_scale p r A) :=
      (omegaHaarCompletion_reminimize_selfAdjoint p a C _).symm
    _ = r * omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a C) A := omegaHaarCompletion_pair_scale_right p _ _ r
    _ = r * omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a A) :=
      congrArg (fun t => r*t) (omegaHaarCompletion_reminimize_selfAdjoint p a C A)
    _ = _ := (omegaHaarCompletion_pair_scale_right p C _ r).symm

theorem omegaHaarCompletion_reminimize_neg (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_neg p A) = omegaHaarCompletion_neg p (omegaHaarCompletion_reminimize p a A) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  calc
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a C) (omegaHaarCompletion_neg p A) :=
      (omegaHaarCompletion_reminimize_selfAdjoint p a C _).symm
    _ = -omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a C) A := omegaHaarCompletion_pair_neg_right p _ _
    _ = -omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a A) :=
      congrArg (fun t : TreeR QStar => -t) (omegaHaarCompletion_reminimize_selfAdjoint p a C A)
    _ = _ := (omegaHaarCompletion_pair_neg_right p C _).symm

theorem omegaHaarCompletion_reminimize_difference (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_difference p A B) =
      omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_reminimize p a B) := by
  unfold omegaHaarCompletion_difference
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_neg]

theorem omegaHaarCompletion_reminimize_nonexpansive (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_reminimize p a B)) ≤
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p A B) := by
  rw [← omegaHaarCompletion_reminimize_difference]
  exact omegaHaarCompletion_reminimize_energy_le p a _

theorem omegaHaarCompletion_reminimize_nested_up (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a A) = omegaHaarCompletion_reminimize p a A := by
  let x := omegaHaarCompletion_sectorStage p a A
  have he := congrArg (omegaHaarCompletion_includeUnion p) (omegaHaarGlobalUnion_include_compatible a d h x)
  change omegaHaarCompletion_reminimize p d (omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x)) =
    omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x)
  rw [← he]
  exact omegaHaarCompletion_reminimize_fixesStage p d (omegaHaarAnchorTransfer a d x)

theorem omegaHaarCompletion_reminimize_nested_down (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A) = omegaHaarCompletion_reminimize p a A := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p a C,← omegaHaarCompletion_reminimize_selfAdjoint p d,
    omegaHaarCompletion_reminimize_nested_up p a d h,omegaHaarCompletion_reminimize_selfAdjoint]

theorem omegaHaarCompletion_reminimize_omittedEdge_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a A)).potential e = 𝟘 := by
  rw [omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
  exact omegaHaarStage_omittedEdge_zero a.root a.b (omegaHaarCompletion_sectorStage p a A) e he

theorem omegaHaarCompletion_reminimize_notCommute_of_edge (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero)
    (hf : omegaHaarCompletion_reminimize p a A = A)
    (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n))
    (hn : omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p d A)).potential e ≠ 𝟘) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A) ≠
      omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a A) := by
  intro h
  rw [hf] at h
  apply hn
  rw [← h]
  exact omegaHaarCompletion_reminimize_omittedEdge_zero p a _ e he

end Rootless
end LocalStar
