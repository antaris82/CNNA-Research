import Rootless_Global.G551HaarCompletionReminimization

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarCompletion_energy_includeUnion (p : OmegaNode TreeN.zero) (a : OmegaHaarGlobalDirectedUnion) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_includeUnion p a) = omegaHaarGlobalUnion_energy a := by
  apply TreeR.lub_unique (omegaHaarCompletion_energy_exact p (omegaHaarCompletion_includeUnion p a))
  rw [omegaHaarCompletion_includeUnion_pinned]
  exact omegaHaarGlobalGauge_energyInvariant p a

theorem omegaHaarMeanSquareNull_neg {q : TreeN} (root : OmegaNode TreeN.zero)
    (V : OmegaNode TreeN.zero → TreeR QStar) (h : OmegaSelectedRealMeanSquareNull root q V) :
    OmegaSelectedRealMeanSquareNull root q (fun v => -V v) := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ?_⟩
  change omegaRealCylinderPair q n (fun w => -V (omegaSelectedWordNode TreeN.zero root w))
    (fun w => -V (omegaSelectedWordNode TreeN.zero root w)) ≤ _
  rw [omegaRealCylinderPair_neg_self q n (fun w => V (omegaSelectedWordNode TreeN.zero root w))]
  exact hN n hn

theorem omegaHaarCompletion_reminimize_fixesStage (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (x : OmegaHaarBalancedStage a.b) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x)) =
      omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x) := by
  let A := omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x)
  let y := omegaHaarCompletion_sectorStage p a A
  let U := omegaHaarStagePotential a.root a.b x
  let W := omegaHaarStagePotential a.root a.b y
  let V := fun v => (U v + -U a.root) + -W v
  have ht := omegaHaarCompletion_sectorStage_trace p a A
  dsimp only [A] at ht
  rw [omegaHaarCompletion_includeUnion_pinned,omegaHaarGlobalUnion_pinned_rebase] at ht
  have ht' : OmegaHaarStageTrace a.root a.b (fun v => U v + -U a.root) y := ht
  have hn : OmegaSelectedRealMeanSquareNull a.root (TreeN.succ (TreeN.succ a.b)) (fun v => -V v) :=
    omegaHaarMeanSquareNull_neg a.root V (omegaHaarStageTrace_residual_null a.root a.b _ y ht')
  have he : (fun v => U v + -V v) = fun v => W v + U a.root := by
    funext v
    dsimp only [V]
    calc
      U v + -((U v + -U a.root) + -W v) = U v + ((-U v + U a.root) + W v) := by
        rw [neg_add,neg_add,neg_neg,neg_neg]
      _ = _ := by rw [← add_assoc,← add_assoc,add_neg_cancel,zero_add,add_comm (U a.root) (W v)]
  have h := omegaHaarRealLift_globalNull_lower a.b a.root (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) (omegaHaarBranching_sub_one_pos a.b)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val (fun v => -V v) hn
    (omegaHaarStageEnergy a.b y) (by
      intro F hF
      change omegaRealEnergyOn (fun v => U v + -V v) F ≤ _
      rw [he,omegaRealEnergyOn_shift W (U a.root) F]
      exact (omegaHaarStageEnergy_exact a.root a.b y).1 _ ⟨F,hF,rfl⟩) [] trivial
  rw [x.property] at h
  change omegaHaarStageEnergy a.b x + 𝟘 ≤ omegaHaarStageEnergy a.b y at h
  rw [add_zero] at h
  apply (omegaHaarCompletion_reminimize_energy_eq_iff p a A).mp
  apply TreeR.le_antisymm (omegaHaarCompletion_reminimize_energy_le p a A)
  rw [omegaHaarCompletion_reminimize_energy]
  dsimp only [A]
  rw [omegaHaarCompletion_energy_includeUnion]
  exact h

theorem omegaHaarCompletion_reminimize_idem (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p a A) = omegaHaarCompletion_reminimize p a A :=
  omegaHaarCompletion_reminimize_fixesStage p a (omegaHaarCompletion_sectorStage p a A)

def omegaHaarBalancedStage_add (a : OmegaHaarAnchorIndex) (x y : OmegaHaarBalancedStage a.b) : OmegaHaarBalancedStage a.b :=
  ⟨Comp.add x.val y.val,by erw [omegaHaarFormBalanceProjection_add,x.property,y.property]; rfl⟩

theorem omegaHaarBalancedStage_add_potential (a : OmegaHaarAnchorIndex) (x y : OmegaHaarBalancedStage a.b) :
    omegaHaarStagePotential a.root a.b (omegaHaarBalancedStage_add a x y) =
      fun v => omegaHaarStagePotential a.root a.b x v + omegaHaarStagePotential a.root a.b y v :=
  omegaHaarRealLift_add a.b a.root (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) x.val y.val

theorem omegaHaarCompletion_sectorStage_add (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_sectorStage p a (omegaHaarCompletion_add p A B) =
      omegaHaarBalancedStage_add a (omegaHaarCompletion_sectorStage p a A) (omegaHaarCompletion_sectorStage p a B) := by
  let x := omegaHaarCompletion_sectorStage p a A
  let y := omegaHaarCompletion_sectorStage p a B
  let U := (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p A) a.root).potential
  let V := (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p B) a.root).potential
  let X := omegaHaarStagePotential a.root a.b x
  let Y := omegaHaarStagePotential a.root a.b y
  have hU := omegaHaarStageTrace_residual_null a.root a.b U x (omegaHaarCompletion_sectorStage_trace p a A)
  have hV := omegaHaarStageTrace_residual_null a.root a.b V y (omegaHaarCompletion_sectorStage_trace p a B)
  have hn := omegaRealMeanSquareNull_add (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root
    (fun v => U v + -X v) (fun v => V v + -Y v) hU hV
  have he : (fun v => (U v + -X v) + (V v + -Y v)) = fun v => (U v + V v) + -(X v + Y v) := by
    funext v
    exact LocalStar.sub_add_sub_comm (U v) (X v) (V v) (Y v)
  rw [he] at hn
  have ht := omegaHaarStageTrace_self a.root a.b (omegaHaarBalancedStage_add a x y)
  unfold OmegaHaarStageTrace at ht
  rw [omegaHaarBalancedStage_add_potential] at ht
  have hsum := omegaRealCylinderTrace_of_nullDifference (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root
    (fun v => X v + Y v) (fun v => U v + V v) _ ht hn
  have hAB := omegaHaarCompletion_sectorStage_trace p a (omegaHaarCompletion_add p A B)
  rw [omegaHaarCompletion_add_pinned,omegaPinnedRealRebase_add] at hAB
  exact omegaHaarStageTrace_unique a (fun v => U v + V v) _ _ hAB hsum

theorem omegaHaarCompletion_reminimize_add (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_add p A B) =
      omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_reminimize p a B) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_add_pinned,omegaHaarCompletion_reminimize_pinned,
    omegaHaarCompletion_reminimize_pinned,omegaHaarCompletion_reminimize_pinned,omegaHaarCompletion_sectorStage_add]
  apply omegaPinnedReal_ext
  intro v
  let X := omegaHaarStagePotential a.root a.b (omegaHaarCompletion_sectorStage p a A)
  let Y := omegaHaarStagePotential a.root a.b (omegaHaarCompletion_sectorStage p a B)
  have h := omegaHaarBalancedStage_add_potential a (omegaHaarCompletion_sectorStage p a A) (omegaHaarCompletion_sectorStage p a B)
  change omegaHaarStagePotential a.root a.b (omegaHaarBalancedStage_add a (omegaHaarCompletion_sectorStage p a A)
    (omegaHaarCompletion_sectorStage p a B)) v +
    -omegaHaarStagePotential a.root a.b (omegaHaarBalancedStage_add a (omegaHaarCompletion_sectorStage p a A)
      (omegaHaarCompletion_sectorStage p a B)) p = (X v + -X p) + (Y v + -Y p)
  rw [h]
  exact (LocalStar.sub_add_sub_comm (X v) (X p) (Y v) (Y p)).symm

end Rootless
end LocalStar
