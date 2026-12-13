import Rootless_Global.G546HaarTrackedEnergyCompletion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarNamedStage_constant (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) : OmegaHaarNamedEnergyCauchy p where
  stage := fun _ => a
  modulus := fun _ => TreeN.zero
  cauchy := by
    intro k n m hn hm F hF
    change omegaRealEnergyOn (fun v => (omegaHaarNamedStage_pinned p a).potential v +
      -(omegaHaarNamedStage_pinned p a).potential v) F ≤ _
    exact TreeR.le_trans ((omegaPinnedReal_differenceZeroEnergy_iff_eq _ _).mpr rfl F hF)
      (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))

theorem omegaHaarNamedStage_constant_limit (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) :
    omegaHaarNamedEnergyLimit p (omegaHaarNamedStage_constant p a) = omegaHaarNamedStage_pinned p a := by
  apply omegaHaarNamedEnergyLimit_unique
  intro k
  refine ⟨TreeN.zero,fun n hn F hF => ?_⟩
  exact (omegaHaarNamedStage_constant p a).cauchy k n n hn hn F hF

def omegaHaarCompletion_includeNamed (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarNamedEnergy_class p (omegaHaarNamedStage_constant p a)

theorem omegaHaarCompletion_includeNamed_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_includeNamed p a) = omegaHaarNamedStage_pinned p a :=
  omegaHaarNamedStage_constant_limit p a

def omegaHaarNamedStage_ofBalancedMC (a : OmegaHaarAnchorIndex) (X : MC (omegaHaarStageForm a.b))
    (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n)) : OmegaHaarNamedStage where
  index := a
  stage := ⟨cls X,by
    apply omegaHaarFormEmbed_injective (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
    erw [omegaHaarFormBalanceProjection_embed]
    apply omegaHaarBalanceProjection_fixed
    exact omegaHaarTrackedFormDomain_boundary _ _ _ ⟨X,rfl,hX⟩⟩
  form := X
  represents := rfl

def omegaHaarNamedStage_ofMC (a : OmegaHaarAnchorIndex) (X : MC (omegaHaarStageForm a.b)) : OmegaHaarNamedStage :=
  omegaHaarNamedStage_ofBalancedMC a
    (omegaHaarFormBalanceMC (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) X)
    (fun n => omegaHaarBalancePot_balanced (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) (X.seq n))

theorem omegaHaarNamedStage_ofMC_val (a : OmegaHaarAnchorIndex) (X : MC (omegaHaarStageForm a.b)) :
    (omegaHaarNamedStage_ofMC a X).stage.val = omegaHaarFormBalanceProjection
      (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) (cls X) := rfl

def omegaHaarCompletion_includeForm (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    Comp (omegaHaarStageForm a.b) → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (fun X => omegaHaarCompletion_includeNamed p (omegaHaarNamedStage_ofMC a X)) (by
    intro X Y h
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_includeNamed_pinned,omegaHaarCompletion_includeNamed_pinned]
    have he : (omegaHaarNamedStage_ofMC a X).stage = (omegaHaarNamedStage_ofMC a Y).stage := by
      apply Subtype.ext
      rw [omegaHaarNamedStage_ofMC_val,omegaHaarNamedStage_ofMC_val]
      exact congrArg _ ((cls_eq_iff X Y).mpr h)
    unfold omegaHaarNamedStage_pinned omegaHaarNamedStage_union
    change omegaHaarGlobalUnion_pinned p (omegaHaarGlobalUnion_include a (omegaHaarNamedStage_ofMC a X).stage) =
      omegaHaarGlobalUnion_pinned p (omegaHaarGlobalUnion_include a (omegaHaarNamedStage_ofMC a Y).stage)
    rw [he])

theorem omegaHaarCompletion_includeForm_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (x : Comp (omegaHaarStageForm a.b))
    (h : omegaHaarFormBalanceProjection (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) x = x) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_includeForm p a x) =
      omegaHaarGlobalUnion_pinned p (omegaHaarGlobalUnion_include a ⟨x,h⟩) := by
  revert h
  induction x using Quotient.ind with
  | _ X =>
    intro h
    change omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_includeNamed p (omegaHaarNamedStage_ofMC a X)) = _
    rw [omegaHaarCompletion_includeNamed_pinned]
    unfold omegaHaarNamedStage_pinned omegaHaarNamedStage_union
    change omegaHaarGlobalUnion_pinned p (omegaHaarGlobalUnion_include a (omegaHaarNamedStage_ofMC a X).stage) = _
    have he : (omegaHaarNamedStage_ofMC a X).stage = (⟨cls X,h⟩ : OmegaHaarBalancedStage a.b) :=
      Subtype.ext ((omegaHaarNamedStage_ofMC_val a X).trans h)
    rw [he]
    rfl

def omegaHaarCompletion_includeUnion (p : OmegaNode TreeN.zero) : OmegaHaarGlobalDirectedUnion → OmegaHaarNamedEnergyCompletion p :=
  omegaHaarGlobalUnion_descend (fun a x => omegaHaarCompletion_includeForm p a x.val) (by
    intro a d h x
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_includeForm_pinned p d _ (omegaHaarAnchorTransfer a d x).property,
      omegaHaarCompletion_includeForm_pinned p a x.val x.property]
    exact congrArg (omegaHaarGlobalUnion_pinned p) (omegaHaarGlobalUnion_include_compatible a d h x))

theorem omegaHaarCompletion_includeUnion_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarGlobalDirectedUnion) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_includeUnion p a) = omegaHaarGlobalUnion_pinned p a := by
  induction a using Quotient.ind with
  | _ x => exact omegaHaarCompletion_includeForm_pinned p x.1 x.2.val x.2.property

def omegaHaarCompletion_includeGauge (p : OmegaNode TreeN.zero) : OmegaHaarGlobalGaugeUnion → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (omegaHaarCompletion_includeUnion p) (by
    intro a b h
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_includeUnion_pinned,omegaHaarCompletion_includeUnion_pinned]
    apply omegaPinnedReal_eq_of_edgeDrops
    intro e
    rw [omegaHaarGlobalUnion_pinned_edge,omegaHaarGlobalUnion_pinned_edge]
    exact h e)

theorem omegaHaarCompletion_includeGauge_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarGlobalGaugeUnion) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_includeGauge p a) = omegaHaarGlobalGauge_pinned p a := by
  induction a using Quotient.ind with
  | _ x => exact omegaHaarCompletion_includeUnion_pinned p x

theorem omegaHaarCompletion_includeGauge_injective (p : OmegaNode TreeN.zero) :
    Function.Injective (omegaHaarCompletion_includeGauge p) := by
  intro a b h
  apply omegaHaarGlobalGauge_pinned_injective p
  rw [← omegaHaarCompletion_includeGauge_pinned p a,← omegaHaarCompletion_includeGauge_pinned p b,h]

theorem omegaHaarCompletion_includeGauge_rebase (p t : OmegaNode TreeN.zero) (a : OmegaHaarGlobalGaugeUnion) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_includeGauge p a) = omegaHaarCompletion_includeGauge t a := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective t
  rw [omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_includeGauge_pinned,
    omegaHaarCompletion_includeGauge_pinned,omegaHaarGlobalGauge_pinned_rebase]

theorem omegaHaarCompletion_includeGauge_dense (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    ∀ k, ∃ a : OmegaHaarGlobalGaugeUnion, ∀ F, NodupL F →
      omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyCompletion_pinned p A).potential v +
        -(omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_includeGauge p a)).potential v) F ≤ TreeR.ofQ (eps k) := by
  intro k
  induction A using Quotient.ind with
  | _ X =>
    let a := omegaHaarGlobalGauge_class (omegaHaarNamedStage_union (X.stage (X.modulus k)))
    refine ⟨a,fun F hF => ?_⟩
    rw [omegaHaarCompletion_includeGauge_pinned]
    exact omegaHaarNamedEnergyLimit_error p X k (X.modulus k) (TreeN.le_refl _) F hF

end Rootless
end LocalStar
