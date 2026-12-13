import Rootless_Global.G538HaarAnchorTransfer

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarGlobalStageFamily : Type := Sigma (fun a : OmegaHaarAnchorIndex => OmegaHaarBalancedStage a.b)

def omegaHaarGlobalStagePotential (x : OmegaHaarGlobalStageFamily) : OmegaNode TreeN.zero → TreeR QStar :=
  omegaHaarStagePotential x.1.root x.1.b x.2

theorem omegaHaarGlobalStage_common_iff (x y : OmegaHaarGlobalStageFamily) :
    omegaHaarGlobalStagePotential x = omegaHaarGlobalStagePotential y ↔
      ∃ s, OmegaHaarAnchorLE x.1 s ∧ OmegaHaarAnchorLE y.1 s ∧
        omegaHaarAnchorTransfer x.1 s x.2 = omegaHaarAnchorTransfer y.1 s y.2 := by
  constructor
  · intro h
    obtain ⟨s,hx,hy⟩ := omegaHaarAnchorLE_common x.1 y.1
    refine ⟨s,hx,hy,?_⟩
    apply omegaHaarStagePotential_injective s.root s.b
    exact (omegaHaarAnchorTransfer_preservesPotential x.1 s hx x.2).trans
      (h.trans (omegaHaarAnchorTransfer_preservesPotential y.1 s hy y.2).symm)
  · intro h
    obtain ⟨s,hx,hy,he⟩ := h
    exact (omegaHaarAnchorTransfer_preservesPotential x.1 s hx x.2).symm.trans
      ((congrArg (omegaHaarStagePotential s.root s.b) he).trans (omegaHaarAnchorTransfer_preservesPotential y.1 s hy y.2))

def omegaHaarGlobalStageSetoid : Setoid OmegaHaarGlobalStageFamily where
  r x y := omegaHaarGlobalStagePotential x = omegaHaarGlobalStagePotential y
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

def OmegaHaarGlobalDirectedUnion : Type := Quotient omegaHaarGlobalStageSetoid

def omegaHaarGlobalUnion_include (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b) : OmegaHaarGlobalDirectedUnion :=
  Quotient.mk omegaHaarGlobalStageSetoid ⟨a,x⟩

def omegaHaarGlobalUnion_potential : OmegaHaarGlobalDirectedUnion → OmegaNode TreeN.zero → TreeR QStar :=
  Quotient.lift omegaHaarGlobalStagePotential (fun _ _ h => h)

theorem omegaHaarGlobalUnion_potential_injective : Function.Injective omegaHaarGlobalUnion_potential := by
  intro a b h
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      change omegaHaarGlobalStagePotential x = omegaHaarGlobalStagePotential y
      exact h

theorem omegaHaarGlobalUnion_include_compatible (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (x : OmegaHaarBalancedStage a.b) : omegaHaarGlobalUnion_include d (omegaHaarAnchorTransfer a d x) = omegaHaarGlobalUnion_include a x := by
  apply Quotient.sound
  change omegaHaarStagePotential d.root d.b (omegaHaarAnchorTransfer a d x) = omegaHaarStagePotential a.root a.b x
  exact omegaHaarAnchorTransfer_preservesPotential a d h x

theorem omegaHaarGlobalUnion_include_injective (a : OmegaHaarAnchorIndex) : Function.Injective (omegaHaarGlobalUnion_include a) := by
  intro x y h
  apply omegaHaarStagePotential_injective a.root a.b
  exact congrArg omegaHaarGlobalUnion_potential h

def omegaHaarGlobalUnion_descend {A : Type} (f : ∀ a : OmegaHaarAnchorIndex, OmegaHaarBalancedStage a.b → A)
    (hf : ∀ a d, OmegaHaarAnchorLE a d → ∀ x, f d (omegaHaarAnchorTransfer a d x) = f a x) : OmegaHaarGlobalDirectedUnion → A :=
  Quotient.lift (fun x => f x.1 x.2) (by
    intro x y h
    obtain ⟨s,hx,hy,he⟩ := (omegaHaarGlobalStage_common_iff x y).mp h
    exact (hf x.1 s hx x.2).symm.trans ((congrArg (f s) he).trans (hf y.1 s hy y.2)))

theorem omegaHaarGlobalUnion_descend_include {A : Type} (f : ∀ a : OmegaHaarAnchorIndex, OmegaHaarBalancedStage a.b → A)
    (hf : ∀ a d, OmegaHaarAnchorLE a d → ∀ x, f d (omegaHaarAnchorTransfer a d x) = f a x)
    (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b) :
    omegaHaarGlobalUnion_descend f hf (omegaHaarGlobalUnion_include a x) = f a x := rfl

theorem omegaHaarGlobalUnion_descend_unique {A : Type} (f : ∀ a : OmegaHaarAnchorIndex, OmegaHaarBalancedStage a.b → A)
    (hf : ∀ a d, OmegaHaarAnchorLE a d → ∀ x, f d (omegaHaarAnchorTransfer a d x) = f a x)
    (g : OmegaHaarGlobalDirectedUnion → A) (hg : ∀ a x, g (omegaHaarGlobalUnion_include a x) = f a x) :
    g = omegaHaarGlobalUnion_descend f hf := by
  funext x
  induction x using Quotient.ind with
  | _ y => exact hg y.1 y.2

def omegaHaarGlobalUnion_energy : OmegaHaarGlobalDirectedUnion → TreeR QStar :=
  omegaHaarGlobalUnion_descend (fun a => omegaHaarStageEnergy a.b) omegaHaarAnchorTransfer_energy

theorem omegaHaarGlobalUnion_energy_exact (a : OmegaHaarGlobalDirectedUnion) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarGlobalUnion_potential a)) (omegaHaarGlobalUnion_energy a) := by
  induction a using Quotient.ind with
  | _ x => exact omegaHaarStageEnergy_exact x.1.root x.1.b x.2

def omegaHaarFixedUnion_toGlobal (root : OmegaNode TreeN.zero) : OmegaHaarDirectedUnion root → OmegaHaarGlobalDirectedUnion :=
  omegaHaarDirectedUnion_descend root (fun b x => omegaHaarGlobalUnion_include ⟨root,b⟩ x) (by
    intro b d h x
    apply omegaHaarGlobalUnion_potential_injective
    exact omegaHaarStageTransfer_preservesPotential root b d h x)

theorem omegaHaarFixedUnion_toGlobal_potential (root : OmegaNode TreeN.zero) (a : OmegaHaarDirectedUnion root) :
    omegaHaarGlobalUnion_potential (omegaHaarFixedUnion_toGlobal root a) = omegaHaarDirectedUnion_potential root a := by
  induction a using Quotient.ind with
  | _ x => rfl

theorem omegaHaarFixedUnion_toGlobal_injective (root : OmegaNode TreeN.zero) : Function.Injective (omegaHaarFixedUnion_toGlobal root) := by
  intro x y h
  apply omegaHaarDirectedUnion_potential_injective root
  rw [← omegaHaarFixedUnion_toGlobal_potential root x,← omegaHaarFixedUnion_toGlobal_potential root y,h]

def OmegaHaarGlobalUnionEnergyApprox (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ a : OmegaHaarGlobalDirectedUnion, ∀ F, NodupL F →
    omegaRealEnergyOn (fun v => U v + -omegaHaarGlobalUnion_potential a v) F ≤ TreeR.ofQ (eps k)

theorem omegaHaarGlobalUnionApprox_iff_moving (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaHaarGlobalUnionEnergyApprox U ↔ OmegaHaarMovingEnergyApprox U := by
  constructor
  · intro h k
    obtain ⟨a,ha⟩ := h k
    induction a using Quotient.ind with
    | _ x => exact ⟨x.1.root,omegaHaarDirectedUnion_include x.1.root x.1.b x.2,ha⟩
  · intro h k
    obtain ⟨root,a,ha⟩ := h k
    refine ⟨omegaHaarFixedUnion_toGlobal root a,?_⟩
    rw [omegaHaarFixedUnion_toGlobal_potential]
    exact ha

theorem omegaHaarGlobalUnionApprox_iff_tailTight (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaHaarGlobalUnionEnergyApprox U ↔ OmegaRealTailTight U :=
  (omegaHaarGlobalUnionApprox_iff_moving U).trans (omegaHaarMovingEnergyApprox_iff_tailTight U)

end Rootless
end LocalStar
