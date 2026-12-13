import Rootless_Global.G526HaarDirectedStages

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarStageSetoid (root : OmegaNode TreeN.zero) : Setoid OmegaHaarStageFamily where
  r x y := omegaHaarStageFamilyPotential root x = omegaHaarStageFamilyPotential root y
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

def OmegaHaarDirectedUnion (root : OmegaNode TreeN.zero) : Type := Quotient (omegaHaarStageSetoid root)

def omegaHaarDirectedUnion_include (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    OmegaHaarDirectedUnion root := Quotient.mk (omegaHaarStageSetoid root) ⟨b,x⟩

def omegaHaarDirectedUnion_potential (root : OmegaNode TreeN.zero) : OmegaHaarDirectedUnion root →
    OmegaNode TreeN.zero → TreeR QStar :=
  Quotient.lift (omegaHaarStageFamilyPotential root) (fun _ _ h => h)

theorem omegaHaarDirectedUnion_potential_injective (root : OmegaNode TreeN.zero) :
    Function.Injective (omegaHaarDirectedUnion_potential root) := by
  intro a b h
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      change omegaHaarStageFamilyPotential root x = omegaHaarStageFamilyPotential root y
      exact h

theorem omegaHaarDirectedUnion_include_compatible (root : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (x : OmegaHaarBalancedStage b) :
    omegaHaarDirectedUnion_include root d (omegaHaarStageTransfer root b d x) = omegaHaarDirectedUnion_include root b x := by
  apply Quotient.sound
  change omegaHaarStagePotential root d (omegaHaarStageTransfer root b d x) = omegaHaarStagePotential root b x
  exact omegaHaarStageTransfer_preservesPotential root b d h x

theorem omegaHaarDirectedUnion_include_injective (root : OmegaNode TreeN.zero) (b : TreeN) :
    Function.Injective (omegaHaarDirectedUnion_include root b) := by
  intro x y he
  apply omegaHaarStagePotential_injective root b
  exact congrArg (omegaHaarDirectedUnion_potential root) he

theorem omegaHaarDirectedUnion_range (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar) :
    (∃ a : OmegaHaarDirectedUnion root, omegaHaarDirectedUnion_potential root a = U) ↔
      ∃ b, ∃ x : OmegaHaarBalancedStage b, omegaHaarStagePotential root b x = U := by
  constructor
  · intro ha
    obtain ⟨a,h⟩ := ha
    induction a using Quotient.ind with
    | _ x => exact ⟨x.1,x.2,h⟩
  · intro ha
    obtain ⟨b,x,h⟩ := ha
    exact ⟨omegaHaarDirectedUnion_include root b x,h⟩

def omegaHaarDirectedUnion_descend (root : OmegaNode TreeN.zero) {A : Type}
    (f : ∀ b, OmegaHaarBalancedStage b → A)
    (hf : ∀ b d, TreeN.PathLE b d → ∀ x, f d (omegaHaarStageTransfer root b d x) = f b x) :
    OmegaHaarDirectedUnion root → A :=
  Quotient.lift (fun x => f x.1 x.2) (by
    intro x y h
    obtain ⟨d,hx,hy,he⟩ := (omegaHaarStageFamily_commonStage_iff root x y).mp h
    exact (hf x.1 d hx x.2).symm.trans ((congrArg (f d) he).trans (hf y.1 d hy y.2)))

theorem omegaHaarDirectedUnion_descend_include (root : OmegaNode TreeN.zero) {A : Type}
    (f : ∀ b, OmegaHaarBalancedStage b → A)
    (hf : ∀ b d, TreeN.PathLE b d → ∀ x, f d (omegaHaarStageTransfer root b d x) = f b x)
    (b : TreeN) (x : OmegaHaarBalancedStage b) :
    omegaHaarDirectedUnion_descend root f hf (omegaHaarDirectedUnion_include root b x) = f b x := rfl

theorem omegaHaarDirectedUnion_descend_unique (root : OmegaNode TreeN.zero) {A : Type}
    (f : ∀ b, OmegaHaarBalancedStage b → A)
    (hf : ∀ b d, TreeN.PathLE b d → ∀ x, f d (omegaHaarStageTransfer root b d x) = f b x)
    (g : OmegaHaarDirectedUnion root → A)
    (hg : ∀ b x, g (omegaHaarDirectedUnion_include root b x) = f b x) :
    g = omegaHaarDirectedUnion_descend root f hf := by
  funext a
  induction a using Quotient.ind with
  | _ x => exact hg x.1 x.2

end Rootless
end LocalStar
