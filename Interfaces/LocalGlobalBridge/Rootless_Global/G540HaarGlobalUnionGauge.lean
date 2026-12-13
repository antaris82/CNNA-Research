import Rootless_Global.G539HaarGlobalDirectedUnion
import Rootless_Global.G0j46RealZeroEnergyRigidity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarGlobalUnion_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarGlobalDirectedUnion) : OmegaPinnedRealEnergyCarrier p where
  potential := fun v => omegaHaarGlobalUnion_potential a v + -omegaHaarGlobalUnion_potential a p
  gauge := add_neg_cancel _
  finiteEnergy := omegaRealBoundedEnergy_shift (omegaHaarGlobalUnion_potential a) (-omegaHaarGlobalUnion_potential a p)
    ⟨omegaHaarGlobalUnion_energy a,fun F hF => (omegaHaarGlobalUnion_energy_exact a).1 _ ⟨F,hF,rfl⟩⟩

theorem omegaHaarGlobalUnion_pinned_edge (p : OmegaNode TreeN.zero) (a : OmegaHaarGlobalDirectedUnion)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarGlobalUnion_pinned p a).potential e = omegaRealEdgeDrop (omegaHaarGlobalUnion_potential a) e :=
  omegaRealEdgeDrop_shift _ _ e

theorem omegaHaarGlobalUnion_pinned_rebase (p t : OmegaNode TreeN.zero) (a : OmegaHaarGlobalDirectedUnion) :
    omegaPinnedRealRebase (omegaHaarGlobalUnion_pinned p a) t = omegaHaarGlobalUnion_pinned t a := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  rw [omegaPinnedRealRebase_edgeDrop,omegaHaarGlobalUnion_pinned_edge,omegaHaarGlobalUnion_pinned_edge]

def omegaHaarGlobalGaugeSetoid : Setoid OmegaHaarGlobalDirectedUnion where
  r a b := ∀ e, omegaRealEdgeDrop (omegaHaarGlobalUnion_potential a) e = omegaRealEdgeDrop (omegaHaarGlobalUnion_potential b) e
  iseqv := ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h g e => (h e).trans (g e)⟩

def OmegaHaarGlobalGaugeUnion : Type := Quotient omegaHaarGlobalGaugeSetoid

def omegaHaarGlobalGauge_class (a : OmegaHaarGlobalDirectedUnion) : OmegaHaarGlobalGaugeUnion := Quotient.mk omegaHaarGlobalGaugeSetoid a

theorem omegaHaarGlobalGauge_class_eq_iff (a b : OmegaHaarGlobalDirectedUnion) (p : OmegaNode TreeN.zero) :
    omegaHaarGlobalGauge_class a = omegaHaarGlobalGauge_class b ↔
      ∀ v, omegaHaarGlobalUnion_potential a v = omegaHaarGlobalUnion_potential b v +
        (omegaHaarGlobalUnion_potential a p + -omegaHaarGlobalUnion_potential b p) := by
  constructor
  · intro h
    have he : ∀ e, omegaRealEdgeDrop (omegaHaarGlobalUnion_potential a) e = omegaRealEdgeDrop (omegaHaarGlobalUnion_potential b) e := Quotient.exact h
    exact (omegaRealEdgeDrop_eq_iff_constant _ _ p).mp he
  · intro h
    apply Quotient.sound
    exact (omegaRealEdgeDrop_eq_iff_constant _ _ p).mpr h

def omegaHaarGlobalGauge_pinned (p : OmegaNode TreeN.zero) : OmegaHaarGlobalGaugeUnion → OmegaPinnedRealEnergyCarrier p :=
  Quotient.lift (omegaHaarGlobalUnion_pinned p) (by
    intro a b h
    apply omegaPinnedReal_eq_of_edgeDrops
    intro e
    rw [omegaHaarGlobalUnion_pinned_edge,omegaHaarGlobalUnion_pinned_edge]
    exact h e)

theorem omegaHaarGlobalGauge_pinned_injective (p : OmegaNode TreeN.zero) : Function.Injective (omegaHaarGlobalGauge_pinned p) := by
  intro a b h
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      intro e
      have he := congrArg (fun A : OmegaPinnedRealEnergyCarrier p => omegaRealEdgeDrop A.potential e) h
      change omegaRealEdgeDrop (omegaHaarGlobalUnion_pinned p x).potential e = omegaRealEdgeDrop (omegaHaarGlobalUnion_pinned p y).potential e at he
      rw [omegaHaarGlobalUnion_pinned_edge,omegaHaarGlobalUnion_pinned_edge] at he
      exact he

theorem omegaHaarGlobalGauge_pinned_rebase (p t : OmegaNode TreeN.zero) (a : OmegaHaarGlobalGaugeUnion) :
    omegaPinnedRealRebase (omegaHaarGlobalGauge_pinned p a) t = omegaHaarGlobalGauge_pinned t a := by
  induction a using Quotient.ind with
  | _ x => exact omegaHaarGlobalUnion_pinned_rebase p t x

theorem omegaHaarGlobalGauge_energyInvariant (p : OmegaNode TreeN.zero) (a : OmegaHaarGlobalDirectedUnion) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarGlobalUnion_pinned p a).potential) (omegaHaarGlobalUnion_energy a) := by
  have he : OmegaRealSampleEnergySet (omegaHaarGlobalUnion_pinned p a).potential = OmegaRealSampleEnergySet (omegaHaarGlobalUnion_potential a) := by
    funext t
    apply propext
    constructor
    · intro h
      obtain ⟨F,hF,hv⟩ := h
      refine ⟨F,hF,?_⟩
      rw [show omegaRealEnergyOn (omegaHaarGlobalUnion_pinned p a).potential F = omegaRealEnergyOn (omegaHaarGlobalUnion_potential a) F from omegaRealEnergyOn_shift _ _ F] at hv
      exact hv
    · intro h
      obtain ⟨F,hF,hv⟩ := h
      refine ⟨F,hF,?_⟩
      change t = omegaRealEnergyOn (fun v => omegaHaarGlobalUnion_potential a v + -omegaHaarGlobalUnion_potential a p) F
      rw [omegaRealEnergyOn_shift]
      exact hv
  rw [he]
  exact omegaHaarGlobalUnion_energy_exact a

end Rootless
end LocalStar
