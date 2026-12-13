import Rootless_F0_A0.PrimitiveOmegaCore
import TreeFoundation.OmegaTree
import TreeAnalysis.RationalOrder

open CSR CRing TField ListOps

namespace LocalStar
namespace Rootless

def omegaOutFlux (axis : TreeN) (v : OmegaNode axis)
    (U : OmegaNode axis → QStar) (c : TreeN) : QStar :=
  U v + -(U (omegaStep axis v c))

def omegaFiniteOutFlux (axis : TreeN) (v : OmegaNode axis)
    (U : OmegaNode axis → QStar) : Prop :=
  ∃ L : List TreeN, ∀ c, ¬ InL c L → omegaOutFlux axis v U c = 𝟘

theorem omega_child_outside_finite (axis : TreeN) (v : OmegaNode axis)
    (L : List (OmegaNode axis)) :
    ∃ c : TreeN, ¬ InL (omegaStep axis v c) L := by
  obtain ⟨c, hc⟩ := OmegaTree.infinitely_many_children (mapL (omegaIncoming axis) L)
  refine ⟨c, ?_⟩
  intro hm
  have hmem : InL (omegaIncoming axis (omegaStep axis v c))
      (mapL (omegaIncoming axis) L) :=
    inL_mapL (omegaIncoming axis) hm
  rw [omegaIncoming_step] at hmem
  exact hc hmem

theorem omega_const_finite_flux (axis : TreeN) (v : OmegaNode axis)
    (a : QStar) : omegaFiniteOutFlux axis v (fun _ => a) := by
  refine ⟨[], ?_⟩
  intro c _
  change a + -a = (𝟘 : QStar)
  exact add_neg_cancel a

theorem omega_unit_outFlux (axis : TreeN) (v : OmegaNode axis)
    (U : OmegaNode axis → QStar)
    (hv : U v = 𝟙)
    (hc : ∀ c, U (omegaStep axis v c) = 𝟘)
    (c : TreeN) : omegaOutFlux axis v U c = 𝟙 := by
  unfold omegaOutFlux
  rw [hv, hc c, neg_zero, add_zero]

theorem omega_unit_outFlux_not_finite (axis : TreeN) (v : OmegaNode axis)
    (U : OmegaNode axis → QStar)
    (hv : U v = 𝟙)
    (hc : ∀ c, U (omegaStep axis v c) = 𝟘) :
    ¬ omegaFiniteOutFlux axis v U := by
  intro hf
  obtain ⟨L, hL⟩ := hf
  obtain ⟨c, hcL⟩ := OmegaTree.infinitely_many_children L
  have heq : (𝟙 : QStar) = 𝟘 :=
    (omega_unit_outFlux axis v U hv hc c).symm.trans (hL c hcL)
  exact TField.zero_ne_one heq.symm

theorem omegaHeight_step_ne (axis : TreeN) (v : OmegaNode axis)
    (c : TreeN) :
    omegaHeight axis (omegaStep axis v c) ≠ omegaHeight axis v := by
  intro h
  have h0 : omegaHeight axis v + (𝟙 : TreeZ) =
      omegaHeight axis v + (𝟘 : TreeZ) := by
    rw [CSR.add_zero]
    exact (omegaHeight_step axis v c).symm.trans h
  have he : (𝟙 : TreeZ) = 𝟘 := CRing.add_left_cancel h0
  exact TreeZ.zero_ne_one he.symm

def omegaLayerVoltage (axis : TreeN) (v : OmegaNode axis) :
    OmegaNode axis → QStar :=
  fun x => if omegaHeight axis x = omegaHeight axis v then 𝟙 else 𝟘

theorem omegaLayerVoltage_self (axis : TreeN) (v : OmegaNode axis) :
    omegaLayerVoltage axis v v = 𝟙 := by
  unfold omegaLayerVoltage
  rw [ite_eq_left rfl]

theorem omegaLayerVoltage_children (axis : TreeN) (v : OmegaNode axis)
    (c : TreeN) :
    omegaLayerVoltage axis v (omegaStep axis v c) = 𝟘 := by
  unfold omegaLayerVoltage
  rw [ite_eq_right (omegaHeight_step_ne axis v c)]

theorem omegaLayerVoltage_not_finite (axis : TreeN) (v : OmegaNode axis) :
    ¬ omegaFiniteOutFlux axis v (omegaLayerVoltage axis v) :=
  omega_unit_outFlux_not_finite axis v (omegaLayerVoltage axis v)
    (omegaLayerVoltage_self axis v) (omegaLayerVoltage_children axis v)

end Rootless
end LocalStar

