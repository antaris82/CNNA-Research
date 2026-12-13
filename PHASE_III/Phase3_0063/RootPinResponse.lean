import Rootless_Global.G73MinimalOrthogonality
import Rootless_Global.G113IndependentBoundaryFlux

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

section
variable (axis : TreeN) (F : List (OmegaOrientedEdge axis))
variable (B : OmegaNode axis → Prop) (r : OmegaNode axis)
local notation "L" => omegaFiniteDirichletLeast axis F
local notation "E" => (fun U => omegaEnergyOn axis U F)
local notation "C" => omegaFiniteCrossEnergy axis F

def p3bmPinData (g : OmegaNode axis → QStar) (hr : DecidablePred (fun v => v = r)) (v : OmegaNode axis) : QStar :=
  @ite QStar (v = r) (hr v) 𝟘 (g v)

theorem p3bm_pin_correction (g U W : OmegaNode axis → QStar)
    (hr : ¬ B r) (hd : DecidablePred (fun v => v = r))
    (hU : L B g U)
    (hW : L (fun v => B v ∨ v = r) W W)
    (hw : ∀ v, B v → W v = 𝟘) (hwr : W r = 𝟙) :
    L (fun v => B v ∨ v = r) (p3bmPinData axis r g hd) (fun v => U v + (-U r) * W v) := by
  apply omegaFiniteDirichletLeast_of_orthogonal
  · intro v hv
    cases hv with
    | inl hb =>
      have hn : v ≠ r := fun he => hr (he ▸ hb)
      unfold p3bmPinData
      rw [ite_eq_right hn,hw v hb,mul_zero,add_zero,hU.1 v hb]
    | inr he =>
      subst v
      unfold p3bmPinData
      rw [ite_eq_left rfl,hwr,mul_one,add_neg_cancel]
  · intro V hV
    rw [omegaFiniteCrossEnergy_add_scaled_left,
      omegaFiniteDirichletLeast_orthogonal axis F B g U V hU (fun v hv => hV v (Or.inl hv)),
      omegaFiniteDirichletLeast_orthogonal axis F (fun v => B v ∨ v = r) W W V hW hV,
      mul_zero,add_zero]

theorem p3bm_pin_energy (g U W : OmegaNode axis → QStar)
    (hU : L B g U) (hw : ∀ v, B v → W v = 𝟘) :
    E (fun v => U v + (-U r) * W v) = E U + (U r * U r) * E W := by
  dsimp only; rw [omegaEnergyOn_add_scaled,omegaFiniteDirichletLeast_orthogonal axis F B g U W hU hw,
    mul_zero,add_zero,neg_mul_neg]

theorem p3bm_pin_cross (g h U V W : OmegaNode axis → QStar)
    (hU : L B g U) (hV : L B h V) (hw : ∀ v, B v → W v = 𝟘) :
    C (fun v => U v + (-U r) * W v) (fun v => V v + (-V r) * W v) =
      C U V + (U r * V r) * E W := by
  have hu := omegaFiniteDirichletLeast_orthogonal axis F B g U W hU hw
  have hv := omegaFiniteDirichletLeast_orthogonal axis F B h V W hV hw
  rw [omegaFiniteCrossEnergy_add_scaled_left,omegaFiniteCrossEnergy_add_scaled_right,
    omegaFiniteCrossEnergy_add_scaled_right,hu,omegaFiniteCrossEnergy_comm axis F W V,hv,
    mul_zero,add_zero,zero_add,← mul_assoc,neg_mul_neg] <;> rfl

theorem p3bm_pin_least_energy (g U W V : OmegaNode axis → QStar)
    (hr : ¬ B r) (hd : DecidablePred (fun v => v = r))
    (hU : L B g U) (hW : L (fun v => B v ∨ v = r) W W)
    (hw : ∀ v, B v → W v = 𝟘) (hwr : W r = 𝟙)
    (hV : L (fun v => B v ∨ v = r) (p3bmPinData axis r g hd) V) :
    E V = E U + (U r * U r) * E W := by
  have hC := p3bm_pin_correction axis F B r g U W hr hd hU hW hw hwr
  have he : E V = E (fun v => U v + (-U r) * W v) :=
    TOField.le_antisymm (hV.2 _ hC.1) (hC.2 V hV.1)
  exact he.trans (p3bm_pin_energy axis F B r g U W hU hw)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bmPinData
#print axioms LocalStar.Rootless.p3bm_pin_correction
#print axioms LocalStar.Rootless.p3bm_pin_energy
#print axioms LocalStar.Rootless.p3bm_pin_cross

#print axioms LocalStar.Rootless.p3bm_pin_least_energy
