import Rootless_Global.G0yFiniteCutSuperposition
import Foundation.OrderEstimates
import Rootless_Global.G0uPrimitiveResponse
import Rootless_Global.G14RationalMidpoint

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSibling_not_inCone (axis : TreeN) (v : OmegaNode axis)
    (c d : TreeN) (hcd : c ≠ d) :
    ¬ OmegaInCone axis (omegaStep axis v d) (omegaStep axis v c) := by
  intro h
  have havoid : OmegaAvoidReach axis v d v (omegaStep axis v c) :=
    OmegaAvoidReach.forward v c (Or.inr hcd)
  have hparent := (omega_inCone_avoid_iff axis v d havoid).mpr h
  exact omega_not_inCone_child_parent axis v d hparent

theorem omegaSibling_energy_lower_bound (axis : TreeN)
    (v : OmegaNode axis) (c d : TreeN) (hcd : c ≠ d)
    (U : OmegaNode axis → QStar) (M : QStar)
    (hM : omegaEnergyBound axis U M) :
    (U (omegaStep axis v c) + -U (omegaStep axis v d)) *
      (U (omegaStep axis v c) + -U (omegaStep axis v d)) ≤
        (𝟙 + 𝟙) * M := by
  let e : OmegaOrientedEdge axis := (v, c)
  let f : OmegaOrientedEdge axis := (v, d)
  have hef : e ≠ f := by
    intro h
    exact hcd (congrArg Prod.snd h)
  have hnodup : NodupL [e, f] := by
    constructor
    · intro h
      cases h with
      | inl h => exact hef h
      | inr h => exact h.elim
    · exact ⟨(fun h => h.elim), trivial⟩
  have hsum := hM [e, f] hnodup
  change omegaEdgeCost axis U e + (omegaEdgeCost axis U f + 𝟘) ≤ M at hsum
  rw [CSR.add_zero] at hsum
  let x : QStar := omegaEdgeDrop axis U e
  let y : QStar := omegaEdgeDrop axis U f
  have hxy : y + -x = U (omegaStep axis v c) + -U (omegaStep axis v d) := by
    change (U v + -U (omegaStep axis v d)) +
      -(U v + -U (omegaStep axis v c)) = _
    rw [CRing.neg_sub', CSR.add_comm (U v + -U (omegaStep axis v d)), CRing.sub_add_sub]
  have hu := LocalStar.Energy.edge_upper x y
  rw [hxy, CSR.add_comm ((𝟙 + 𝟙) * (y * y)) ((𝟙 + 𝟙) * (x * x)),
    ← CSR.left_distrib] at hu
  have hcost : x * x + y * y ≤ M := hsum
  have htwo : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := by
    have h := add_le_add (TOField.zero_le_one (K := QStar))
      (TOField.zero_le_one (K := QStar))
    rw [CSR.zero_add] at h
    exact h
  exact TOField.le_trans hu (mul_le_mul_of_nonneg_left htwo hcost)

def omegaSiblingCutPotential (v : OmegaNode TreeN.zero) (c d : TreeN)
    (a m b : QStar) (u : OmegaNode TreeN.zero) : QStar :=
  omegaFiniteCutSum m [((v, c), a + -m), ((v, d), b + -m)] u

theorem omegaSiblingCutPotential_parent (v : OmegaNode TreeN.zero)
    (c d : TreeN) (a m b : QStar) :
    omegaSiblingCutPotential v c d a m b v = m := by
  have hc := omega_not_inCone_child_parent TreeN.zero v c
  have hd := omega_not_inCone_child_parent TreeN.zero v d
  change m + (omegaPrimitiveCutPotential v c 𝟘 (a + -m) v +
    (omegaPrimitiveCutPotential v d 𝟘 (b + -m) v + 𝟘)) = m
  rw [omegaPrimitiveCutPotential_outside v c 𝟘 (a + -m) v hc,
    omegaPrimitiveCutPotential_outside v d 𝟘 (b + -m) v hd,
    CSR.zero_add, CSR.zero_add, CSR.add_zero]

theorem omegaSiblingCutPotential_left (v : OmegaNode TreeN.zero)
    (c d : TreeN) (hcd : c ≠ d) (a m b : QStar) :
    omegaSiblingCutPotential v c d a m b (omegaStep TreeN.zero v c) = a := by
  have hc : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
      (omegaStep TreeN.zero v c) := ⟨[], rfl⟩
  have hd := omegaSibling_not_inCone TreeN.zero v c d hcd
  change m + (omegaPrimitiveCutPotential v c 𝟘 (a + -m)
    (omegaStep TreeN.zero v c) +
    (omegaPrimitiveCutPotential v d 𝟘 (b + -m) (omegaStep TreeN.zero v c) + 𝟘)) = a
  rw [omegaPrimitiveCutPotential_inside v c 𝟘 (a + -m) _ hc,
    omegaPrimitiveCutPotential_outside v d 𝟘 (b + -m) _ hd,
    CSR.zero_add, CSR.add_zero, CSR.add_comm m (a + -m), LocalStar.sub_add_cancel']

theorem omegaSiblingCutPotential_right (v : OmegaNode TreeN.zero)
    (c d : TreeN) (hcd : c ≠ d) (a m b : QStar) :
    omegaSiblingCutPotential v c d a m b (omegaStep TreeN.zero v d) = b := by
  have hc := omegaSibling_not_inCone TreeN.zero v d c (fun h => hcd h.symm)
  have hd : OmegaInCone TreeN.zero (omegaStep TreeN.zero v d)
      (omegaStep TreeN.zero v d) := ⟨[], rfl⟩
  change m + (omegaPrimitiveCutPotential v c 𝟘 (a + -m)
    (omegaStep TreeN.zero v d) +
    (omegaPrimitiveCutPotential v d 𝟘 (b + -m) (omegaStep TreeN.zero v d) + 𝟘)) = b
  rw [omegaPrimitiveCutPotential_outside v c 𝟘 (a + -m) _ hc,
    omegaPrimitiveCutPotential_inside v d 𝟘 (b + -m) _ hd,
    CSR.add_zero, CSR.zero_add, CSR.add_comm m (b + -m), LocalStar.sub_add_cancel']

theorem omegaSiblingCutPotential_boundedEnergy (v : OmegaNode TreeN.zero)
    (c d : TreeN) (a m b : QStar) :
    omegaBoundedEnergy TreeN.zero (omegaSiblingCutPotential v c d a m b) := by
  exact omegaFiniteCutSum_boundedEnergy m
    [((v, c), a + -m), ((v, d), b + -m)]

theorem omegaSiblingCutPotential_energyBound
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d)
    (a m b : QStar) :
    omegaEnergyBound TreeN.zero (omegaSiblingCutPotential v c d a m b)
      ((m + -a) * (m + -a) + (m + -b) * (m + -b)) := by
  let U : OmegaNode TreeN.zero → QStar := omegaSiblingCutPotential v c d a m b
  let e : OmegaOrientedEdge TreeN.zero := (v, c)
  let f : OmegaOrientedEdge TreeN.zero := (v, d)
  have hef : e ≠ f := by
    intro h
    exact hcd (congrArg Prod.snd h)
  have hF : NodupL [e, f] := by
    constructor
    · intro h
      cases h with
      | inl h => exact hef h
      | inr h => exact h.elim
    · exact ⟨(fun h => h.elim), trivial⟩
  have hzero : ∀ q, ¬ InL q [e, f] → omegaEdgeCost TreeN.zero U q = 𝟘 := by
    intro q hq
    have hz : omegaEdgeDrop TreeN.zero U q = 𝟘 := by
      change omegaEdgeDrop TreeN.zero
        (omegaFiniteCutSum m [((v, c), a + -m), ((v, d), b + -m)]) q = 𝟘
      apply omegaFiniteCutSum_noExterior m
        [((v, c), a + -m), ((v, d), b + -m)] q
      exact hq
    unfold omegaEdgeCost
    rw [hz, zero_mul]
  have he : omegaEdgeCost TreeN.zero U e = (m + -a) * (m + -a) := by
    change (U v + -U (omegaStep TreeN.zero v c)) *
      (U v + -U (omegaStep TreeN.zero v c)) = _
    have hp : U v = m := omegaSiblingCutPotential_parent v c d a m b
    have hc : U (omegaStep TreeN.zero v c) = a :=
      omegaSiblingCutPotential_left v c d hcd a m b
    rw [hp, hc]
  have hf : omegaEdgeCost TreeN.zero U f = (m + -b) * (m + -b) := by
    change (U v + -U (omegaStep TreeN.zero v d)) *
      (U v + -U (omegaStep TreeN.zero v d)) = _
    have hp : U v = m := omegaSiblingCutPotential_parent v c d a m b
    have hd : U (omegaStep TreeN.zero v d) = b :=
      omegaSiblingCutPotential_right v c d hcd a m b
    rw [hp, hd]
  intro G hG
  have h := omegaSupportedSum_le [e, f] G hF hG (omegaEdgeCost TreeN.zero U)
    (fun q => mul_self_nonneg _) hzero
  change omegaEnergyOn TreeN.zero U G ≤
    omegaEdgeCost TreeN.zero U e + (omegaEdgeCost TreeN.zero U f + 𝟘) at h
  rw [CSR.add_zero, he, hf] at h
  exact h

theorem omegaFiniteFreeResponse_siblings
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d)
    (g : OmegaNode TreeN.zero → QStar) :
    let a := g (omegaStep TreeN.zero v c)
    let b := g (omegaStep TreeN.zero v d)
    OmegaFiniteFreeResponse [omegaStep TreeN.zero v c, omegaStep TreeN.zero v d] g
      (omegaSiblingCutPotential v c d a (omegaRationalMidpoint a b) b)
      (inv (𝟙 + 𝟙) * ((a + -b) * (a + -b))) := by
  let a := g (omegaStep TreeN.zero v c)
  let b := g (omegaStep TreeN.zero v d)
  let m := omegaRationalMidpoint a b
  let U := omegaSiblingCutPotential v c d a m b
  let E : QStar := inv (𝟙 + 𝟙) * ((a + -b) * (a + -b))
  change OmegaFiniteFreeResponse [omegaStep TreeN.zero v c, omegaStep TreeN.zero v d] g U E
  constructor
  · intro w hw
    change w = omegaStep TreeN.zero v c ∨ w = omegaStep TreeN.zero v d ∨ False at hw
    cases hw with
    | inl h =>
      subst w
      exact omegaSiblingCutPotential_left v c d hcd a m b
    | inr h =>
      cases h with
      | inl h =>
        subst w
        exact omegaSiblingCutPotential_right v c d hcd a m b
      | inr h => exact h.elim
  · constructor
    · have h := omegaSiblingCutPotential_energyBound v c d hcd a m b
      have hflip : (m + -a) * (m + -a) = (a + -m) * (a + -m) := by
        have hh : m + -a = -(a + -m) := (CRing.neg_sub' m a).symm
        rw [hh, neg_mul_neg]
      have hmid : (a + -m) * (a + -m) + (m + -b) * (m + -b) = E := by
        exact omegaRationalMidpoint_energy a b
      rw [hflip, hmid] at h
      exact h
    · intro V M hV hM
      have ha : V (omegaStep TreeN.zero v c) = a :=
        hV (omegaStep TreeN.zero v c) (Or.inl rfl)
      have hb : V (omegaStep TreeN.zero v d) = b :=
        hV (omegaStep TreeN.zero v d) (Or.inr (Or.inl rfl))
      have h := omegaSibling_energy_lower_bound TreeN.zero v c d hcd V M hM
      rw [ha, hb] at h
      exact omegaRationalMidpoint_lowerBound a b M h

theorem omegaFiniteFreeResponse_siblings_exists
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar, ∃ E : QStar,
      OmegaFiniteFreeResponse [omegaStep TreeN.zero v c, omegaStep TreeN.zero v d] g U E := by
  let a := g (omegaStep TreeN.zero v c)
  let b := g (omegaStep TreeN.zero v d)
  exact ⟨omegaSiblingCutPotential v c d a (omegaRationalMidpoint a b) b,
    inv (𝟙 + 𝟙) * ((a + -b) * (a + -b)),
    omegaFiniteFreeResponse_siblings v c d hcd g⟩

end Rootless
end LocalStar
