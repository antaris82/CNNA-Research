import Rootless_Global.G16SiblingFiniteCuts
import Rootless_Global.G230CofiniteSiblingPinning
import Rootless_Global.G26PrimitiveGradientUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSiblingFinitePotential_other_child
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (a : TreeN → QStar) (m : QStar) (c : TreeN) (hc : ¬ InL c cs) :
    omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) = m := by
  have he : ¬ InL (v,c) (omegaSiblingEdges v cs) := by
    intro h
    obtain ⟨d, hd, hEq⟩ := inL_mapL_inv h
    have hcd : c = d := congrArg Prod.snd hEq
    apply hc
    rw [hcd]
    exact hd
  have hdrop := omegaSiblingFinitePotential_noExterior v cs a m (v,c) he
  change omegaSiblingFinitePotential v cs a m v +
    -omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) = 𝟘 at hdrop
  rw [omegaSiblingFinitePotential_parent] at hdrop
  exact ((LocalStar.sub_eq_zero_iff _ _).mp hdrop).symm

theorem omegaSiblingFinitePotential_all_children
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar) (c : TreeN) :
    omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) =
      if memB c cs then a c else m := by
  cases hm : memB c cs with
  | true =>
    change omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) = a c
    exact omegaSiblingFinitePotential_leaf v cs hcs a m c ((memB_iff c cs).mp hm)
  | false =>
    change omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) = m
    exact omegaSiblingFinitePotential_other_child v cs a m c ((memB_false_iff c cs).mp hm)

theorem omegaCofiniteSibling_pinned_energy_lower
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar)
    (V : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hv : V v = m)
    (hchild : ∀ c, InL c cs → V (omegaStep TreeN.zero v c) = a c)
    (hM : omegaEnergyBound TreeN.zero V M) :
    sumL cs (fun c => (m + -a c) * (m + -a c)) ≤ M := by
  have h := omegaSiblingEnergy_lower_bound v cs hcs a V M hM hchild
  rw [hv] at h
  exact h

theorem omegaCofiniteSibling_pinned_energy_exact
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      U v = m ∧
      (∀ c, U (omegaStep TreeN.zero v c) = if memB c cs then a c else m) ∧
      omegaEnergyBound TreeN.zero U (sumL cs (fun c => (m + -a c) * (m + -a c))) ∧
      (∀ V M, V v = m →
        (∀ c, InL c cs → V (omegaStep TreeN.zero v c) = a c) →
        omegaEnergyBound TreeN.zero V M →
        sumL cs (fun c => (m + -a c) * (m + -a c)) ≤ M) := by
  refine ⟨omegaSiblingFinitePotential v cs a m,
    omegaSiblingFinitePotential_parent v cs a m,
    omegaSiblingFinitePotential_all_children v cs hcs a m,
    omegaSiblingFinitePotential_energyBound v cs hcs a m, ?_⟩
  intro V M hv hchild hM
  exact omegaCofiniteSibling_pinned_energy_lower v cs hcs a m V M hv hchild hM

theorem omegaCofiniteSibling_energy_lower
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar)
    (V : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hchild : ∀ c, InL c cs → V (omegaStep TreeN.zero v c) = a c)
    (hrest : ∀ c, ¬ InL c cs → V (omegaStep TreeN.zero v c) = m)
    (hM : omegaEnergyBound TreeN.zero V M) :
    sumL cs (fun c => (m + -a c) * (m + -a c)) ≤ M := by
  have hv := omegaCofiniteChildrenEqual_forces_parent v cs V m M hrest hM
  exact omegaCofiniteSibling_pinned_energy_lower v cs hcs a m V M hv hchild hM

theorem omegaCofiniteSibling_global_minimum
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      U v = m ∧
      (∀ c, U (omegaStep TreeN.zero v c) = if memB c cs then a c else m) ∧
      omegaEnergyBound TreeN.zero U (sumL cs (fun c => (m + -a c) * (m + -a c))) ∧
      (∀ V M,
        (∀ c, InL c cs → V (omegaStep TreeN.zero v c) = a c) →
        (∀ c, ¬ InL c cs → V (omegaStep TreeN.zero v c) = m) →
        omegaEnergyBound TreeN.zero V M →
        sumL cs (fun c => (m + -a c) * (m + -a c)) ≤ M) := by
  refine ⟨omegaSiblingFinitePotential v cs a m,
    omegaSiblingFinitePotential_parent v cs a m,
    omegaSiblingFinitePotential_all_children v cs hcs a m,
    omegaSiblingFinitePotential_energyBound v cs hcs a m, ?_⟩
  intro V M hchild hrest hM
  exact omegaCofiniteSibling_energy_lower v cs hcs a m V M hchild hrest hM

theorem omegaCofiniteSibling_minimizer_unique
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (a : TreeN → QStar) (m : QStar)
    (V : OmegaNode TreeN.zero → QStar)
    (hchild : ∀ c, InL c cs → V (omegaStep TreeN.zero v c) = a c)
    (hrest : ∀ c, ¬ InL c cs → V (omegaStep TreeN.zero v c) = m)
    (hM : omegaEnergyBound TreeN.zero V (sumL cs (fun c => (m + -a c) * (m + -a c)))) :
    V = omegaSiblingFinitePotential v cs a m := by
  have hv := omegaCofiniteChildrenEqual_forces_parent v cs V m _ hrest hM
  have hsat : omegaEnergyOn TreeN.zero V (omegaSiblingEdges v cs) =
      sumL cs (fun c => (m + -a c) * (m + -a c)) := by
    unfold omegaEnergyOn omegaSiblingEdges
    rw [omegaSiblingSumMap]
    apply sumL_congr
    intro c hc
    change (V v + -V (omegaStep TreeN.zero v c)) *
      (V v + -V (omegaStep TreeN.zero v c)) = _
    rw [hv, hchild c hc]
  apply omegaPotential_eq_of_finite_support_drops V (omegaSiblingFinitePotential v cs a m)
    v (omegaSiblingEdges v cs)
  · rw [hv, omegaSiblingFinitePotential_parent]
  · intro e he
    obtain ⟨c, hc, heq⟩ := inL_mapL_inv he
    rw [heq]
    change V v + -V (omegaStep TreeN.zero v c) =
      omegaSiblingFinitePotential v cs a m v +
        -omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c)
    rw [hv, hchild c hc, omegaSiblingFinitePotential_parent,
      omegaSiblingFinitePotential_leaf v cs hcs a m c hc]
  · intro e he
    exact omegaEnergyBound_saturated_exterior_zero TreeN.zero V _
      (omegaSiblingEdges v cs) (omegaSiblingEdges_nodup v cs hcs) hM hsat e he
  · intro e he
    exact omegaSiblingFinitePotential_noExterior v cs a m e he

end Rootless
end LocalStar
