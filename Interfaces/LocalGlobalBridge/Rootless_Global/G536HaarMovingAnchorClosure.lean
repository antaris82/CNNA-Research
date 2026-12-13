import Rootless_Global.G535HaarConeClosureCharacterization
import Rootless_Global.G531HaarUnionNonDensity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarMovingEnergyApprox (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ root : OmegaNode TreeN.zero, ∃ a : OmegaHaarDirectedUnion root, ∀ F, NodupL F →
    omegaRealEnergyOn (fun v => U v + -omegaHaarDirectedUnion_potential root a v) F ≤ TreeR.ofQ (eps k)

theorem omegaHaarMovingEnergyApprox_of_tailTight (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : OmegaRealTailTight U) : OmegaHaarMovingEnergyApprox U := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨A,hA,V,hV,_,hVU⟩ := omegaRealTailTight_finiteRationalApprox (OmegaNode.spine TreeZ.zeroZ) U h j
  obtain ⟨z,_,hz⟩ := omega_subgraph_common_ancestor [] A
  let root : OmegaNode TreeN.zero := OmegaNode.spine z
  let W := fun v => TreeR.ofQ (V v)
  have hW : ∀ e, ¬ InL e A → omegaRealEdgeDrop W e = 𝟘 := by
    intro e he
    dsimp only [W]
    rw [omegaRealEdgeDrop_ofQ,hV e he,TreeR.ofQ_zero]
  obtain ⟨a,ha⟩ := omegaHaarUnion_finiteConeGradient_approx root W A hA (fun e he => (hz e he).1) hW j
  let P := omegaHaarDirectedUnion_potential root a
  refine ⟨root,a,?_⟩
  intro F hF
  have he : (fun v => U v + -P v) = fun v => -(W v + -U v) + (W v + -P v) := by
    funext v
    rw [neg_add,neg_neg,add_comm (-W v) (U v),add_assoc (U v) (-W v) (W v + -P v),← add_assoc (-W v) (W v) (-P v),neg_add_cancel,zero_add]
  rw [he]
  have ht := omegaRealEnergyOn_triangle (fun v => -(W v + -U v)) (fun v => W v + -P v) F
  rw [omegaRealEnergyOn_neg] at ht
  have hbound := TreeR.le_trans (hVU F hF) (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps j))
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hbound)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (ha F hF))
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hb
  rw [omegaRealFourEps_shift k] at hb
  exact TreeR.le_trans ht hb

theorem omegaHaarMovingEnergyApprox_tailTight (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : OmegaHaarMovingEnergyApprox U) : OmegaRealTailTight U := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨root,a,ha⟩ := h j
  let W := omegaHaarDirectedUnion_potential root a
  let V := fun v => U v + -W v
  obtain ⟨A,hA,_,hW⟩ := omegaHaarDirectedUnion_coneTailTight root a j
  refine ⟨A,hA,?_⟩
  intro F hF
  have hV : SComplex.sumRL F (omegaRealPrimitiveExteriorCost V A) ≤ TreeR.ofQ (eps j) := by
    rw [omegaRealExterior_sum_filter]
    exact ha _ (nodup_filterL _ hF)
  have he : (fun v => V v + W v) = U := by
    funext v
    dsimp only [V]
    rw [add_assoc,neg_add_cancel,add_zero]
  have ht := omegaRealExterior_sum_triangle V W A F
  rw [he] at ht
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hV)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hW F hF))
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hb
  rw [omegaRealFourEps_shift k] at hb
  exact TreeR.le_trans ht hb

theorem omegaHaarMovingEnergyApprox_iff_tailTight (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaHaarMovingEnergyApprox U ↔ OmegaRealTailTight U :=
  ⟨omegaHaarMovingEnergyApprox_tailTight U,omegaHaarMovingEnergyApprox_of_tailTight U⟩

theorem omegaHaarUnion_allAnchorsApprox_iff_constant (U : OmegaNode TreeN.zero → TreeR QStar)
    (anchor : OmegaNode TreeN.zero) : (∀ root, OmegaHaarUnionEnergyApprox root U) ↔ ∀ v, U v = U anchor := by
  constructor
  · intro h
    exact omegaHaarUnion_allAnchorsApprox_constant U h anchor
  · intro h root
    have hz := (omegaRealZeroGradient_iff_constant U anchor).mpr h
    exact omegaHaarUnion_finiteConeGradient_approx root U [] trivial (fun _ he => he.elim) (fun e _ => hz e)

end Rootless
end LocalStar
