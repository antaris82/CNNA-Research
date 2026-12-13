import Rootless_Global.G0j57FiniteSupportScalarClosure
import Rootless_Global.G324FiniteRealEdgeIntegration

open CSR CRing TField TOField TreeR ListOps

namespace LocalStar
namespace Rootless

def r201OneEdgeCompleteness (v : OmegaNode TreeN.zero) (c : TreeN) : Prop :=
  ∀ (V : TreeN → OmegaPinnedRealEnergyCarrier v) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy V μ →
    (∀ n e, e ≠ (v,c) → omegaRealEdgeDrop (V n).potential e = 𝟘) →
    ∃ L : OmegaPinnedRealEnergyCarrier v, OmegaPinnedRealStrongConverges V L

def r201FiniteSupportCompleteness (v : OmegaNode TreeN.zero) : Prop :=
  ∀ (V : TreeN → OmegaPinnedRealEnergyCarrier v) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy V μ → OmegaPinnedRealUniformFiniteGradient V →
    ∃ L : OmegaPinnedRealEnergyCarrier v, OmegaPinnedRealStrongConverges V L

private theorem r201Square_bound (d r : TreeR QStar) (h₁ : d ≤ r) (h₂ : -d ≤ r) :
    d * d ≤ r * r := by
  have h₁' : RNonneg (r + -d) := h₁
  have h₂' : RNonneg (r + d) := by
    change RNonneg (r + -(-d)) at h₂
    rw [neg_neg] at h₂
    exact h₂
  have h := rnonneg_mul h₁' h₂'
  have hf : (r + -d) * (r + d) = r * r + -(d * d) := by
    rw [CSR.right_distrib, CSR.left_distrib r r d, CSR.left_distrib (-d) r d,
      CRing.neg_mul d r, CRing.neg_mul d d, CSR.mul_comm d r,
      CSR.add_assoc (r*r) (r*d), ← CSR.add_assoc (r*d) (-(r*d)) (-(d*d)),
      CRing.add_neg_cancel, CSR.zero_add]
  rw [hf] at h
  exact h

theorem r201OneEdge_scalarCauchy (v : OmegaNode TreeN.zero) (c : TreeN)
    (f : TreeN → TreeR QStar) (μ : TreeN → TreeN) (hf : RCauchyMod f μ) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaOneEdgeReal v c (-f n)) μ := by
  intro k n m hn hm F hF
  let d := f n + -f m
  let r := TreeR.ofQ (eps (K := QStar) k)
  have hd : d ≤ r := by
    have h := TreeR.add_le_add_right (-f m) (hf k n m hn hm)
    rw [CSR.add_right_comm (f m) r (-f m), CRing.add_neg_cancel, CSR.zero_add] at h
    exact h
  have hnd : -d ≤ r := by
    have h := TreeR.add_le_add_right (-f n) (hf k m n hm hn)
    rw [CSR.add_right_comm (f n) r (-f n), CRing.add_neg_cancel, CSR.zero_add] at h
    change -(f n + -f m) ≤ r
    rw [CRing.neg_sub']
    exact h
  have hr0 : (𝟘 : TreeR QStar) ≤ r := TreeR.ofQ_le_ofQ (eps_nonneg k)
  have hr1 : r ≤ (𝟙 : TreeR QStar) := TreeR.ofQ_le_ofQ (eps_le_one k)
  have hsq : d * d ≤ r := by
    have h := TreeR.mul_le_mul_of_nonneg_left hr0 hr1
    rw [CSR.mul_one] at h
    exact TreeR.le_trans (r201Square_bound d r hd hnd) h
  let W := fun w => (omegaOneEdgeReal v c (-f n)).potential w +
    -(omegaOneEdgeReal v c (-f m)).potential w
  change omegaRealEnergyOn W F ≤ r
  have hW : ∀ e, ¬ InL e [(v,c)] → omegaRealEdgeDrop W e = 𝟘 := by
    intro e he
    have hne : e ≠ (v,c) := fun h => he (Or.inl h)
    change omegaRealEdgeDrop (fun w => (omegaOneEdgeReal v c (-f n)).potential w +
      -(omegaOneEdgeReal v c (-f m)).potential w) e = 𝟘
    rw [omegaRealEdgeDrop_sub, omegaOneEdgeReal_drop_outside v c _ e hne,
      omegaOneEdgeReal_drop_outside v c _ e hne, neg_zero, add_zero]
  have hle := omegaRealEnergyOn_le_support W [(v,c)] F ⟨fun h => h,trivial⟩ hF hW
  have hdrop : omegaRealEdgeDrop W (v,c) = d := by
    change omegaRealEdgeDrop (fun w => (omegaOneEdgeReal v c (-f n)).potential w +
      -(omegaOneEdgeReal v c (-f m)).potential w) (v,c) = d
    rw [omegaRealEdgeDrop_sub, omegaOneEdgeReal_drop v c (-f n), omegaOneEdgeReal_drop v c (-f m)]
    change -(-f n) + -(-(-f m)) = f n + -f m
    rw [neg_neg (f n), neg_neg (f m)]
  have hcost : omegaRealEnergyOn W [(v,c)] = d * d := by
    rw [omegaRealEnergyOn_singleton]
    unfold omegaRealEdgeCost
    rw [hdrop]
  rw [hcost] at hle
  exact TreeR.le_trans hle hsq

theorem r201OneEdgeComplete_iff_scalar (v : OmegaNode TreeN.zero) (c : TreeN) :
    r201OneEdgeCompleteness v c ↔ UnrestrictedCompleteness QStar := by
  constructor
  · intro h f μ hf
    let V := fun n => omegaOneEdgeReal v c (-f n)
    obtain ⟨L,hL⟩ := h V μ (r201OneEdge_scalarCauchy v c f μ hf)
      (fun n e he => omegaOneEdgeReal_drop_outside v c (-f n) e he)
    refine ⟨omegaRealEdgeDrop L.potential (v,c),?_⟩
    have hc := omegaPinnedRealStrongConverges_edgewise V L hL (v,c)
    have he : (fun n => omegaRealEdgeDrop (V n).potential (v,c)) = f := by
      funext n
      change omegaRealEdgeDrop (omegaOneEdgeReal v c (-f n)).potential (v,c) = f n
      rw [omegaOneEdgeReal_drop, neg_neg]
    rw [he] at hc
    exact hc
  · intro h V μ hc hs
    apply omegaPinnedRealEnergyCauchy_finiteSupport_strongExists_of_scalarComplete V μ hc _ h
    refine ⟨[(v,c)],?_⟩
    intro n e he
    exact hs n e (fun h => he (Or.inl h))

theorem r201FiniteSupportComplete_iff_scalar (v : OmegaNode TreeN.zero) :
    r201FiniteSupportCompleteness v ↔ UnrestrictedCompleteness QStar := by
  constructor
  · intro h
    apply (r201OneEdgeComplete_iff_scalar v TreeN.zero).mp
    intro V μ hc hs
    apply h V μ hc
    refine ⟨[(v,TreeN.zero)],?_⟩
    intro n e he
    exact hs n e (fun h => he (Or.inl h))
  · intro h V μ hc hs
    exact omegaPinnedRealEnergyCauchy_finiteSupport_strongExists_of_scalarComplete V μ hc hs h

end Rootless
end LocalStar
