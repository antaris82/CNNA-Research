import Rootless_Global.G327NestedRealEdgeStages
import Rootless_Global.G304FiniteSupportEnergyLimit

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- The difference of nested real finite-edge integrals vanishes on old edges. -/
theorem omegaNestedRealStage_diff_old (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n m : TreeN)
    (hnm : TreeN.PathLE n m)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (D.cut n)) :
    omegaRealEdgeDrop (fun v =>
      (omegaNestedRealEdgeStage a D m).potential v +
      -(omegaNestedRealEdgeStage a D n).potential v) e = 𝟘 := by
  rw [omegaRealEdgeDrop_sub,
    omegaNestedRealEdgeStage_on a D m e (D.nested n m hnm e he),
    omegaNestedRealEdgeStage_on a D n e he]
  exact add_neg_cancel _

/-- On a newly exposed edge the difference is exactly the assigned datum. -/
theorem omegaNestedRealStage_diff_new (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n m : TreeN)
    (e : OmegaOrientedEdge TreeN.zero)
    (hm : InL e (D.cut m)) (hn : ¬ InL e (D.cut n)) :
    omegaRealEdgeDrop (fun v =>
      (omegaNestedRealEdgeStage a D m).potential v +
      -(omegaNestedRealEdgeStage a D n).potential v) e = D.value e := by
  rw [omegaRealEdgeDrop_sub,
    omegaNestedRealEdgeStage_on a D m e hm,
    omegaNestedRealEdgeStage_outside a D n e hn, neg_zero, add_zero]

/-- No new gradient appears outside the later finite probe. -/
theorem omegaNestedRealStage_diff_outside (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n m : TreeN)
    (hnm : TreeN.PathLE n m)
    (e : OmegaOrientedEdge TreeN.zero) (hm : ¬ InL e (D.cut m)) :
    omegaRealEdgeDrop (fun v =>
      (omegaNestedRealEdgeStage a D m).potential v +
      -(omegaNestedRealEdgeStage a D n).potential v) e = 𝟘 := by
  have hn : ¬ InL e (D.cut n) := by
    intro he
    exact hm (D.nested n m hnm e he)
  rw [omegaRealEdgeDrop_sub,
    omegaNestedRealEdgeStage_outside a D m e hm,
    omegaNestedRealEdgeStage_outside a D n e hn, neg_zero, add_zero]

/-- Exact *global* (not merely sampled) energy of each finite stage increment.
    Unlike strong Cauchy convergence, this conclusion needs no tail modulus. -/
theorem omegaNestedRealStage_diff_global_energy (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n m : TreeN)
    (hnm : TreeN.PathLE n m) :
    TreeR.IsLUB
      (OmegaRealSampleEnergySet (fun v =>
        (omegaNestedRealEdgeStage a D m).potential v +
        -(omegaNestedRealEdgeStage a D n).potential v))
      (omegaRealEnergyOn (fun v =>
        (omegaNestedRealEdgeStage a D m).potential v +
        -(omegaNestedRealEdgeStage a D n).potential v) (D.cut m)) := by
  apply omegaFiniteGradientEnergy_isLUB
  · exact D.nodup m
  · intro e he
    exact omegaNestedRealStage_diff_outside a D n m hnm e he


/-- Exact square cost of the newly exposed primitive edges; this is a finite
    sum and therefore makes no hidden completeness or choice assumption. -/
def omegaNestedNewEdgeCost (D : OmegaNestedRealEdgeData) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  if memB e (D.cut n) then 𝟘 else D.value e * D.value e

theorem omegaNestedNewEdgeCost_old (D : OmegaNestedRealEdgeData) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (D.cut n)) :
    omegaNestedNewEdgeCost D n e = 𝟘 := by
  unfold omegaNestedNewEdgeCost
  rw [(memB_iff e (D.cut n)).mpr he]
  rfl

theorem omegaNestedNewEdgeCost_new (D : OmegaNestedRealEdgeData) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (D.cut n)) :
    omegaNestedNewEdgeCost D n e = D.value e * D.value e := by
  unfold omegaNestedNewEdgeCost
  cases hb : memB e (D.cut n) with
  | false => rfl
  | true => exact False.elim (he ((memB_iff e (D.cut n)).mp hb))

/-- The entire energy of a later-minus-earlier stage is precisely the
    quadratic contribution of newly exposed edges, once each. -/
theorem omegaNestedRealStage_diff_exact_new_energy (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n m : TreeN)
    (hnm : TreeN.PathLE n m) :
    omegaRealEnergyOn (fun v =>
      (omegaNestedRealEdgeStage a D m).potential v +
      -(omegaNestedRealEdgeStage a D n).potential v) (D.cut m) =
    SComplex.sumRL (D.cut m) (omegaNestedNewEdgeCost D n) := by
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_congr
  intro e he
  unfold omegaRealEdgeCost
  cases omegaRealEdge_membership_decidable e (D.cut n) with
  | inl hn =>
    rw [omegaNestedRealStage_diff_old a D n m hnm e hn, zero_mul,
      omegaNestedNewEdgeCost_old D n e hn]
  | inr hn =>
    rw [omegaNestedRealStage_diff_new a D n m e he hn,
      omegaNestedNewEdgeCost_new D n e hn]

/-- An exact global LUB formula for the square-energy tail of a nested stage. -/
theorem omegaNestedRealStage_diff_energy_lub (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n m : TreeN)
    (hnm : TreeN.PathLE n m) :
    TreeR.IsLUB
      (OmegaRealSampleEnergySet (fun v =>
        (omegaNestedRealEdgeStage a D m).potential v +
        -(omegaNestedRealEdgeStage a D n).potential v))
      (SComplex.sumRL (D.cut m) (omegaNestedNewEdgeCost D n)) := by
  rw [← omegaNestedRealStage_diff_exact_new_energy a D n m hnm]
  exact omegaNestedRealStage_diff_global_energy a D n m hnm

/-- A *given* effective quadratic-tail certificate, not a certificate
    extracted from mere boundedness of partial energies. -/
structure OmegaNestedRealTailCertificate (D : OmegaNestedRealEdgeData) where
  modulus : TreeN → TreeN
  tail : ∀ k n m, TreeN.PathLE (modulus k) n → TreeN.PathLE n m →
    SComplex.sumRL (D.cut m) (omegaNestedNewEdgeCost D n) ≤
      TreeR.ofQ (eps (K := QStar) k)

/-- Finite-square-tail bounds control every finite primitive edge sample. -/
theorem omegaNestedRealStage_tail_bound (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (C : OmegaNestedRealTailCertificate D)
    (k n m : TreeN) (hn : TreeN.PathLE (C.modulus k) n)
    (hnm : TreeN.PathLE n m)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v =>
      (omegaNestedRealEdgeStage a D m).potential v +
      -(omegaNestedRealEdgeStage a D n).potential v) F ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  have hl := omegaNestedRealStage_diff_energy_lub a D n m hnm
  exact TreeR.le_trans (hl.1 _ ⟨F, hF, rfl⟩) (C.tail k n m hn hnm)

/-- Constructive strong energy-Cauchy control from finite quadratic tails.
    This is a necessary analytical bridge for infinite l2 data, but does
    not yet manufacture rational coefficient approximations. -/
theorem omegaNestedRealStage_energyCauchy (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (C : OmegaNestedRealTailCertificate D) :
    OmegaPinnedRealEnergyCauchy (omegaNestedRealEdgeStage a D) C.modulus := by
  intro k n m hn hm F hF
  cases TreeN.le_total n m with
  | inl hnm =>
    have hh := omegaNestedRealStage_tail_bound a D C k n m hn hnm F hF
    have hf : (fun v => (omegaNestedRealEdgeStage a D n).potential v +
        -(omegaNestedRealEdgeStage a D m).potential v) =
        (fun v => -((omegaNestedRealEdgeStage a D m).potential v +
          -(omegaNestedRealEdgeStage a D n).potential v)) := by
      funext v
      rw [neg_add, neg_neg]
      exact add_comm _ _
    rw [hf, omegaRealEnergyOn_neg]
    exact hh
  | inr hmn =>
    exact omegaNestedRealStage_tail_bound a D C k m n hm hmn F hF

end Rootless
end LocalStar
