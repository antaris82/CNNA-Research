import Rootless_F0_A0.FiniteSubgraphSchurRealization
import Rootless_Global.G0j59CofinalRationalChartClosure
import LocalStar.UnaryUniversalProperty
import TreeAnalysis.CompletenessScope
import LocalStar.WiredNetwork

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- An actual finite region for a specified axis. This proves only indexed nonemptiness. -/
def r45Region_singleton (b : TreeN) (axis : Child b) : Region b axis where
  base := Node.spine TreeZ.zeroZ
  tree := omegaAddressHull ([] : List (Word (Child b)))

theorem r45Region_nonempty (b : TreeN) (axis : Child b) :
    Nonempty (Region b axis) := ⟨r45Region_singleton b axis⟩

/-- Exact charts force the edge drop to be rational at its first guaranteed stage. -/
theorem r45ExactPotentialCharts_threshold_rational
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (D : OmegaPinnedRealCofinalExactRationalPotentialCharts V)
    (e : OmegaOrientedEdge TreeN.zero) :
    ∃ q : QStar,
      omegaRealEdgeDrop (V (D.threshold e)).potential e = TreeR.ofQ q := by
  refine ⟨omegaEdgeDrop TreeN.zero
    (D.rationalPotential (D.threshold e)) e, ?_⟩
  exact D.exact_on_chart (D.threshold e) e
    (D.coverage e (D.threshold e) (TreeN.le_refl _))

/-- A uniformly nonrational edge drop obstructs a universal exact rational chart. -/
theorem r45ExactPotentialCharts_no_irrational_edge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (e : OmegaOrientedEdge TreeN.zero)
    (hirr : ∀ (n : TreeN) (q : QStar),
      omegaRealEdgeDrop (V n).potential e ≠ TreeR.ofQ q) :
    ¬ Nonempty (OmegaPinnedRealCofinalExactRationalPotentialCharts V) := by
  intro ⟨D⟩
  exact hirr (D.threshold e)
    (omegaEdgeDrop TreeN.zero (D.rationalPotential (D.threshold e)) e)
    (D.exact_on_chart (D.threshold e) e
      (D.coverage e (D.threshold e) (TreeN.le_refl _)))

/-- Strengthening: exact charts force every edge drop to be rational from its threshold on. -/
theorem r45ExactPotentialCharts_eventually_rational
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (D : OmegaPinnedRealCofinalExactRationalPotentialCharts V)
    (e : OmegaOrientedEdge TreeN.zero) :
    ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      ∃ q : QStar, omegaRealEdgeDrop (V n).potential e = TreeR.ofQ q :=
  ⟨D.threshold e, fun n hn =>
    ⟨omegaEdgeDrop TreeN.zero (D.rationalPotential n) e,
      D.exact_on_chart n e (D.coverage e n hn)⟩⟩

/-- Obstruction under cofinal (not necessarily permanent) nonrationality of one edge drop. -/
theorem r45ExactPotentialCharts_no_cofinal_irrational_edge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (e : OmegaOrientedEdge TreeN.zero)
    (hcof : ∀ N : TreeN, ∃ n : TreeN, TreeN.PathLE N n ∧
      ∀ q : QStar, omegaRealEdgeDrop (V n).potential e ≠ TreeR.ofQ q) :
    ¬ Nonempty (OmegaPinnedRealCofinalExactRationalPotentialCharts V) := by
  intro ⟨D⟩
  obtain ⟨N, hN⟩ := r45ExactPotentialCharts_eventually_rational V D e
  obtain ⟨n, hn, hirr⟩ := hcof N
  obtain ⟨q, hq⟩ := hN n hn
  exact hirr q hq

end Rootless

namespace UnaryUniversal

/-- The existing intrinsic TreeZ is a concrete nontrivial carrier for CommGroupData. -/
def r45TreeZCommGroupData : CommGroupData TreeZ where
  mon := {
    op := fun x y => x + y
    unit := TreeZ.zeroZ
    assoc := TreeZ.add_assoc'
    unit_left := TreeZ.zero_add'
    unit_right := fun x => (TreeZ.add_comm' x TreeZ.zeroZ).trans (TreeZ.zero_add' x)
  }
  inv := fun x => -x
  inv_left := TreeZ.neg_add_cancel'
  comm := TreeZ.add_comm'

theorem r45TreeZCommGroupData_nonempty : Nonempty (CommGroupData TreeZ) :=
  ⟨r45TreeZCommGroupData⟩

end UnaryUniversal
end LocalStar

namespace TreeR

/-- Constant explicitly represented Cauchy data form a tracked tower. -/
def r45TrackedTower_constant {K : Type} [TOField K] (c : CSeq K) :
    TrackedCauchyTower K where
  r := fun _ => c
  ν := fun _ => TreeN.zero
  cauchy := by
    intro k i j _ _
    change mkR c ≤ mkR c + ofQ (eps k)
    have hz : (𝟘 : TreeR K) ≤ ofQ (eps k) := by
      rw [← ofQ_zero]
      exact ofQ_le_ofQ (eps_nonneg (K := K) k)
    have h := add_le_add_left (mkR c) hz
    rw [CSR.add_zero] at h
    exact h

def r45TrackedTower_zero (K : Type) [TOField K] : TrackedCauchyTower K :=
  r45TrackedTower_constant (constSeq (𝟘 : K))

theorem r45TrackedTower_nonempty (K : Type) [TOField K] :
    Nonempty (TrackedCauchyTower K) := ⟨r45TrackedTower_zero K⟩

end TreeR

namespace LocalStar.Wired

/-- At depth zero there is no primitive edge in the wired finite network. -/
theorem r45WEdge_depthZero_empty (b : TreeN) :
    ¬ Nonempty (WEdge b TreeN.zero) := by
  intro ⟨e⟩
  exact TreeN.not_lt_zero (Word.depth e.parent) e.lt

/-- At arity zero the wired network cannot have a child-labelled edge. -/
theorem r45WEdge_arityZero_empty (n : TreeN) :
    ¬ Nonempty (WEdge TreeN.zero n) := by
  intro ⟨e⟩
  exact Child.zero_empty e.sym

/-- A given child symbol creates a genuine edge at each positive finite depth. -/
def r45WEdge_initial (b : TreeN) (axis : Child b) (n : TreeN) :
    WEdge b (TreeN.succ n) where
  parent := []
  sym := axis
  lt := TreeN.zero_lt_succ n

theorem r45WEdge_positive_nonempty (b : TreeN) (axis : Child b) (n : TreeN) :
    Nonempty (WEdge b (TreeN.succ n)) := ⟨r45WEdge_initial b axis n⟩

end LocalStar.Wired

#print axioms LocalStar.Rootless.r45Region_nonempty
#print axioms LocalStar.Rootless.r45ExactPotentialCharts_threshold_rational
#print axioms LocalStar.Rootless.r45ExactPotentialCharts_no_irrational_edge
#print axioms LocalStar.Rootless.r45ExactPotentialCharts_eventually_rational
#print axioms LocalStar.Rootless.r45ExactPotentialCharts_no_cofinal_irrational_edge
#print axioms LocalStar.UnaryUniversal.r45TreeZCommGroupData_nonempty
#print axioms TreeR.r45TrackedTower_nonempty

#print axioms LocalStar.Wired.r45WEdge_depthZero_empty
#print axioms LocalStar.Wired.r45WEdge_arityZero_empty
#print axioms LocalStar.Wired.r45WEdge_positive_nonempty
