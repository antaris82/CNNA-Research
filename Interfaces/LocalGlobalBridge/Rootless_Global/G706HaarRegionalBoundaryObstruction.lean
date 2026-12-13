import Rootless_Global.G705HaarRegionalAlgebraNet
import Rootless_Global.G699HaarFiniteResponseCommutant
import Rootless_Global.G410ConeDistanceLower

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r185OmitRegion (e : OmegaOrientedEdge TreeN.zero) : R185Region :=
  fun a => ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)

theorem r185OmitRegion_down (e : OmegaOrientedEdge TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (hd : r185OmitRegion e d) : r185OmitRegion e a := by
  intro n hn
  obtain ⟨m,hm⟩ := omegaHaarAnchorLE_edgeCovered a d h n e hn
  exact hd m hm

theorem r185OmitRegion_incoming (a : OmegaHaarAnchorIndex) :
    r185OmitRegion (omegaParent TreeN.zero a.root,omegaIncoming TreeN.zero a.root) a :=
  omegaSectorCut_incoming_not_mem a.root (TreeN.succ a.b)

theorem r185Omitted_unit_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (e : OmegaOrientedEdge TreeN.zero)
    (he : r185OmitRegion e a) : omegaHaarCompletion_reminimize p a (r163EdgeUnit p e) = omegaHaarCompletion_zero p := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p a C,omegaHaarCompletion_pair_zero_right,r163EdgeUnit_pair]
  exact omegaHaarCompletion_reminimize_omittedEdge_zero p a C e he

theorem r185RegionExpr_scalar_on (p : OmegaNode TreeN.zero) (R : R185Region) (U : OmegaHaarNamedEnergyCompletion p)
    (hz : ∀ a, R a → omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p) (X : R181ResponseExpr) :
    r185RegionExpr R X → ∃ s : TreeR QStar, r181ResponseEval p X U = omegaHaarCompletion_scale p s U := by
  induction X with
  | unit =>
    intro _
    exact ⟨𝟙,(omegaHaarCompletion_scale_one p U).symm⟩
  | sector a =>
    intro h
    exact ⟨𝟘,(hz a h).trans (omegaHaarCompletion_scale_zero p U).symm⟩
  | sum X Y hx hy =>
    intro h
    obtain ⟨s,hs⟩ := hx h.1
    obtain ⟨t,ht⟩ := hy h.2
    refine ⟨s+t,?_⟩
    change omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Y U) = _
    rw [hs,ht,omegaHaarCompletion_scale_add_scalar]
  | scale r X hx =>
    intro h
    obtain ⟨s,hs⟩ := hx h
    refine ⟨r*s,?_⟩
    change omegaHaarCompletion_scale p r (r181ResponseEval p X U) = _
    rw [hs,omegaHaarCompletion_scale_mul]
  | product X Y hx hy =>
    intro h
    obtain ⟨s,hs⟩ := hx h.1
    obtain ⟨t,ht⟩ := hy h.2
    refine ⟨t*s,?_⟩
    change r181ResponseEval p X (r181ResponseEval p Y U) = _
    rw [ht,r181ResponseEval_scale,hs,omegaHaarCompletion_scale_mul]

theorem r185RegionAlgebra_omitted_line (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero)
    (R : R185Region) (h : ∀ a, R a → r185OmitRegion e a) (A : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) : ∃ s : TreeR QStar, r181AlgebraRep p A (r163EdgeUnit p e) = omegaHaarCompletion_scale p s (r163EdgeUnit p e) := by
  obtain ⟨X,hX,rfl⟩ := ha
  exact r185RegionExpr_scalar_on p R _ (fun a ha => r185Omitted_unit_zero p a e (h a ha)) X hX

theorem r185RegionAlgebra_omitted_offdiag (p : OmegaNode TreeN.zero) (e f : OmegaOrientedEdge TreeN.zero) (hne : e ≠ f)
    (R : R185Region) (h : ∀ a, R a → r185OmitRegion e a) (A : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) : omegaHaarCompletion_pair p (r163EdgeUnit p f) (r181AlgebraRep p A (r163EdgeUnit p e)) = 𝟘 := by
  obtain ⟨s,hs⟩ := r185RegionAlgebra_omitted_line p e R h A ha
  rw [hs,omegaHaarCompletion_pair_scale_right,r163EdgeUnit_pair_distinct p f e hne,mul_zero]

theorem r185RegionAlgebra_parent_obstruction (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (e f : OmegaOrientedEdge TreeN.zero) (hne : e ≠ f) (R : R185Region) (h : ∀ d, R d → r185OmitRegion e d)
    (hn : omegaHaarCompletion_pair p (r163EdgeUnit p f) (omegaHaarCompletion_reminimize p a (r163EdgeUnit p e)) ≠ 𝟘) :
    ¬ r185RegionAlgebra p R (r181AlgebraClass p (.sector a)) := by
  intro ha
  exact hn (r185RegionAlgebra_omitted_offdiag p e f hne R h _ ha)

end Rootless
end LocalStar
