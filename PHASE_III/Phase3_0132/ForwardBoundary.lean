import Phase3_0128.SpineExhaustion
import Phase3_0119.SelectionGeometry
import Phase3_0130.MonotoneDiagonal

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "Z" => omegaHaarCompletion_zero o

theorem p3ej_side_cut_base (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (b n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaSectorEdgeCut TreeN.zero (.side z c hc w) (r248Arity b) n)) :
    omegaBase e.1 = z := by
  obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp
    (r251_edge_source_reach ⟨.side z c hc w,b⟩ e n he)
  change omegaDescend TreeN.zero (.side z c hc w) (ArityEmbedding.wordOmega u) = e.1 at hu
  rw [p3sel_side_descend_base] at hu
  exact (congrArg omegaBase hu).symm

theorem p3ej_forward_side_disjoint (t z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (b d : TreeN) (ht : ¬ TreeZ.LE t z) :
    R251EdgeDisjoint ⟨.spine t,d⟩ ⟨.side z c hc w,b⟩ := by
  intro e
  by_cases h : TreeZ.LE t (omegaBase e.1)
  · apply Or.inr
    intro n hn
    have hb := p3ej_side_cut_base z c hc w b n e hn
    rw [hb] at h
    exact ht h
  · exact Or.inl (p3ef_spine_past_omitted t d e h)

theorem p3ej_forward_side_zero (t z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (b d : TreeN) (ht : ¬ TreeZ.LE t z) (x : H) :
    P ⟨.side z c hc w,b⟩ (P ⟨.spine t,d⟩ x) = Z :=
  omegaHaarCompletion_reminimize_disjoint_zero o _ _ x
    (fun e => (p3ej_forward_side_disjoint t z c hc w b d ht e).symm)

theorem p3ej_forward_spine_fixed (t z : TreeZ) (b : TreeN) (ht : TreeZ.LE z t) (x : H) :
    P ⟨.spine z,b⟩ (P ⟨.spine t,TreeN.zero⟩ x) = P ⟨.spine t,TreeN.zero⟩ x :=
  omegaHaarCompletion_reminimize_nested_up o _ _ (p3egHost_spine_le t z TreeN.zero b ht (TreeN.zero_le b)) x

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ej_side_cut_base
#print axioms LocalStar.Rootless.p3ej_forward_side_disjoint
#print axioms LocalStar.Rootless.p3ej_forward_side_zero
#print axioms LocalStar.Rootless.p3ej_forward_spine_fixed
