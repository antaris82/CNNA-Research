import Phase3_0132.ForwardBoundary

/-!
Host test 3.0132 (Claude): side sectors with distinct spine bases are edge-disjoint,
so their response projectors annihilate each other.  This is the geometric step
behind "every translation-invariant quotient character vanishes on side anchors"
(RESEARCH_FINDINGS section 4): a nonzero spine translation moves a side anchor to a
distinct base.  Reuses only p3ej_side_cut_base and
omegaHaarCompletion_reminimize_disjoint_zero.
-/

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3ejHost_side_base_disjoint (z z' : TreeZ) (c c' : TreeN)
    (hc : c ≠ TreeN.zero) (hc' : c' ≠ TreeN.zero) (w w' : Word TreeN) (b b' : TreeN)
    (hz : z ≠ z') :
    R251EdgeDisjoint ⟨.side z c hc w,b⟩ ⟨.side z' c' hc' w',b'⟩ := by
  intro e
  by_cases h : omegaBase e.1 = z
  · apply Or.inr
    intro n hn
    exact hz (h.symm.trans (p3ej_side_cut_base z' c' hc' w' b' n e hn))
  · apply Or.inl
    intro n hn
    exact h (p3ej_side_cut_base z c hc w b n e hn)

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "Z" => omegaHaarCompletion_zero o

theorem p3ejHost_side_base_zero (z z' : TreeZ) (c c' : TreeN)
    (hc : c ≠ TreeN.zero) (hc' : c' ≠ TreeN.zero) (w w' : Word TreeN) (b b' : TreeN)
    (hz : z ≠ z') (x : H) :
    P ⟨.side z c hc w,b⟩ (P ⟨.side z' c' hc' w',b'⟩ x) = Z :=
  omegaHaarCompletion_reminimize_disjoint_zero o _ _ x
    (fun e => (p3ejHost_side_base_disjoint z' z c' c hc' hc w' w b' b (Ne.symm hz) e).symm)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ejHost_side_base_disjoint
#print axioms LocalStar.Rootless.p3ejHost_side_base_zero
