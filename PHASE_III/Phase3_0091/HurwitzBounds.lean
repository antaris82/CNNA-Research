import Phase3_0090.HurwitzComparison

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : Child (r248Arity b)) (n : TreeN)
local notation "Z" => (p3bfKappa o b x ρ c + TreeR.ofQ (p3bfHalfRecip b))
local notation "S" => p3cnHurwitzSquarePartial b n
local notation "R" => TreeR.ofQ (p3bfHalfRecip (b+n))

theorem p3co_hurwitz_enclosure : S + R ≤ Z ∧ Z ≤ (S + R) + R := by
  have ht := p3bf_kappa_tail o b x ρ c n
  have hp := p3bf_partial_formula b n
  rw [p3cn_hurwitz_partial_identification]
  constructor
  · rw [← hp]
    exact TreeR.add_le_add_right _ ht.1
  · have h := TreeR.add_le_add_right (TreeR.ofQ (p3bfHalfRecip b)) ht.2
    rw [add_assoc,add_comm R (TreeR.ofQ (p3bfHalfRecip b)),← add_assoc,hp] at h
    exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3co_hurwitz_enclosure
