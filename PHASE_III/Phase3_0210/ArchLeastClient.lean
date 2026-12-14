import Phase3_0210.ArchLeastBound
import LocalStar.BarycentricChoiceRetract
-- CL-59 (claim 700f5e22a8964e8b9dfd6d9a75314d8d): accepted candidate C59ArchClient.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField
namespace LocalStar.SComplex

theorem advRho_eq_archQ {b : TreeN} (x : BaryPtE b) :
    advRho x = TreeQ.archQ (advRootDist x) :=
  TreeQ.archQ_search_independent (advRootDist x) _ (le_archBound _)

theorem advRho_le_iff_dist_bound {b : TreeN} (x : BaryPtE b) (n : TreeN) :
    TreeN.PathLE (advRho x) n ↔ advRootDist x ≤ natCast n := by
  rw [advRho_eq_archQ]
  exact TreeQ.archQ_le_iff_bound _ _

theorem advRho_iota_from_archQ {b : TreeN} (c : Child b) (n : TreeN) :
    advRho (advIota c n) = n := by
  rw [advRho_eq_archQ,
    show advRootDist (advIota c n) = natCast n from bdist_root_chain c n,
    TreeQ.archQ_native_cast]

end LocalStar.SComplex
