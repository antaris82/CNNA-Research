module

public import LocalStar.PresentedPrefixReconstruction
public import LocalStar.AlgebraicTreeDistance

@[expose] public section

/-!
# Task 28 — from the presented algebra to path length and the existing global resistance

This higher bridge module is the only Task 28 module that touches a scalar: it imports the
existing resistance theory through `LocalStar.AlgebraicTreeDistance`.  The presented algebra and
its reconstruction (`LocalStar.PresentedPrefixRelations`, `…Equivalence`, `…Reconstruction`) stay
scalar-free.  No effective resistance is redefined: the only scalar quantity is the existing
`FTree.globalR`.

Chain: `PresentedPrefix b` → reconstructed tree (`ParentQS` on `FDQ b`) → primitive paths
(`RootedRel.Anc`, `RootedRel.RDist`) → `TreeN` path length (`lenQ`) → `globalR`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace PresentedPrefix

open RootedRel FTree

variable {b : TreeN}

/-- **Resistance compatibility**: the algebraic tree distance of the presented reconstruction,
embedded in `QStar`, is the established global effective resistance of the word addresses. -/
theorem rdistQ_globalR (u v : Word (Child b)) (n : TreeN) :
    RDist ParentQS (wordQ u) (wordQ v) n ↔ natCast n = globalR u v := by
  rw [← PrefixPartial.rdist_globalR]
  exact (rdist_transport wordQ qWord qWord_wordQ wordQ_qWord parentQS_wordQ_iff u v n).symm

/-- The same statement for arbitrary vertices of the reconstructed tree. -/
theorem rdistQ_globalR_vertices (x y : FDQ b) (n : TreeN) :
    RDist ParentQS x y n ↔ natCast n = globalR (qWord x) (qWord y) := by
  have h := rdistQ_globalR (qWord x) (qWord y) n
  rw [wordQ_qWord, wordQ_qWord] at h
  exact h

/-- The distance exists and is unique. -/
theorem rdistQ_exists_unique (x y : FDQ b) :
    ∃ n, RDist ParentQS x y n ∧ ∀ n', RDist ParentQS x y n' → n' = n := by
  obtain ⟨n, hn, hu⟩ := PrefixPartial.rdist_exists_unique (qWord x) (qWord y)
  refine ⟨n, (rdistQ_globalR_vertices x y n).mpr ((PrefixPartial.rdist_globalR _ _ n).mp hn), fun n' h' => ?_⟩
  exact hu n' ((PrefixPartial.rdist_globalR _ _ n').mpr ((rdistQ_globalR_vertices x y n').mp h'))

/-- Every reconstructed edge has resistance one. -/
theorem presQ_edge_resistance {x y : FDQ b} (h : ParentQS x y) : globalR (qWord x) (qWord y) = 𝟙 := by
  rw [← wordQ_qWord x, ← wordQ_qWord y] at h
  obtain ⟨c, hc⟩ := (parentQS_wordQ_iff _ _).mpr h
  rw [hc, globalR_parent_child]

/-- **Length and resistance**: the intrinsic length of a full-domain element is the resistance
between the root and its word address. -/
theorem lenQ_globalR (x : FDQ b) : natCast (lenQ x) = globalR [] (qWord x) :=
  (PrefixPartial.fd_path_resistance ((PrefixPartial.anc_one_iff (qWord x) _).mpr rfl)).symm

/-- `globalR` is invariant under every isomorphism of presented algebras. -/
theorem globalR_presIso_invariant {b' : TreeN} (ψ : PresAlgIso b b') (u v : Word (Child b)) :
    globalR (mapL (PrefixPartial.childMap ψ.toPIso) u) (mapL (PrefixPartial.childMap ψ.toPIso) v) =
      globalR u v :=
  PrefixPartial.globalR_iso_invariant ψ.toPIso u v

end PresentedPrefix

end LocalStar

end
