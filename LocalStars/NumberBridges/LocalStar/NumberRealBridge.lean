module

public import LocalStar.NumberRepresentations
public import LocalStar.RayRealInformation
public import TreeAnalysis.RationalOrder

@[expose] public section

/-!
# Task 18 — composite transition bridges into the regular Cauchy carrier

Small closure-audit bridges (Task 18, §45 D/F) for the transitions

* T05 ∘ T07 : `TriplePath α → TreeQ α → TreeR (TreeQ α)` (`t ↦ ofQ (mk t)`), and
* T02 ∘ (TreeN → TreeR) : `Word α → TreeN → TreeR K` (`w ↦ natR (pathSum w)`).

Both maps were already defined in the accepted sources (`TreeQ.mk`, `TreeR.ofQ`, `Word.pathSum`,
`TreeR.natR`); no carrier, quotient or number system is introduced.  The results state exactly
which information the composite keeps: the composite fibers coincide with the fibers of the first
map (`TreeQ.mk`, resp. `pathSum`), because the second map is injective (`TreeR.ofQ_injective`,
`TreeR.natR_injective`).  In particular the real embedding of a primitive representative forgets
the primitive address exactly as `TreeQ.mk` does (explicit collision `realTriple_collision`) and
nothing more.

Assumption bookkeeping: the ordered-field instance `TOField (TreeQ α)` (Foundation
`TreeQ.instTOField`) requires `[TwoLetters α]`; this assumption appears only in the
`TriplePath` bridge, not in the `pathSum` bridge (which works over any `TOField K`).
-/

open TreeN Word

namespace LocalStar
namespace NumRealBridge

open Info

section Triple

variable {α : Type} [TwoLetters α]

/-- **T05 ∘ T07 exact fibers**: two primitive triples have the same image in the regular Cauchy
carrier `TreeR (TreeQ α)` iff they are related by the Foundation fraction relation. -/
theorem realTriple_fiber (t t' : TriplePath α) :
    TreeR.ofQ (TreeQ.mk t) = TreeR.ofQ (TreeQ.mk t') ↔ TriplePath.Rel t t' :=
  ⟨fun h => TreeQ.exact (TreeR.ofQ_injective h), fun h => congrArg TreeR.ofQ (TreeQ.sound h)⟩

/-- **The composite loses exactly what `TreeQ.mk` loses**: equality of fibers of
`t ↦ ofQ (mk t)` and of `TreeQ.mk`. -/
theorem realTriple_fiber_eq_mk (t t' : TriplePath α) :
    FiberEq (fun s : TriplePath α => TreeR.ofQ (TreeQ.mk s)) t t' ↔ FiberEq TreeQ.mk t t' :=
  ⟨fun h => TreeR.ofQ_injective h, fun h => congrArg TreeR.ofQ h⟩

/-- **Proven address loss through the composite**: an explicit pair of admissible triples with
the same real value and different first primitive addresses. -/
def realTriple_collision :
    Collision (fun t : TriplePath α => TreeR.ofQ (TreeQ.mk t)) (fun t => t.p1) :=
  ⟨NumRep.tOne, NumRep.tTwo, congrArg TreeR.ofQ (TreeQ.sound NumRep.tOne_tTwo_rel),
    NumRep.tOne_tTwo_p1⟩

/-- Consequently the first primitive address does not factor through the real value. -/
theorem realTriple_address_not_factor :
    ¬ Factors (fun t : TriplePath α => TreeR.ofQ (TreeQ.mk t)) (fun t => t.p1) :=
  realTriple_collision.not_factors

/-- The rational value does factor through the real value (positive factorization). -/
theorem realTriple_value_factors :
    Factors (fun t : TriplePath α => TreeR.ofQ (TreeQ.mk t)) TreeQ.mk :=
  fun _ _ h => TreeR.ofQ_injective h

end Triple

section Length

variable {K : Type} [TOField K] {β : Type}

/-- **T02 ∘ (TreeN → TreeR) exact fibers**: two words have the same image under
`w ↦ natR (pathSum w)` iff they have the same primitive path length. -/
theorem realLength_fiber (w w' : Word β) :
    FiberEq (fun u : Word β => TreeR.natR (K := K) (pathSum u)) w w' ↔ FiberEq pathSum w w' :=
  ⟨fun h => TreeR.natR_injective h, fun h => congrArg TreeR.natR h⟩

end Length

end NumRealBridge
end LocalStar
end
