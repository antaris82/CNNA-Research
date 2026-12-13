module

public import LocalStar.ResponseInformation
public import LocalStar.InformationRefinement

@[expose] public section

/-!
# Task 16 — Part VIII (items 30–31). The free-response fiber on the restricted domain

Domain: for a fixed terminal set `B`, the finite addressed subtrees `T` containing `B`
(`RespInfo.Contains B`), with the established free terminal convention, unit conductances and
`QStar` scalars.  This is **not** the space of all networks with variable terminals, other
boundary conventions or other conductances.

**E02.**  On this domain the response map has exactly one fiber, the whole domain
(`respOf_single_fiber`), which is nonempty (`RespInfo.contains_hull`), and its value is
`freeResp B` (Task 15 `respOf_eq_free`).  Consequently the response contributes **no**
reconstruction information on the domain: a supplementary observable `E` recovers the subtree
together with the response iff `E` alone is injective on the domain (`pair_injOn_iff_alone`).
The fibers of `respOf B` outside `Contains B` are not classified here (OPEN).

**E04.**  Vertex membership is unrecoverable (Task 15 `vertices_not_from_response`); more
generally no non-constant observable on the domain factors through the response
(`RespInfo.factorsOn_domain_iff`).
-/

open CSR CRing TField TOField FinSum ListOps
open LocalStar.Ground (Terminals)

namespace LocalStar
namespace RespPre

open Info RespInfo

variable {b : TreeN}

/-- **One fiber**: on `Contains B` the response map has the same fibers as a constant map. -/
theorem respOf_single_fiber (B : Terminals b) :
    SameFibersOn (Contains B) (respOf B) (fun _ => Unit.unit) :=
  fun _ _ hT hT' => ⟨fun _ => rfl, fun _ => respOf_same_fiber B hT hT'⟩

/-- **The response adds nothing on the domain**: pair injectivity is injectivity of the
supplementary observable alone. -/
theorem pair_injOn_iff_alone {W : Type} (B : Terminals b) (E : FTree b → W) :
    InjOn (Contains B) (pairMap (respOf B) E) ↔ InjOn (Contains B) E := by
  rw [pairInjOn_iff]
  exact ⟨fun h T T' hT hT' e => h T T' hT hT' (respOf_same_fiber B hT hT') e,
    fun h T T' hT hT' _ e => h T T' hT hT' e⟩

end RespPre
end LocalStar
end
