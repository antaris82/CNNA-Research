module

public import LocalStar.RayRealInformation

@[expose] public section

/-!
# Task 16 — Parts I and V (items 3, 19). Prerequisites and canonicity of rays and prefix towers

**F02.**  `Ray α := TreeN → α` (`ray_def`): the definition needs the unary index carrier `TreeN`
and the alphabet `α`; it needs neither `Word`, `TreeZ`, `TreeQ` nor `TreeR`.  The finite-word
carrier enters only through the prefix map `Ray.prefixAt : Ray α → TreeN → Word α`; the
coherent-prefix reconstruction (Task 15 `RayReal.prefixMap_image`, `rayOfPrefixes_prefixAt`)
needs no assumption on `α`.

**Canonicity relative to the alphabet.**  Prefix towers are natural for every alphabet map
`f : α → β`: `prefixAt (f ∘ r) = mapL f ∘ prefixAt r` (`prefixAt_map`), coherence is preserved
(`coherent_map`), and the reconstruction commutes with relabelling (`rayOfPrefixes_map`).
Over the unary alphabet there is exactly one ray (`unary_ray_unique`): the ray boundary is
nontrivial only with at least two letters, although the index carrier `TreeN` is the same.
-/

open TreeN ListOps Word

namespace LocalStar
namespace RayPre

open Info RayReal

variable {α β : Type}

/-- The ray carrier is the function type on the unary index carrier. -/
theorem ray_def : Ray α = (TreeN → α) := rfl

/-- **Naturality of prefixes** under alphabet maps. -/
theorem prefixAt_map (f : α → β) (r : Ray α) :
    ∀ n, Ray.prefixAt (fun i => f (r i)) n = mapL f (Ray.prefixAt r n)
  | [] => rfl
  | _ :: n => by
    show f (r n) :: Ray.prefixAt (fun i => f (r i)) n = f (r n) :: mapL f (Ray.prefixAt r n)
    rw [prefixAt_map f r n]

/-- Alphabet maps preserve coherent towers. -/
theorem coherent_map (f : α → β) {P : TreeN → Word α} (h : Coherent P) :
    Coherent (fun n => mapL f (P n)) := by
  refine ⟨?_, fun n => ?_⟩
  · show mapL f (P TreeN.zero) = []
    rw [h.1]
    rfl
  · obtain ⟨c, hc⟩ := h.2 n
    refine ⟨f c, ?_⟩
    show mapL f (P (succ n)) = f c :: mapL f (P n)
    rw [hc]
    rfl

/-- **The reconstruction commutes with relabelling.** -/
theorem rayOfPrefixes_map (f : α → β) (P : TreeN → Word α) (h : Coherent P) :
    rayOfPrefixes (fun n => mapL f (P n)) (coherent_map f h) = fun i => f (rayOfPrefixes P h i) := by
  apply prefixMap_injective
  funext n
  show Ray.prefixAt (rayOfPrefixes (fun n => mapL f (P n)) (coherent_map f h)) n =
    Ray.prefixAt (fun i => f (rayOfPrefixes P h i)) n
  rw [prefixAt_rayOfPrefixes, prefixAt_map f (rayOfPrefixes P h) n, prefixAt_rayOfPrefixes]

/-- Over the unary alphabet there is exactly one ray. -/
theorem unary_ray_unique (r r' : Ray UnitChild) : r = r' :=
  funext fun n => UnitChild.eq (r n) (r' n)

end RayPre
end LocalStar
end
