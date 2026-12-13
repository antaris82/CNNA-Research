module

public import LocalStar.GlobalResistance
public import LocalStar.PrefixUniformCompletion

@[expose] public section

/-!
# Task 30 — vertex metric completion versus the ray boundary (M4)

Two different completion-like constructions start from the same word tree:

* **the vertex metric** `globalR` (unit-edge effective resistance) on `Word (Child b)`: every
  `globalR`-Cauchy sequence is eventually constant (existing `gcauchy_eventually_const`), so the
  metric completion of the vertex carrier adds **no** new points
  (`vertex_completion_trivial`);
* **the ray boundary** `Ray (Child b)` with the prefix uniformity: complete for modulated Cauchy
  sequences (`RayUniform.modLimit_converges`).

`vertex_vs_ray` records, for one and the same ray `r`, that the successive prefixes of `r` are
*not* `globalR`-Cauchy and converge to no vertex (consecutive prefixes stay at resistance `𝟙`),
while the rays `prefixRays t r n` through those prefixes form a prefix-uniform Cauchy sequence
with explicit modulus `id` whose limit is `r`.  Hence the ray boundary is not (a subset of) the
vertex metric completion, and prefix convergence is not `globalR` convergence.
-/

open TreeN ListOps Word Ray RayUniform

namespace LocalStar

namespace VertexRay

open FTree

variable {b : TreeN}

/-- The rays through the successive prefixes of `r`, continued by the tail `t`. -/
def prefixRays (t r : Ray (Child b)) (n : TreeN) : Ray (Child b) := rayOf t (prefixAt r n)

theorem prefixRays_agree (t r : Ray (Child b)) (n : TreeN) : Agree n (prefixRays t r n) r :=
  agree_of_cyl_prefixAt (rayOf_cyl t (prefixAt r n))

/-- The prefix rays are prefix-uniformly Cauchy with the identity modulus. -/
theorem prefixRays_cauchyMod (t r : Ray (Child b)) : RayCauchyMod (prefixRays t r) (fun k => k) :=
  fun _ m n hm hn => agree_trans (agree_mono hm (prefixRays_agree t r m))
    (agree_symm (agree_mono hn (prefixRays_agree t r n)))

/-- The prefix rays converge prefix-uniformly to `r`. -/
theorem prefixRays_converge (t r : Ray (Child b)) : RayConverges (prefixRays t r) r :=
  fun k => ⟨k, fun n hn => agree_symm (agree_mono hn (prefixRays_agree t r n))⟩

/-- The constructed limit of the prefix rays is `r` itself. -/
theorem prefixRays_limit (t r : Ray (Child b)) : modLimit (prefixRays t r) (fun k => k) = r :=
  rayLimit_unique (modLimit_converges (prefixRays_cauchyMod t r)) (prefixRays_converge t r)

/-- **M4. Vertex metric completion is not the ray boundary.** -/
theorem vertex_vs_ray (t r : Ray (Child b)) :
    ¬ GCauchy (prefixAt r) ∧ (∀ L, ¬ GConverges (prefixAt r) L) ∧
      (∀ n, globalR (prefixAt r n) (prefixAt r (succ n)) = 𝟙) ∧
      RayCauchyMod (prefixRays t r) (fun k => k) ∧ RayConverges (prefixRays t r) r :=
  ⟨prefix_not_gcauchy r, prefix_not_converges r, globalR_prefix_succ r, prefixRays_cauchyMod t r,
    prefixRays_converge t r⟩

/-- **The vertex metric completion adds no points**: every `globalR`-Cauchy sequence of vertices is
equivalent to a constant sequence and converges to that vertex. -/
theorem vertex_completion_trivial {f : TreeN → Word (Child b)} (hf : GCauchy f) :
    ∃ L, GEquiv f (fun _ => L) ∧ GConverges f L :=
  match gcauchy_eventually_const hf with
  | ⟨N, hN⟩ => ⟨f N, fun _ heps => ⟨N, fun i hi => by rw [hN i hi, globalR_self]; exact heps⟩,
      fun _ heps => ⟨N, fun i hi => by rw [hN i hi, globalR_self]; exact heps⟩⟩

end VertexRay

end LocalStar

end
