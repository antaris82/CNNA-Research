module

public import TreeFoundation.InfiniteRays
public import LocalStar.Algebra

@[expose] public section

/-!
# Unbounded finite words, infinite rays, and the unshorted series resistance of a ray prefix

**Vertex carrier.**  The ambient infinite vertex set is the Foundation type of all finite words
`Word (Child b)`; no second carrier is introduced.  A ray is a Foundation `RayFinite b`
(`TreeN → Child b`) and its finite prefixes are `Ray.prefixAt r n`, with
`Ray.depth_prefixAt` / `Ray.pathSum_prefixAt` (depth and primitive path length `n`).

* `prefixAt_injective` — distinct lengths give distinct prefixes;
* `firstRay hb` (for `b ≥ 1`) — the ray that always takes the child `Child.first hb`; its prefixes
  are pairwise distinct and arbitrarily deep (`firstRay_prefix_ne`, `firstRay_deep`);
* `pathEdge r k` — the primitive edge `prefixAt r k → prefixAt r (k+1)`; the edges of the unique
  root path of `prefixAt r n` are exactly these (`rootEdges_prefixAt_succ`).

**Unshorted series experiment.**  On the root-to-prefix path of length `n` (unit edges, *no*
shorting), inject unit current at the root and extract it at the endpoint `prefixAt r n`, which
is grounded.  `IsPathExperiment r n J U` states the grounding and Kirchhoff's law at every path
vertex of position `< n`.

* `pathPot_exp` — existence (explicit potential `n − depth`);
* `path_resistance` — every unit experiment has root potential `n` (the series resistance equals
  the intrinsic depth); `path_unique` — grounded uniqueness on the path;
* `path_resistance_unbounded` — the series resistance is unbounded in `n`.

This is the **unshorted ray** boundary condition; it is *not* the wired experiment of
`LocalStar.WiredNetwork`.  No metric on vertices is defined here, and no statement is made about a
metric completion (that item is recorded as open).
-/

open CSR CRing TField TOField FinSum
open TreeN (PathLT PathLE succ)
open Word (depth)
open Ray (prefixAt)

namespace LocalStar.Wired

variable {α : Type}

theorem prefixAt_injective (r : Ray α) {m n : TreeN} (h : prefixAt r m = prefixAt r n) : m = n := by
  rw [← Ray.depth_prefixAt r m, h, Ray.depth_prefixAt]

/-- For `b ≥ 1`: the ray that always takes the first child. -/
def firstRay {b : TreeN} (hb : PathLT TreeN.zero b) : RayFinite b := fun _ => Child.first hb

theorem firstRay_prefix_ne {b : TreeN} (hb : PathLT TreeN.zero b) {m n : TreeN} (h : m ≠ n) :
    prefixAt (firstRay hb) m ≠ prefixAt (firstRay hb) n :=
  fun e => h (prefixAt_injective _ e)

theorem firstRay_deep {b : TreeN} (hb : PathLT TreeN.zero b) (n : TreeN) :
    depth (prefixAt (firstRay hb) n) = n ∧ Word.pathSum (prefixAt (firstRay hb) n) = n :=
  ⟨Ray.depth_prefixAt _ n, Ray.pathSum_prefixAt _ n⟩

theorem firstRay_unbounded {b : TreeN} (hb : PathLT TreeN.zero b) (n : TreeN) :
    ∃ m, PathLT n (depth (prefixAt (firstRay hb) m)) := Ray.depth_unbounded _ n

/-- The primitive edge from the `k`-th to the `(k+1)`-st prefix. -/
def pathEdge (r : Ray α) (k : TreeN) : Word.Edge α := Word.edgeTo (prefixAt r k) (r k)

theorem pathEdge_child (r : Ray α) (k : TreeN) : (pathEdge r k).child = prefixAt r (succ k) := rfl

theorem rootEdges_prefixAt_succ (r : Ray α) (k : TreeN) :
    Word.rootEdges (prefixAt r (succ k)) = ListOps.appL (Word.rootEdges (prefixAt r k)) [pathEdge r k] :=
  rfl

/-! ## The unshorted series experiment on a ray prefix -/

/-- Net current leaving the path vertex at position `k` along its path edges. -/
def pathOut (r : Ray α) (U : Word α → QStar) : TreeN → QStar
  | [] => U (prefixAt r []) + -U (prefixAt r (succ []))
  | c :: k => (U (prefixAt r (c :: k)) + -U (prefixAt r (succ (c :: k)))) +
      (U (prefixAt r (c :: k)) + -U (prefixAt r k))

/-- Indicator of position `0`. -/
def posInd : TreeN → QStar
  | [] => 𝟙
  | _ :: _ => 𝟘

/-- The unshorted series experiment: endpoint grounded, current `J` injected at the root. -/
structure IsPathExperiment (r : Ray α) (n : TreeN) (J : QStar) (U : Word α → QStar) : Prop where
  ground : U (prefixAt r n) = 𝟘
  kirch : ∀ k : TreeN, PathLT k n → pathOut r U k = J * posInd k

theorem path_drop {r : Ray α} {n : TreeN} {U : Word α → QStar} (hU : IsPathExperiment r n 𝟙 U) :
    (k : TreeN) → PathLT k n → U (prefixAt r k) + -U (prefixAt r (succ k)) = 𝟙
  | [], h => by
    have e : U (prefixAt r []) + -U (prefixAt r (succ [])) = 𝟙 * 𝟙 := hU.kirch [] h
    rw [mul_one] at e
    exact e
  | c :: k, h => by
    cases c
    have hk : PathLT k n := TreeN.lt_trans (TreeN.lt_succ_self k) h
    have e := hU.kirch (succ k) h
    have e2 : U (prefixAt r (succ k)) + -U (prefixAt r (succ (succ k))) +
        (U (prefixAt r (succ k)) + -U (prefixAt r k)) = 𝟙 * 𝟘 := e
    rw [mul_zero, ← neg_sub_eq (U (prefixAt r k)), path_drop hU k hk] at e2
    exact eq_of_add_neg_eq_zero e2

theorem path_telescope {r : Ray α} {n : TreeN} {U : Word α → QStar} (hU : IsPathExperiment r n 𝟙 U) :
    (k : TreeN) → PathLE k n → U (prefixAt r k) + natCast k = U (prefixAt r TreeN.zero)
  | [], _ => add_zero _
  | c :: k, h => by
    cases c
    have hk : PathLT k n := TreeN.lt_of_succ_le h
    have e := eq_add_of_sub_eq (path_drop hU k hk)
    show U (prefixAt r (succ k)) + (𝟙 + natCast k) = _
    rw [← add_assoc, add_comm _ 𝟙, ← e]
    exact path_telescope hU k (TreeN.le_of_lt hk)

/-- **Series resistance of the unshorted ray prefix**: every unit-current experiment on the
root-to-`prefixAt r n` path has root potential `n` (the intrinsic depth). -/
theorem path_resistance {r : Ray α} {n : TreeN} {U : Word α → QStar}
    (hU : IsPathExperiment r n 𝟙 U) : U Word.root = natCast n := by
  have e := path_telescope hU n (TreeN.le_refl n)
  rw [hU.ground, zero_add] at e
  exact e.symm

/-- Grounded uniqueness on the path. -/
theorem path_unique {r : Ray α} {n : TreeN} {U V : Word α → QStar} (hU : IsPathExperiment r n 𝟙 U)
    (hV : IsPathExperiment r n 𝟙 V) (k : TreeN) (hk : PathLE k n) :
    U (prefixAt r k) = V (prefixAt r k) := by
  have eU := path_telescope hU k hk
  have eV := path_telescope hV k hk
  have rU : U (prefixAt r TreeN.zero) = natCast n := path_resistance hU
  have rV : V (prefixAt r TreeN.zero) = natCast n := path_resistance hV
  rw [rU, ← rV, ← eV] at eU
  exact add_right_cancel eU

/-- Explicit potential `n − depth`. -/
def pathPot (n : TreeN) : Word α → QStar := fun w => natCast n + -natCast (depth w)

theorem sub2 (a x y : QStar) : a + -x + -(a + -y) = y + -x := by
  rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, add_comm]

theorem succ_sub (k : TreeN) : natCast (K := QStar) (succ k) + -natCast k = 𝟙 := by
  show 𝟙 + natCast k + -natCast k = 𝟙
  exact add_sub_cancel_right 𝟙 _

/-- Existence of the unit series experiment. -/
theorem pathPot_exp (r : Ray α) (n : TreeN) : IsPathExperiment r n 𝟙 (pathPot n) := by
  refine ⟨?_, fun k _ => ?_⟩
  · show natCast n + -natCast (depth (prefixAt r n)) = 𝟘
    rw [Ray.depth_prefixAt, add_neg_cancel]
  · cases k with
    | nil =>
      show natCast n + -natCast (depth (prefixAt r [])) +
        -(natCast n + -natCast (depth (prefixAt r (succ [])))) = 𝟙 * 𝟙
      rw [sub2, Ray.depth_prefixAt, Ray.depth_prefixAt, succ_sub, mul_one]
    | cons c k =>
      cases c
      show natCast n + -natCast (depth (prefixAt r (succ k))) +
          -(natCast n + -natCast (depth (prefixAt r (succ (succ k))))) +
          (natCast n + -natCast (depth (prefixAt r (succ k))) +
          -(natCast n + -natCast (depth (prefixAt r k)))) = 𝟙 * 𝟘
      rw [sub2, sub2, Ray.depth_prefixAt, Ray.depth_prefixAt, Ray.depth_prefixAt, succ_sub,
        ← neg_sub_eq (natCast (succ k)), succ_sub, add_neg_cancel, mul_zero]

/-- The unshorted series resistance is unbounded as the depth grows. -/
theorem path_resistance_unbounded (M : QStar) : ∃ n : TreeN, M < natCast (K := QStar) n :=
  ⟨succ (archBound M), lt_of_le_of_lt (le_archBound M) (natCast_lt (TreeN.lt_succ_self _))⟩

/-- For every ray, depth `n` and bound `M`, some depth gives a series resistance above `M`. -/
theorem ray_series_unbounded (r : Ray α) (M : QStar) :
    ∃ n : TreeN, ∀ U : Word α → QStar, IsPathExperiment r n 𝟙 U → M < U Word.root := by
  obtain ⟨n, hn⟩ := path_resistance_unbounded M
  exact ⟨n, fun U hU => by rw [path_resistance hU]; exact hn⟩

end LocalStar.Wired
end
