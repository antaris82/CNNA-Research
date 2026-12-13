## Statement and scope

CL-80 (F202/F205/F212/F214), against claim base `7f3482e819b03a1832a493fdb38a78a0f17da3d4`. For any alphabet, a rooted `TreeAut` on native finite words preserves word concatenation iff it applies a single alphabet permutation letterwise. The canonical permutation and its inverse are read from the two given singleton actions, and every such permutation is realized by a rooted tree automorphism. The existing conditional subtree swap fixes every single letter as a word but fails the monoid law when $a\ne b$.

## Reuse and dependencies

Imports `TreeFoundation.AutomorphismCounterexample` and `Foundation.WordAlgebra`. Reuses `TreeAut.map_parent`, `TreeAut.reflect_parent`, the existing inverse and root laws, `WordAlg.lift_unique`, `WordAlg.mapL_eq_lift`, `ListOps.mapL_appL`, `treeAut` for constant levelwise permutations, and `subtreeSwap_aa`. The existing counterexample distinguishes general rooted automorphisms from levelwise actions; the new theorem identifies the smaller class preserving concatenation. No duplicate tree or monoid interface.

## Derivation and countercheck

At the root, forward and reflected incidence force the image and preimage of a one-letter word to be one-letter words. A total pattern match retrieves those letters; its empty fallback cannot occur on a singleton image. Restricting the two inverse laws proves that the two letter maps are mutually inverse. Under the concatenation law, free-monoid uniqueness makes the forward map the letterwise extension. Conversely a letterwise map preserves concatenation; the constant levelwise permutation supplies a rooted lift for any pair of inverse alphabet maps. Evaluation on singletons forces pointwise uniqueness of the forward permutation.

As a countercheck, the existing swap takes $[a,a]$ to $[b,a]$ while fixing $[a]$, so it fails the concatenation law already on the pair $([a],[a])$. Decidable equality is used only for the existing swap, not the classification or realization. This concerns the primitive rooted word tree, not automorphisms of global Response.

## Primary sources

L. Bartholdi, R. I. Grigorchuk and V. V. Nekrashevych, [*From Fractal Groups to Fractal Sets*, §2.1 and §4.4](https://arxiv.org/abs/math/0202001), use finite words both as a free monoid and as vertices of the rooted tree. Their convention attaches letters on the right, whereas CNNA stores the newest letter at the head. [S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., II §7](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Textbooks/Mac_Lane1998CategoriesForTheWorkingMathematician.2ndEdition.pdf#page=61) states the extension property used here. The contribution is the checked classification and explicit inverse restriction on the existing CNNA structures, not a novelty claim about free monoids.

## Implementation and build evidence

`TreeAutWordMonoid.lean` introduces two letter maps and nine lemmas in `RayAutomorphism.TreeAut`. Lean 4.35.0: 19 targeted Lake jobs succeeded, isolated elaboration succeeded, and all 11 public declarations probed report no axioms. See `build.log` and `axioms.log`. No default project build or production mutation.

## Result and remaining obligations

Requested equivalence and exact counterexample proved in isolation. No novel linked proof obligation found. Await independent review and integration.

## Integration and paper placement

Part F0, primitive rooted-word symmetries. An additive section of `TreeFoundation.AutomorphismCounterexample` with the existing `Foundation.WordAlgebra` import would keep source registration unchanged; verify the exact integrated graph before release.
