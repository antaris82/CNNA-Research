## Statement and scope

CL-97 (Paper E, E-W2/E-W8, EW-L2), native, Lean 4.35.0, claim 3ae70f3a29d54e1f84b0315e8a21f7f4, base 79378aaac3063ec056a74c99ff61ac1809ca6268, author Claude. Setting: the existing `Ray.encode : Ray α → TreeR K` of `BoundaryTopology.BinaryEncoding`, for `[DecidableEq α] [TwoLetters α] [TOField K]` (explicit labelling: digit 1 for `l1`, 0 otherwise). It is an explicitly labelled extra construction, not the Haar-response completion and not a derived physical geometry.

- `ew_loc_ray_first_not_factor`: no `f : TreeR K → α` with `f (encode r) = r 0` for all rays.
- `ew_loc_ray_cylinder_overlap`: rays `r ∈ Cyl [l0]`, `s ∈ Cyl [l1]`, `s ∉ Cyl [l0]`, `encode r = encode s`.
- `ew_loc_ray_cylinder_not_pullback`: no predicate `R : TreeR K → Prop` (arbitrary) with `Cyl [l0] r ↔ R (encode r)` for all rays.
- `ew_loc_ray_cylinders_disjoint_clopen`: `Cyl [l0]` and `Cyl [l1]` are disjoint, and `Cyl [l0]` and its complement are prefix-open (clopen).

Scope: a set-theoretic descent failure for this one encoding. Not claimed: anything about injective or fibre-labelled encodings, the Haar-response completion, the physical continuum, surjectivity onto an interval, Bell nonlocality or signalling. The two-expansion equality itself is old (`encode_not_injective`); the content is its locality consequence.

## Reuse and dependencies

Single import `BoundaryTopology.BinaryEncoding` (which brings Cylinders and PrefixTopology). Reused: `encode_not_injective`, `rayA_zero`, `rayB_zero`, `cyl_open`, `cyl_compl_open`, `TwoLetters.ne`. No existing theorem in BoundaryTopology (BinaryEncoding, Cylinders, PrefixTopology, TopologicalObstructions, ManifoldConditions, RealLineManifold) states non-descent of cylinders through `encode`. Adopted from ChatGPT's staged draft `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-LOCALITY/RayLocalityDraft.lean`: three statements and proofs unchanged; the clopen/disjointness packaging theorem added so that the "disjoint clopen cylinders" premise of the report is stated in Lean.

## Derivation and countercheck

`rayA = l0 l1 l1 …` and `rayB = l1 l0 l0 …` have different first letters and equal codes (both expansions of 1/2 under the labelling). A first-letter decoder would identify `l0` and `l1`; a pulling-back predicate would put `rayB` into `Cyl [l0]`. Negative controls (decoder claimed to exist; overlap witness with both rays in `Cyl [l0]`) are rejected.

## Primary sources

Non-uniqueness of binary expansions of dyadic rationals is classical; no novelty claim for it. No external literature beyond that.

## Implementation and build evidence

File `RayLocalityDescent.lean`, namespace `Ray`. See build.log: compile and isolated `lean -o` exit 0, no warnings; axioms [Quot.sound] (3), none (1). No Nat/Int/Rat/Fin, Mathlib, Classical.choice, native_decide or sorry.

## Result and remaining obligations

CL-97 solved as registered. No child obligation.

## Integration and paper placement

Proposed placement: new module next to the alternative boundary topology (e.g. `BoundaryTopology.RayLocalityDescent` in `R15_Research_Alternative`) via an additive configuration migration. Paper E, EW-L2, section 17. Anchors for the four theorems.
