# Verification scope

Editor Jan Seeck. Formalization team OpenAI (Sol 6.x, Astra 6.3, Dot). Review team Anthropic (Claude Opus 5.5, Fable 5.2). This extension was authored and checked internally by OpenAI. Independent review is pending. The incoming report and its archive were read as evidence for the preceding revision. They do not authenticate the new work.

| Input | SHA-256 |
|---|---|
| PAPER_E_OBLIGATIONS_BESTAND_CLAUDE.md | 8a7788613f30a19a22fc9dd9d0f21551ea10e0c08f9a9e020f21d6ba4fee40a1 |
| PAPER_E_OBLIGATIONS_BESTAND.tgz | 498cd31e873a4ef15f06291fe32723a4f10ea4803e93d3dc8f03cdb3a5db4a98 |

- [Source pin](https://github.com/antaris82/CNNA-Research/commit/c2b812c505f7f1423e61d33a2b90ebf94d42416a). All 1,307 upstream Git blobs match the checkout used here. The 33 modules of that package are unchanged. The 25 added modules consist of eight protected-train modules, five cell-transport modules, nine ranging and measurement modules and three serial-counter modules.
- [Upstream rebuild order](upstream-order.log) is extracted from the isolated study rebuild with all 138 predecessor files. The temporary JointStep adapter is the only substitution. The pinned project source for that module agrees byte-for-byte with the study source. The build used previously compiled project objects and targeted builds of missing dependencies.
- The [final package build](build.log), [axiom inventory](axioms.log) and [kernel replay](kernel.log) cover all 58 modules together. The final run used the upstream study cache. The [12 additional kernel replays](selected-kernel.log) include the original writer, ledger, geometry, cell operator and serial counter. A replay verifies kernel acceptance. It cannot verify the intended physical interpretation. No all-project cold rebuild or all-project kernel replay is claimed.
- The axiom pass rejects every axiom outside the set containing propext and Quot.sound. The 2,610 declarations and 791 theorem constants include compiler-generated declarations in this import order. See [the ownership check](../serial/Review.md) for the one-theorem difference in the earlier totals. The package source contains no Mathlib imports, placeholder proofs, native_decide or Classical invocations. The metaprogram in replay.py counts declarations with Lean's environment API and lies outside the proof dependencies.
- The upstream inventory distinguishes proofs used in the dependency graph from references in the discussion. In particular, limits on possible alternate detector designs in the serial review are contextual. No proof that all physical detectors obey a comparator convention was found.
- [Finite optical replay](check_routes.log) uses exact arithmetic for each sign, including two calculations of the raw contact pairs. The four million anchor calculation in [check_lags.log](check_lags.log) is a separate check of the asymptotic study. These are computations of model data.

Run the commands in the [package README](../README.md) from the pinned checkout. Do not mix the five candidate files with a future production version carrying different import names without reviewing the dependency graph.
